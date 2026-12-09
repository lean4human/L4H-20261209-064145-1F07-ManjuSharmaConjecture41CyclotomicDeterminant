import Target

open IntermediateField

private theorem manjuSharmaTotient (r p : ℕ) (hr : 0 < r) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ r * p).totient = 2 ^ (r - 1) * (p - 1) := by
  have hc : Nat.Coprime 2 p :=
    Nat.coprime_primes Nat.prime_two hp |>.mpr hp2.symm
  rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow Nat.prime_two hr,
    Nat.totient_prime hp]
  simp

private theorem manjuSharmaOrder {K : Type} [Field K] {ζ : K}
    {r p e₁ e₂ m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hmp : ¬ p ∣ m)
    (hζ : IsPrimitiveRoot ζ (2 ^ r * p)) :
    IsPrimitiveRoot (ζ ^ (2 ^ e₁ * p ^ e₂ * m)) (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
  let n := 2 ^ r * p
  let d := 2 ^ e₁ * p ^ e₂ * m
  let g := 2 ^ min r e₁ * p ^ min 1 e₂
  have hn : n ≠ 0 := mul_ne_zero (by positivity) hp.ne_zero
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ hp.ne_zero)) hm.ne'
  have hg : g ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hp.ne_zero)
  have hGcd : n.gcd d = g := by
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne' hg
    rw [Nat.factorization_gcd hn hd]
    have htwo (a : ℕ) : 2 ^ a ≠ 0 := by positivity
    have hpp (a : ℕ) : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
    have hn' : n = 2 ^ r * p ^ 1 := by simp [n]
    rw [hn']
    unfold d g
    rw [Nat.factorization_mul (htwo r) (hpp 1),
      Nat.factorization_mul (mul_ne_zero (htwo e₁) (hpp e₂)) hm.ne',
      Nat.factorization_mul (htwo e₁) (hpp e₂),
      Nat.factorization_mul (htwo _) (hpp _)]
    simp only [Nat.prime_two.factorization_pow, hp.factorization_pow]
    ext q
    simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hq2 : 2 = q
    · subst q
      simp [hp2, Nat.factorization_eq_zero_of_not_dvd hm2]
    · by_cases hqp : p = q
      · subst q
        simp [hp2.symm, Nat.factorization_eq_zero_of_not_dvd hmp]
      · simp [hq2, hqp]
  have hmul : n = g * (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
    unfold n g
    calc
      2 ^ r * p = 2 ^ (min r e₁ + (r - e₁)) * p ^ (min 1 e₂ + (1 - e₂)) := by
        rw [show min r e₁ + (r - e₁) = r by omega, show min 1 e₂ + (1 - e₂) = 1 by omega, pow_one]
      _ = _ := by simp only [pow_add]; ac_rfl
  have hdiv : n / n.gcd d = 2 ^ (r - e₁) * p ^ (1 - e₂) := by
    rw [hGcd]
    exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hg) hmul
  rw [← hdiv]
  exact hζ.pow_div_gcd d (hGcd.trans_ne hg)

private theorem manjuSharmaNormSubOne {K : Type} [Field K] [NumberField K]
    {ζ : K} {j : ℕ} [NeZero j] (hζ : IsPrimitiveRoot ζ j) (hj : 1 < j) :
    (Algebra.norm ℤ (hζ.toInteger - 1)).natAbs =
      ((Polynomial.cyclotomic j ℤ).eval 1).natAbs ^ Module.finrank ℚ⟮ζ⟯ K := by
  let E := ℚ⟮ζ⟯
  let μ : E := AdjoinSimple.gen ℚ ζ
  have : IsCyclotomicExtension {j} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := NumberField.of_intermediateField E
  have hμ : IsPrimitiveRoot μ j := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hnorm : Algebra.norm ℤ (hζ.toInteger - 1) =
      Algebra.norm ℤ (hμ.toInteger - 1) ^ Module.finrank E K := by
    rw [Algebra.norm_eq_iff ℤ (Sₘ := K) (Rₘ := ℚ) le_rfl]
    simp only [map_sub, map_one, map_pow]
    change Algebra.norm ℚ (ζ - 1) =
      algebraMap ℤ ℚ (Algebra.norm ℤ (hμ.toInteger - 1)) ^ Module.finrank E K
    rw [show ζ - 1 = algebraMap E K (μ - 1) by rfl,
      ← Algebra.norm_norm (S := E), Algebra.norm_algebraMap, map_pow,
      ← Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Sₘ := E)]
    simp only [map_sub, map_one]
    rfl
  rw [hnorm, Int.natAbs_pow]
  congr 1
  rcases (show j = 2 ∨ 2 < j by omega) with hj2 | hj2
  · subst j
    rw [hμ.norm_toInteger_sub_one_of_eq_two]
    norm_num [Polynomial.cyclotomic_two]
  · congr 1
    rw [Algebra.norm_eq_iff ℤ (Sₘ := E) (Rₘ := ℚ) le_rfl]
    simp only [map_sub, map_one]
    exact hμ.sub_one_norm_eq_eval_cyclotomic hj2 (Polynomial.cyclotomic.irreducible_rat (NeZero.pos j))

private theorem manjuSharmaFinrank {K : Type} [Field K] [NumberField K]
    {ζ : K} {n j c : ℕ} [NeZero n] [NeZero j] [IsCyclotomicExtension {n} ℚ K]
    (hζ : IsPrimitiveRoot ζ j) (hc : j.totient * c = n.totient) :
    Module.finrank ℚ⟮ζ⟯ K = c := by
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {j} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hE := IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos j))
  have hK := IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have hm := Module.finrank_mul_finrank ℚ E K
  rw [hE, hK, ← hc] at hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos j)) hm

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro r p hr hp hp2 K _ _ _ hn ζ hζ u v e₁ e₂ m _ hv huC hvC hm hm2 hmp huv
  let pb := hζ.integralPowerBasis
  let n := 2 ^ r * p
  let d := 2 ^ e₁ * p ^ e₂ * m
  let j := 2 ^ (r - e₁) * p ^ (1 - e₂)
  let z := hζ.toInteger
  have horder : IsPrimitiveRoot (ζ ^ d) j := manjuSharmaOrder hp hp2 hm hm2 hmp hζ
  have hd : 0 < d := mul_pos (mul_pos (by positivity) (pow_pos hp.pos _)) hm
  have hdn : d < n := by change v = u + d at huv; omega
  have hj : 1 < j := by
    have hj0 : 0 < j := mul_pos (by positivity) (pow_pos hp.pos _)
    by_contra! h
    have heq : j = 1 := by omega
    have hz : ζ ^ d = 1 := by simpa [heq] using horder.pow_eq_one
    exact (not_le_of_gt hdn) (Nat.le_of_dvd hd (hζ.dvd_of_pow_eq_one d hz))
  have : NeZero j := NeZero.of_gt hj
  have hn2 : 2 ∣ n := (dvd_pow_self 2 hr.ne').trans (dvd_mul_right _ _)
  have huOdd := (huC.coprime_dvd_right hn2).odd_of_right
  have hvOdd := (hvC.coprime_dvd_right hn2).odd_of_right
  have he₁ : 1 ≤ e₁ := by
    by_contra! h
    have heq : e₁ = 0 := by omega
    have hpOdd : Odd p := hp.odd_of_ne_two hp2
    have hdOdd : Odd d := by
      simpa [d, heq] using (hpOdd.pow (n := e₂)).mul (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm2))
    change v = u + d at huv
    have hvEven : Even v := by
      rw [huv]
      exact huOdd.add_odd hdOdd
    exact (Nat.not_even_iff_odd.mpr hvOdd) hvEven
  have hnorm : (Algebra.norm ℤ z).natAbs = 1 := by
    have hzn : z ^ n = 1 := by
      apply Subtype.ext
      change ζ ^ n = 1
      exact hζ.pow_eq_one
    exact Int.isUnit_iff_natAbs_eq.mp (((isUnit_pow_iff hn.out).mp (hzn ▸ isUnit_one)).map (Algebra.norm ℤ))
  have hpowz : horder.toInteger = z ^ d := Subtype.ext rfl
  change (Algebra.leftMulMatrix pb.basis (z ^ v - z ^ u)).det.natAbs = _
  rw [← Algebra.norm_eq_matrix_det, huv]
  change (Algebra.norm ℤ (z ^ (u + d) - z ^ u)).natAbs = _
  rw [show z ^ (u + d) - z ^ u = z ^ u * (z ^ d - 1) by
    rw [pow_add, mul_sub, mul_one], map_mul, map_pow,
    Int.natAbs_mul, Int.natAbs_pow, hnorm, one_pow, one_mul, ← hpowz, manjuSharmaNormSubOne horder hj]
  have htot := manjuSharmaTotient r p hr hp hp2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hfirst : 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂
  · rw [ite_eq_left hfirst]
    obtain ⟨_, hlt, hpos⟩ := hfirst
    have hleft : 0 < r - e₁ := by omega
    have hjpow : j = 2 ^ (r - e₁) := by simp [j, show 1 - e₂ = 0 by omega]
    have hdegree : Module.finrank ℚ⟮ζ ^ d⟯ K = 2 ^ e₁ * (p - 1) := by
      apply manjuSharmaFinrank (n := n) horder
      rw [hjpow, htot, Nat.totient_prime_pow Nat.prime_two hleft]
      simp only [Nat.reduceSub, mul_one]
      rw [← mul_assoc, ← pow_add, show r - e₁ - 1 + e₁ = r - 1 by omega]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hleft.ne'
    rw [hdegree, hjpow, hs, Polynomial.eval_one_cyclotomic_prime_pow]
    rfl
  · rw [ite_eq_right hfirst]
    by_cases hsecond : r ≤ e₁ ∧ e₂ = 0
    · rw [ite_eq_left hsecond]
      have hjp : j = p := by simp [j, hsecond.2, show r - e₁ = 0 by omega]
      have hdegree : Module.finrank ℚ⟮ζ ^ d⟯ K = 2 ^ (r - 1) := by
        apply manjuSharmaFinrank (n := n) horder
        rw [hjp, htot, Nat.totient_prime hp, mul_comm]
      rw [hdegree, hjp, Polynomial.eval_one_cyclotomic_prime]
      rfl
    · rw [ite_eq_right hsecond]
      have he₂ : e₂ = 0 := by
        by_contra! h
        have her : r ≤ e₁ := by
          by_contra! hlt
          exact hfirst ⟨he₁, by omega, by omega⟩
        have : j = 1 := by simp [j, show r - e₁ = 0 by omega, show 1 - e₂ = 0 by omega]
        omega
      have hlt : 0 < r - e₁ := by omega
      have hjmix : j = 2 ^ (r - e₁) * p := by simp [j, he₂]
      have hnonprime {q : ℕ} (hq : q.Prime) (k : ℕ) (heq : q ^ k = j) : False := by
        have htwo : 2 ∣ j := hjmix ▸ (dvd_pow_self 2 hlt.ne').trans (dvd_mul_right _ _)
        have hprime : p ∣ j := hjmix ▸ dvd_mul_left _ _
        have hq2 := Nat.prime_two.dvd_of_dvd_pow (heq ▸ htwo)
        have hqp := hp.dvd_of_dvd_pow (heq ▸ hprime)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqp |>.trans
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq2).symm)
      rw [Polynomial.eval_one_cyclotomic_not_prime_pow (fun hq k heq => hnonprime hq k heq)]
      simp
