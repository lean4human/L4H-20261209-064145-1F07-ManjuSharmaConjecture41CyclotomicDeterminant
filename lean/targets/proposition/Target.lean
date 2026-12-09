import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-- Manju and Sharma, arXiv:2412.03507v2, Conjecture 4.1. -/
def wishpool_target_prop : Prop :=
  ∀ (r p : ℕ), 0 < r → p.Prime → p ≠ 2 →
  let n := 2 ^ r * p
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n),
  let z := hζ.toInteger
  ∀ (u v e₁ e₂ m : ℕ),
    u < n → v < n → Nat.Coprime u n → Nat.Coprime v n →
    0 < m → ¬ 2 ∣ m → ¬ p ∣ m → v = u + 2 ^ e₁ * p ^ e₂ * m →
    let A := Algebra.leftMulMatrix hζ.integralPowerBasis.basis (z ^ v - z ^ u)
    A.det.natAbs =
      if 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂ then 2 ^ (2 ^ e₁ * (p - 1))
      else if r ≤ e₁ ∧ e₂ = 0 then p ^ (2 ^ (r - 1))
      else 1
