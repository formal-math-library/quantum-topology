import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagDual

/-!
# The dimensions of the varieties of flags for two orientations of a graph
-/

universe u

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I) {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {A : Set Ω} [∀ a, Decidable (a ∈ A)]

/-- The dimensions of the varieties of representations with a stable flag for two orientations of
the arrows in `A`. -/
theorem card_chartIndex_piecewise (hν : ∀ i, ∑ r, ν r i = d i)
    (hA : ∀ a ∈ A, ∀ r, ν r (inn a) = 0 ∨ ν r (out a) = 0) :
    Nat.card (ChartIndex (A.piecewise inn out) (A.piecewise out inn) ν) +
      2 * Nat.card (ArrowIndex out inn ν A) =
        Nat.card (ChartIndex out inn ν) + Nat.card (ArrowEntry out inn d A) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  let f (a : Ω) : ℕ := ∑ r, ∑ s, if s ≤ r then ν r (inn a) * ν s (out a) else 0
  let g (a : Ω) : ℕ := ∑ r, ∑ s, if s ≤ r then ν r (out a) * ν s (inn a) else 0
  have h₁ : Nat.card (ArrowIndex out inn ν A) = ∑ a : {a // a ∈ A}, f a := by
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun a _ => card_levelPairs fun a b => b ≤ a
  have h₂ (a : Ω) (ha : a ∈ A) : d (inn a) * d (out a) = f a + g a := by
    have : g a = ∑ r, ∑ s, if r ≤ s then ν r (inn a) * ν s (out a) else 0 :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
        rw [mul_comm])
    rw [this, ← hν, ← hν, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain h | rfl | h := lt_trichotomy r s
    · simp [h.le, h.not_ge]
    · obtain h | h := hA a ha r <;> simp [h]
    · simp [h.le, h.not_ge]
  have h₃ : Nat.card (ArrowEntry out inn d A) =
      ∑ a : {a // a ∈ A}, f a + ∑ a : {a // a ∈ A}, g a := by
    rw [Nat.card_sigma, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simpa using h₂ a a.2
  have h₄ : ∑ h, (∑ r, ∑ s, if s ≤ r then ν r (A.piecewise out inn h) *
      ν s (A.piecewise inn out h) else 0) =
        ∑ a : {a // a ∈ A}, g a + ∑ a : {a // a ∉ A}, f a := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ A)]
    exact congrArg₂ _ (Finset.sum_congr rfl fun a _ => by simp [g])
      (Finset.sum_congr rfl fun a _ => by simp [f, a.2])
  have h₅ : ∑ a : {a // a ∈ A}, f a + ∑ a : {a // a ∉ A}, f a =
      ∑ h, ∑ r, ∑ s, if s ≤ r then ν r (inn h) * ν s (out h) else 0 :=
    Fintype.sum_subtype_add_sum_subtype (· ∈ A) f
  rw [card_chartIndex, card_chartIndex, h₁, h₃, h₄, ← h₅]
  ring

end ComparisonTheorems.GeometricCanonicalBasis
