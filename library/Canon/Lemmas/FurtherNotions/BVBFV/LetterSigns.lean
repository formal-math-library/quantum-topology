import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.StateSymmetry

/-!
# The signs of the letters of composite fields

A composite boundary field is inserted in a state together with the fields of the other kind that
end at its point, so two letters of `[𝔸^I]` are exchanged with the sign of two `𝔹`-fields, of degree
`d - 2`, and two letters of `[𝔹_I]` with the sign of two `𝔸`-fields, of degree one. The state obeys
this rule. On a boundary of even dimension both signs are `-1`. On one of odd dimension the rule with
the two signs exchanged holds as well only for functionals that vanish on every composite field of
two or more letters.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type}

/-- The state obeys the rule for exchanging letters. -/
theorem feynmanState_mem_wordSymmetricSubmodule [T2Space M] [CompactSpace M] [T2Space N]
    [CompactSpace N] (V : Interaction n M ι) (G : GaugeData n M N)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) :
    feynmanState V G oM oN ∈ wordSymmetricSubmodule G StateRing :=
  isWordSymmetric_feynmanState V G hdeg oM oN

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On a boundary of even dimension, for example of dimension two, exchanging two neighbouring
letters costs `-1`, for letters of either kind. -/
theorem apply_swap_of_even (hn : Even n) {G : GaugeData n M N} {R : Type*} [CommRing R]
    {F : List (G.variables ι).Point → R} (hF : F ∈ wordSymmetricSubmodule G R)
    (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
    (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) :
    F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
      -F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post) := by
  have hodd : Odd (((n : ℤ) - 1) * ((n : ℤ) - 1)) := by
    have h : Odd ((n : ℤ) - 1) := (by exact_mod_cast hn : Even (n : ℤ)).sub_odd odd_one
    exact h.mul h
  rw [hF pre post inA u v a b q α]
  cases inA <;> simp [koszulSign, Int.negOnePow_odd _ hodd]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On a boundary of odd dimension, a functional that obeys the rule and also the rule with the two
signs exchanged, `-1` for `[𝔸^I]` and `+1` for `[𝔹_I]`, vanishes on all composite fields of two or
more letters. -/
theorem apply_eq_zero_of_exchanged_signs (hn : Odd n) {G : GaugeData n M N} {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R]
    {F : List (G.variables ι).Point → R} (hF : F ∈ wordSymmetricSubmodule G R)
    (hF' : ∀ (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
      (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q),
      F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
        koszulSign R (if inA then 1 else (n : ℤ) - 1) (if inA then 1 else (n : ℤ) - 1) *
          F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post))
    (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
    (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) :
    F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) = 0 := by
  have heven : Even (((n : ℤ) - 1) * ((n : ℤ) - 1)) :=
    ((by exact_mod_cast hn : Odd (n : ℤ)).sub_odd odd_one).mul_left _
  have h := hF pre post inA u v b a q α
  have h' := hF' pre post inA u v a b q α
  rw [h] at h'
  cases inA <;> simp [koszulSign, Int.negOnePow_even _ heven] at h' <;> simpa [self_eq_neg] using h'

end FurtherNotions.BVBFV
