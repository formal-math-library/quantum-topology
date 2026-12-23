/-
Morse heights of concordances in coordinates.
-/
import Canon.Lemmas.Knot.Concordance.Height
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Morse height functions on the periodic strip

The height of a concordance is a function `g` of the parameter plane, periodic in its first
variable.  This file fixes, in plane terms, what it means for `g` to be a Morse function with
distinct critical values, the three kinds of nondegenerate critical points, and the relation
"joined inside a slab" between points of the plane.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Knot

/-- The function `g` on the periodic strip is a **Morse function with distinct critical
values**: the second derivative is nondegenerate at every critical point, and two critical
points with the same value differ by a deck translation. -/
structure IsMorseHeight (g : ℝ × ℝ → ℝ) : Prop where
  nondegenerate : ∀ p, fderiv ℝ g p = 0 → Function.Injective (fderiv ℝ (fderiv ℝ g) p)
  injOn : ∀ p q, fderiv ℝ g p = 0 → fderiv ℝ g q = 0 → g p = g q → ∃ k : ℤ, q = p + deck k

/-- The point `p` is a nondegenerate local minimum of `g`. -/
def IsMinAt (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  fderiv ℝ g p = 0 ∧ ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) p v v

/-- The point `p` is a nondegenerate local maximum of `g`. -/
def IsMaxAt (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  fderiv ℝ g p = 0 ∧ ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ g) p v v < 0

/-- The point `p` is a nondegenerate saddle point of `g`. -/
def IsSaddleAt (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  fderiv ℝ g p = 0 ∧ (∃ v, fderiv ℝ (fderiv ℝ g) p v v < 0) ∧
    ∃ w, 0 < fderiv ℝ (fderiv ℝ g) p w w

theorem IsMinAt.not_isMaxAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsMinAt g p) : ¬ IsMaxAt g p := by
  intro h'
  have h1 := h.2 (1, 0) (by simp)
  have h2 := h'.2 (1, 0) (by simp)
  linarith

theorem IsSaddleAt.not_isMinAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsSaddleAt g p) :
    ¬ IsMinAt g p := by
  intro h'
  obtain ⟨v, hv⟩ := h.2.1
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  linarith [h'.2 v hv0]

theorem IsSaddleAt.not_isMaxAt {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : IsSaddleAt g p) :
    ¬ IsMaxAt g p := by
  intro h'
  obtain ⟨w, hw⟩ := h.2.2
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  linarith [h'.2 w hw0]

/-- A symmetric bilinear form which is nondegenerate and vanishes on a nonzero vector takes
both signs. -/
theorem exists_neg_exists_pos_of_apply_self_eq_zero {B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ}
    (hsym : ∀ v w, B v w = B w v) (hnd : Function.Injective B) {u : ℝ × ℝ} (hu : u ≠ 0)
    (h0 : B u u = 0) : (∃ v, B v v < 0) ∧ ∃ w, 0 < B w w := by
  have hBu : B u ≠ 0 := fun h => hu (hnd (by rw [h, map_zero]))
  obtain ⟨z, hz⟩ : ∃ z, B u z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hBu (ContinuousLinearMap.ext fun z => by simpa using hcon z)
  have key : ∀ s : ℝ, B (z + s • u) (z + s • u) = B z z + 2 * s * B u z := by
    intro s
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, h0, hsym z u]
    ring
  refine ⟨⟨z + ((-1 - B z z) / (2 * B u z)) • u, ?_⟩, ⟨z + ((1 - B z z) / (2 * B u z)) • u, ?_⟩⟩
  · rw [key]
    field_simp
    linarith
  · rw [key]
    field_simp
    linarith

/-- A nondegenerate critical point of a smooth function on the plane is a minimum, a maximum or
a saddle point. -/
theorem isMinAt_or_isMaxAt_or_isSaddleAt {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hc : fderiv ℝ g p = 0) (hnd : Function.Injective (fderiv ℝ (fderiv ℝ g) p)) :
    IsMinAt g p ∨ IsMaxAt g p ∨ IsSaddleAt g p := by
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ g) p v w = fderiv ℝ (fderiv ℝ g) p w v := fun v w =>
    ((hg.contDiffAt (x := p)).isSymmSndFDerivAt
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  by_cases hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) p v v
  · exact Or.inl ⟨hc, hpos⟩
  by_cases hneg : ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ g) p v v < 0
  · exact Or.inr (Or.inl ⟨hc, hneg⟩)
  refine Or.inr (Or.inr ⟨hc, ?_⟩)
  push Not at hpos hneg
  obtain ⟨v, hv0, hv⟩ := hpos
  obtain ⟨w, hw0, hw⟩ := hneg
  rcases hv.lt_or_eq with hv | hv
  · rcases hw.lt_or_eq with hw | hw
    · exact ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    · exact ⟨⟨v, hv⟩, (exists_neg_exists_pos_of_apply_self_eq_zero hsym hnd hw0 hw.symm).2⟩
  · exact exists_neg_exists_pos_of_apply_self_eq_zero hsym hnd hv0 hv

/-- The points `p` and `q` of the plane are joined, up to a deck translation of `q`, by a path
along which `g` stays between `a` and `b`: they lie over one component of the slab
`a ≤ g ≤ b` of the annulus. -/
def SlabJoined (g : ℝ × ℝ → ℝ) (a b : ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ δ : ℝ → ℝ × ℝ, Continuous δ ∧ (∀ r ∈ Icc (0 : ℝ) 1, g (δ r) ∈ Icc a b) ∧ δ 0 = p ∧
    ∃ k : ℤ, δ 1 = q + deck k

end Knot
