import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Basic
import Canon.Lemmas.Geometry.Manifold.CurveParam.Line
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Orientations of open subsets of the real line

An open subset of the real line has the orientation whose charts are its local parametrisations
with positive derivative, and the one whose charts have negative derivative. They are opposite to
one another, they differ when the subset is not empty, and when the subset is preconnected, for
instance an open interval, they are its only orientations.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

namespace RealLine

/-- The orientation of an open subset `C` of the real line in the direction of the nonzero number
`σ`: its charts are the local parametrisations of `C` whose derivative has the sign of `σ`. For
`σ = 1` it is the increasing orientation, for `σ = -1` the decreasing one. -/
def dirOrientation (σ : ℝ) (hσ : σ ≠ 0) {C : Set ℝ} (hC : IsOpen C) :
    CurveOrientation 𝓘(ℝ, ℝ) C where
  charts := {γ | IsLocalParam 𝓘(ℝ, ℝ) C γ ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ s}
  isLocalParam _ hγ := hγ.1
  exists_mem x hx := by
    obtain ⟨c, hc, hloc⟩ := exists_isLocalParam_affine hC hx hσ
    exact ⟨_, ⟨hloc, fun s _ => by rw [deriv_affine]; exact hc⟩, by simp⟩
  isCodirectedAt _ hγ _ hγ' s hs t ht _ := isCodirectedAt_of_sign (hγ.2 s hs) (hγ'.2 t ht)
  mem_charts _ hγ h := ⟨hγ, sign_of_forall_isCodirectedAt hC hσ hγ
    fun γ' hγ' hsign s hs t ht hst => h γ' ⟨hγ', hsign⟩ s hs t ht hst⟩

/-- An orientation of an open subset of the real line all of whose charts have derivative of
the sign of `σ` is the orientation in the direction of `σ`. -/
theorem eq_dirOrientation {C : Set ℝ} (hC : IsOpen C) {σ : ℝ} (hσ : σ ≠ 0)
    (o : CurveOrientation 𝓘(ℝ, ℝ) C)
    (h : ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ s) :
    o = dirOrientation σ hσ hC :=
  CurveOrientation.ext_charts (Set.ext fun γ => ⟨fun hγ => ⟨o.isLocalParam γ hγ, h γ hγ⟩,
    fun hγ => o.mem_charts γ hγ.1 fun γ' hγ' s hs t ht _ =>
      isCodirectedAt_of_sign (hγ.2 s hs) (h γ' hγ' t ht)⟩)

/-- A preconnected open subset of the real line has no orientation besides the increasing and
the decreasing one. -/
theorem eq_dirOrientation_one_or_neg_one {C : Set ℝ} (hC : IsOpen C) (hC' : IsPreconnected C)
    (o : CurveOrientation 𝓘(ℝ, ℝ) C) :
    o = dirOrientation 1 one_ne_zero hC ∨
      o = dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) hC := by
  rcases deriv_pos_or_neg_of_family hC' o.isLocalParam o.exists_mem o.isCodirectedAt with h | h
  · exact Or.inl (eq_dirOrientation hC _ o h)
  · exact Or.inr (eq_dirOrientation hC _ o h)

/-- On a nonempty open subset of the real line the orientations in the directions of `σ` and of
`-σ` differ. -/
theorem dirOrientation_ne_neg {C : Set ℝ} (hC : IsOpen C) (hne : C.Nonempty) {σ : ℝ}
    (hσ : σ ≠ 0) : dirOrientation σ hσ hC ≠ dirOrientation (-σ) (neg_ne_zero.2 hσ) hC := by
  intro h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨γ, hγ, -⟩ := (dirOrientation σ hσ hC).exists_mem x hx
  have hγ' : γ ∈ (dirOrientation (-σ) (neg_ne_zero.2 hσ) hC).charts := by
    rw [← h]
    exact hγ
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have h1 := hγ.2 0 h0
  have h2 := hγ'.2 0 h0
  rw [neg_mul] at h2
  linarith

/-- The opposite of the orientation in the direction of `σ` is the orientation in the direction
of `-σ`. -/
theorem reverse_dirOrientation {C : Set ℝ} (hC : IsOpen C) {σ : ℝ} (hσ : σ ≠ 0) :
    (dirOrientation σ hσ hC).reverse = dirOrientation (-σ) (neg_ne_zero.2 hσ) hC := by
  refine eq_dirOrientation hC _ _ fun γ hγ s hs => ?_
  have hs' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h := hγ.2 (-s) hs'
  rw [deriv_comp_neg, neg_neg] at h
  rw [neg_mul, ← mul_neg]
  exact h

/-- The opposite of the decreasing orientation is the increasing one. -/
theorem reverse_dirOrientation_neg_one {C : Set ℝ} (hC : IsOpen C) :
    (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) hC).reverse =
      dirOrientation 1 one_ne_zero hC := by
  rw [← reverse_dirOrientation hC one_ne_zero, CurveOrientation.reverse_reverse]

/-- The charts of an orientation of a nonempty open subset of the real line all have positive
derivative exactly when it is the increasing orientation. -/
theorem forall_deriv_pos_iff {C : Set ℝ} (hC : IsOpen C) (o : CurveOrientation 𝓘(ℝ, ℝ) C) :
    (∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s) ↔
      o = dirOrientation 1 one_ne_zero hC := by
  constructor
  · intro h
    exact eq_dirOrientation hC one_ne_zero o fun γ hγ s hs => by
      rw [one_mul]
      exact h γ hγ s hs
  · rintro rfl γ hγ s hs
    have := hγ.2 s hs
    rwa [one_mul] at this

/-- On a nonempty preconnected open subset of the real line, the charts of the opposite of an
orientation all have positive derivative exactly when those of the orientation do not. -/
theorem forall_deriv_pos_reverse_iff {C : Set ℝ} (hC : IsOpen C) (hC' : IsPreconnected C)
    (hne : C.Nonempty) (o : CurveOrientation 𝓘(ℝ, ℝ) C) :
    (∀ γ ∈ o.reverse.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s) ↔
      ¬ ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s := by
  rw [forall_deriv_pos_iff hC, forall_deriv_pos_iff hC]
  rcases eq_dirOrientation_one_or_neg_one hC hC' o with h | h
  · rw [h, reverse_dirOrientation hC one_ne_zero]
    exact ⟨fun h' => absurd h'.symm (dirOrientation_ne_neg hC hne one_ne_zero),
      fun h' => absurd rfl h'⟩
  · rw [h, reverse_dirOrientation_neg_one hC]
    exact ⟨fun _ h' => dirOrientation_ne_neg hC hne one_ne_zero h'.symm, fun _ => rfl⟩

end RealLine

end Manifold
