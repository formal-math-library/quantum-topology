/-
Slab maps: maps of the periodic strip which are embeddings at a set of heights.
-/
import Canon.Lemmas.Knot.Concordance.Height

/-!
# Slab maps

A concordance in a normed space `E` is a smooth map `F : ℝ × ℝ → E × ℝ` of the periodic strip
which is injective up to deck translations and has injective derivative everywhere.  A surface
of positive genus in `E × ℝ` is not the image of such a map, but each of its slabs between two
levels of the height is planar, hence the image of a map of the periodic strip which is
injective and immersive at the points whose height lies in the slab.  This file introduces
these maps, the *slab maps*, so that the theorems on the slabs of a concordance can be proved
for the slabs of any surface.

## Main definitions

* `Knot.IsSlabMap F S`: the map `F` is a slab map over the set of heights `S`.

## Main results

* `Knot.IsConcordance.isSlabMap`: a concordance is a slab map over all heights.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F : ℝ × ℝ → E × ℝ` is a **slab map over the set `S` of heights**: a smooth map of the plane,
invariant under the deck translations, whose height `p ↦ (F p).2` is a height function on the
periodic strip, and which over the heights in `S` is an embedding of the annulus: there it
identifies two points only if they differ by a deck translation, and its derivative is
injective.  Outside the heights in `S` nothing more is asked of the map.  A concordance is a
slab map over all heights. -/
structure IsSlabMap (F : ℝ × ℝ → E × ℝ) (S : Set ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ F
  /-- The map is invariant under the deck translations. -/
  apply_add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), F (p + deck k) = F p
  /-- The height is a height function on the periodic strip. -/
  isAnnulusHeight : IsAnnulusHeight fun p => (F p).2
  /-- Over the heights in `S` the map identifies only deck translates. -/
  exists_eq_add_deck : ∀ {p q : ℝ × ℝ}, (F p).2 ∈ S → F p = F q → ∃ k : ℤ, p = q + deck k
  /-- Over the heights in `S` the derivative is injective. -/
  injective_fderiv : ∀ p : ℝ × ℝ, (F p).2 ∈ S → Function.Injective (fderiv ℝ F p)

/-- A concordance in a normed space is a slab map over all heights. -/
theorem IsConcordance.isSlabMap {K₀ K₁ : Link 𝓘(ℝ, E) E 1} {F : ℝ × ℝ → E × ℝ}
    (hF : IsConcordance K₀ K₁ F) : IsSlabMap F univ :=
  ⟨hF.contDiff, hF.apply_add_deck, hF.isAnnulusHeight, fun _ h => hF.exists_eq_add_deck h,
    fun p _ => hF.injective_fderiv p⟩

namespace IsSlabMap

variable {F : ℝ × ℝ → E × ℝ} {S T : Set ℝ}

/-- A slab map over a set of heights is a slab map over every subset of it. -/
theorem mono (hF : IsSlabMap F S) (hT : T ⊆ S) : IsSlabMap F T :=
  ⟨hF.contDiff, hF.apply_add_deck, hF.isAnnulusHeight,
    fun hp h => hF.exists_eq_add_deck (hT hp) h, fun p hp => hF.injective_fderiv p (hT hp)⟩

/-- The second component of the derivative of a slab map is the derivative of its height. -/
theorem fderiv_snd (hF : IsSlabMap F S) (p v : ℝ × ℝ) :
    (fderiv ℝ F p v).2 = fderiv ℝ (fun q => (F q).2) p v := by
  have h : DifferentiableAt ℝ F p := hF.contDiff.differentiable (by simp) p
  rw [fderiv.snd h]
  rfl

/-- At a point whose height lies in `S`, a nonzero vector tangent to the level of the height is
mapped by the derivative of a slab map to a vector with nonzero first component. -/
theorem fderiv_fst_ne_zero (hF : IsSlabMap F S) {p v : ℝ × ℝ} (hp : (F p).2 ∈ S) (hv : v ≠ 0)
    (h : fderiv ℝ (fun q => (F q).2) p v = 0) : (fderiv ℝ F p v).1 ≠ 0 := by
  intro h1
  apply hv
  apply hF.injective_fderiv p hp
  rw [map_zero]
  ext
  · exact h1
  · rw [hF.fderiv_snd, h]
    rfl

/-- A curve in the plane with nonzero velocity along which the height of a slab map is a
constant of `S` is carried by the slab map to a curve whose first component has nonzero
velocity. -/
theorem deriv_fst_ne_zero (hF : IsSlabMap F S) {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c w t) (hw : w ≠ 0) (hS : (F (c t)).2 ∈ S)
    (hconst : ∀ s, (F (c s)).2 = (F (c t)).2) : deriv (fun s => (F (c s)).1) t ≠ 0 := by
  intro h0
  have h1 : HasFDerivAt F (fderiv ℝ F (c t)) (c t) :=
    (hF.contDiff.differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t hc
  have h3 : HasDerivAt (fun s => (F (c s)).1) (fderiv ℝ F (c t) w).1 t :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h4 : fderiv ℝ (fun q => (F q).2) (c t) w = 0 := by
    have h5 : HasDerivAt (fun s => (F (c s)).2) (fderiv ℝ F (c t) w).2 t :=
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h2
    have h6 : (fun s => (F (c s)).2) = fun _ => (F (c t)).2 := funext hconst
    rw [h6] at h5
    rw [← hF.fderiv_snd]
    exact h5.unique (hasDerivAt_const t _)
  exact hF.fderiv_fst_ne_zero hS hw h4 (by rw [← h3.deriv, h0])

end IsSlabMap

end Knot
