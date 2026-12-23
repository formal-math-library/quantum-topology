/-
Complex conjugation of the four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.OfficialReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutPlane

/-!
# Symmetric sums along a circle

The closed four-manifold of a triangle of surgeries, cut along a level, is the sum of the projective
plane and a cylinder along a circle.  If the three-manifold has an involution which turns the core
of the tube, then complex conjugation of the plane and this involution fit together.

## Main definition

* `FurtherProofs.SkeinTriangle.IsConjugation`: complex conjugation on the side of the plane and an
  involution on the other one.

## Main results

* `FurtherProofs.SkeinTriangle.IsConjugation.apply_inner`,
  `FurtherProofs.SkeinTriangle.IsConjugation.apply_outer`: the two sides of the sum.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} (hτ : IsTube τ) (χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞)
  (σ : Circle × ℂ → Y') (ι : Y' → Y') {M : Type*} (a : M → Circuit hτ) (J : M → M)

/-- In the coordinates `a` the map `J` is complex conjugation on the plane and the involution `ι` of
the filling `Y'` on the circle times the exterior.  The involution turns the tube `σ`. -/
structure IsConjugation : Prop where
  involutive : ι.Involutive
  apply_tube (z : Circle) (w : ℂ) : ι (σ (z, w)) = σ (z⁻¹, conj w)
  apply_plane {x : M} {p q : planePart} : a x = plane hτ p → (q : ProjectivePlane) = conjugate p →
    a (J x) = plane hτ q
  apply_exterior {x : M} {y : Circle × hτ.exterior} : a x = outer hτ y →
    ∃ y' : hτ.exterior, a (J x) = outer hτ (y.1, y') ∧ χ y' = ι (χ y.2)

variable {hτ χ σ ι a J} {k : Fin 3}

namespace IsConjugation

section

variable (h : IsConjugation hτ χ σ ι a J)
include h

/-- The coordinates over an arc. -/
theorem levelMap_apply (hσ : IsFilling k τ χ σ) (x : M) : levelMap hτ χ σ k (a (J x)) =
    ((levelMap hτ χ σ k (a x)).1, ι (levelMap hτ χ σ k (a x)).2) := by
  obtain ⟨p, hp⟩ | ⟨y, hy⟩ := exists_plane_or_outer hτ (a x)
  · have hp' : conjugate p ∈ planePart := (imbalance_conjugate p).trans_ne p.2
    rw [h.apply_plane hp.symm (q := ⟨_, hp'⟩) rfl, ← hp, levelMap_plane, levelMap_plane]
    exact Prod.ext (angle_conjugate _) ((congrArg σ (tube_conjugate k p)).trans
      (h.apply_tube _ _).symm)
  · obtain ⟨y', hy', hyy'⟩ := h.apply_exterior hy.symm
    rw [hy', ← hy, levelMap_outer hτ hσ, levelMap_outer hτ hσ, hyy']

theorem notMem_tubeBox {b : ℝ} {q : ℝ × Y'} (hq : q ∉ tubeBox σ b) : (q.1, ι q.2) ∉ tubeBox σ b :=
  fun ⟨h1, ⟨z, w⟩, h2, h3⟩ => hq ⟨h1, (z⁻¹, conj w), (Complex.norm_conj w).trans_le h2,
    (h.apply_tube z w).symm.trans ((congrArg ι h3).trans (h.involutive q.2))⟩

end

variable [TopologicalSpace M]
  {S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi} {c : ℝ → Circle}
  (h : IsConjugation hτ χ S.tube ι a J) (hS : IsLevelSum hτ χ k c a S) (ha : a.Injective)
include h hS ha

/-- **The side of the plane.** -/
theorem apply_inner (hr : S.radius 0 < 1 / 8) {p : ProjectivePlane} (hp : p ∈ S.inner.source) :
    conjugate p ∈ S.inner.source ∧ J (S.inner p) = S.inner (conjugate p) := by
  have hp' : conjugate p ∈ S.inner.source := by
    rw [S.source_inner, latitudeMap_image_eq S.radius_pos.le hr] at hp ⊢
    simpa only [mem_compl_iff, mem_ofPred_eq, share_conjugate] using hp
  obtain ⟨s, hs⟩ := hS.exists_apply_inner
  obtain ⟨q, hq, hq'⟩ := hs p hp
  obtain ⟨q', h1, h2⟩ := hs _ hp'
  refine ⟨hp', ha ((h.apply_plane hq ?_).trans h1.symm)⟩
  simp only [h2, hq', conjugate_monomial, share_conjugate]

/-- **The side of the cylinder.** -/
theorem apply_outer [T2Space Y'] (hσ : IsFilling k τ χ S.tube) {q : ℝ × Y'}
    (hq : q ∈ S.outer.source) :
    (q.1, ι q.2) ∈ S.outer.source ∧ J (S.outer q) = S.outer (q.1, ι q.2) := by
  have hq' : (q.1, ι q.2) ∈ S.outer.source := by
    rw [S.source_outer] at hq ⊢
    exact h.notMem_tubeBox hq
  obtain ⟨L, hL, hLs, -⟩ := exists_levels hτ hσ
  refine ⟨hq', ha (L.injOn (hLs.ge ?_) (hLs.ge (hS.apply_outer_mem hq')) ?_)⟩
  · refine (hS.apply_outer_mem hq).imp ?_ fun h1 => ?_
    · rintro ⟨y, hy⟩
      obtain ⟨y', hy', -⟩ := h.apply_exterior hy.symm
      exact ⟨_, hy'.symm⟩
    · rw [mem_preimage, ← levelMap_fst hτ hσ] at h1 ⊢
      rwa [h.levelMap_apply hσ]
  · rw [hL, hL, h.levelMap_apply hσ]
    obtain ⟨t, y⟩ := q
    by_cases hy : y ∈ range S.tube
    · obtain ⟨⟨z, w⟩, rfl⟩ := hy
      obtain ⟨l, -, hl⟩ := hS.exists_apply_outer
      simp only [h.apply_tube] at hq' ⊢
      rw [hl t z w hq, hl t _ _ hq', h.apply_tube, Complex.norm_conj, map_mul, Complex.conj_ofReal]
    · obtain ⟨m, hm⟩ := hS.exists_apply_outer_eq
      rw [hm _ hq (.inl hy), hm _ hq' (.inl fun ⟨⟨z, w⟩, hzw⟩ => hy ⟨(z⁻¹, conj w), ?_⟩)]
      exact (h.apply_tube z w).symm.trans ((congrArg ι hzw).trans (h.involutive y))

end IsConjugation

end FurtherProofs.SkeinTriangle
