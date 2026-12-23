/-
Annular charts in other coordinates.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.AnnularFrames

/-!
# Annular charts in other coordinates

Annular charts of a surface composed with positive maps: the annulus with both directions reversed,
and the annulus about the second circle of the torus.

## Main results

* `HandleCalculus.Gompf.mem_chartSet_comp`: charts composed with positive maps.
* `HandleCalculus.Gompf.isPositive_reverse`, `HandleCalculus.Gompf.isPositive_secondAnnulus`: the
  two maps.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N] {q : Manifold.Orientation J N}

/-- A positive map of the annulus followed by a positive map is a chart. -/
theorem mem_chartSet_comp {F : Circle × ℝ → N} {G : N → S} {p : Circle × ℝ}
    (hF : IsPositive (Surface.circleOrientation.prod Manifold.lineOrientation) q F)
    (hG : IsLocalDiffeomorphAt J (𝓡 2) ∞ G (F p)) (hq : q.PreservesAt o G (F p)) :
    p ∈ chartSet o fun p => G (F p) :=
  ⟨(hF.1 p).comp _ _ hG, hq.comp (hF.2 p) (hG.mdifferentiableAt (by simp))
    ((hF.1 p).mdifferentiableAt (by simp))⟩

/-- The reflection of the line. -/
theorem isPositive_neg :
    IsPositive Manifold.lineOrientation (-Manifold.lineOrientation) fun t : ℝ => -t :=
  ⟨(ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph, fun t =>
    Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by simp)⟩

/-- The reflections of the circle. -/
theorem isPositive_mul_inv (c : Circle) :
    IsPositive Surface.circleOrientation (-Surface.circleOrientation) fun θ => c * θ⁻¹ := by
  have hs : ContMDiff (𝓡 1) (𝓡 1) ∞ fun θ : Circle => c * θ⁻¹ :=
    contMDiff_mul_left.comp (contMDiff_inv (𝓡 1) ∞)
  let Φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun θ => c * θ⁻¹
      invFun := fun θ => c * θ⁻¹
      left_inv := fun θ => by simp
      right_inv := fun θ => by simp
      contMDiff_toFun := hs
      contMDiff_invFun := hs }
  refine ⟨Φ.isLocalDiffeomorph, fun θ => Manifold.Orientation.PreservesAt.comp
    (Surface.preserves_circleOrientation_mul_left c θ⁻¹).neg
    (Surface.reverses_circleOrientation_inv θ)
    (contMDiff_mul_left.mdifferentiableAt one_ne_zero)
    ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero)⟩

/-- The annulus with both directions reversed. -/
theorem isPositive_reverse (c : Circle) :
    IsPositive (Surface.circleOrientation.prod Manifold.lineOrientation)
      (Surface.circleOrientation.prod Manifold.lineOrientation)
      fun p : Circle × ℝ => (c * p.1⁻¹, -p.2) := by
  have h := (isPositive_neg.id_prodMap (o := -Surface.circleOrientation)).comp
    (isPositive_mul_inv c).prodMap_id
  rwa [Manifold.Orientation.neg_prod_neg] at h

/-- The annulus about the second circle of the torus. -/
theorem isPositive_secondAnnulus :
    IsPositive (Surface.circleOrientation.prod Manifold.lineOrientation)
      (Surface.circleOrientation.prod Surface.circleOrientation)
      fun p : Circle × ℝ => (Circle.exp (-p.2), p.1) := by
  have h1 : IsPositive (-Manifold.lineOrientation) (-Surface.circleOrientation) Circle.exp :=
    ⟨isPositive_exp.1, fun t => (isPositive_exp.2 t).neg⟩
  have h2 : IsPositive (Surface.circleOrientation.prod (-Surface.circleOrientation))
      (Surface.circleOrientation.prod Surface.circleOrientation) Prod.swap := by
    refine ⟨(Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph, fun p => ?_⟩
    have h := (Manifold.Orientation.reverses_prod_swap_of_odd Surface.circleOrientation
      Surface.circleOrientation (by simp) p).neg
    rwa [Manifold.Orientation.neg_neg, ← Manifold.Orientation.prod_neg] at h
  exact h2.comp (h1.comp isPositive_neg).id_prodMap

end HandleCalculus.Gompf
