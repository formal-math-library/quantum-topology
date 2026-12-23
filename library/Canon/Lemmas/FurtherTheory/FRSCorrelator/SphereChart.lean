/-
The round sphere without a point is a plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.Manifold.MovePoints

/-!
# Charts of the round sphere

The complement of any point of the round sphere is the image of a positive chart defined on the
whole plane.

## Main results

* `FurtherTheory.FRSCorrelator.exists_planeChart`: the chart.
-/

open CategoryTheory MonoidalCategory Set Filter Function DefectTQFT.FRS
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets BordismB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A]

/-- The plane covers the sphere up to a point. -/
theorem range_worldPt : range SphereSketch.worldPt = {toSheet (ofSpace (-1, 0, 0))}ᶜ := by
  ext x
  have h1 : 0 < sqLength ((-1, 0, 0) : ℝ × ℝ × ℝ) := by norm_num [sqLength]
  constructor
  · rintro ⟨q, rfl⟩ e
    have e' := toSheet.injective (mem_singleton_iff.1 e)
    have h := one_add_spherePos_planePt_pos (SphereSketch.planeTilt q)
    rw [e', spherePos_ofSpace h1] at h
    norm_num [sqLength] at h
  · intro hx
    have h : 0 < 1 + (spherePos (toSheet.symm x)).1 := by
      by_contra h
      refine hx (mem_singleton_iff.2 ?_)
      rw [← eq_missing h, ofSpace_spherePos, toSheet.apply_symm_apply]
    refine ⟨((planeCoord (toSheet.symm x)).1, (planeCoord (toSheet.symm x)).2 +
      SphereSketch.tilt * (planeCoord (toSheet.symm x)).1), ?_⟩
    rw [SphereSketch.worldPt, SphereSketch.planeTilt_apply]
    simp only [add_sub_cancel_right, Prod.mk.eta]
    rw [planePt_planeCoord h, toSheet.apply_symm_apply]

theorem isPreconnected_sheet : IsPreconnected (univ : Set Sheet) := by
  have : ConnectedSpace S2 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  rw [← toSheet.surjective.range_eq]
  exact isPreconnected_range toSheet.continuous

/-- **The sphere without a point is a plane.** -/
theorem exists_planeChart (p : Sheet) :
    ∃ Γ : ColumnChart (BareSphere.sheet k A), Γ.dom = univ ∧ range Γ = {p}ᶜ := by
  obtain ⟨ψ, hψ, -, ho, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡∂ 2) (M := Sheet) isOpen_univ isPreconnected_sheet
    (fun x _ => ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x |>.2
      (notMem_boundary_sheet x))
    (mem_univ (toSheet (ofSpace (-1, 0, 0)))) (mem_univ p)
  refine ⟨⟨ψ ∘ SphereSketch.worldPt, univ, isOpen_univ, subset_univ _,
    (ψ.contMDiff.comp SphereSketch.contMDiff_worldPt).contMDiffOn,
    (ψ.injective.comp SphereSketch.worldPt_injective).injOn,
    fun q _ => ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2
      (notMem_boundary_sheet _), fun q _ => ?_⟩, rfl, ?_⟩
  · have key : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (ψ ∘ SphereSketch.worldPt) q v =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (SphereSketch.worldPt q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) SphereSketch.worldPt q v) := fun v =>
      mfderiv_comp_apply q (ψ.contMDiff.mdifferentiableAt (by simp))
        (SphereSketch.contMDiff_worldPt.mdifferentiableAt (by simp)) v
    refine (congrArg₂ (IsPositivePair sheetOrientation (ψ (SphereSketch.worldPt q)))
      (key (1, 0)) (key (0, 1))).mpr ?_
    exact (isPositivePair_mfderiv_iff (ho sheetOrientation _)).2
      (SphereSketch.isPositivePair_worldPt q)
  · have h := image_compl_eq (s := {toSheet (ofSpace (-1, 0, 0))}) ψ.bijective
    rw [image_singleton] at h
    exact ((range_comp _ _).trans (congrArg _ range_worldPt)).trans
      (h.trans (congrArg (fun x : Sheet => ({x}ᶜ : Set Sheet)) hψ))

end FurtherTheory.FRSCorrelator

end
