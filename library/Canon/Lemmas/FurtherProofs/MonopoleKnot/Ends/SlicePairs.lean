/-
Pairs on a cylinder over a closed three-manifold as paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator

/-!
# Pairs on a cylinder as paths of sections

A pair of a one-form and a spinor on the cylinder over a closed three-manifold is a path of triples
of a function, a one-form and a spinor on the slice.  The triples are the sections of one bundle,
and so the extended Hessian is an operator on its smooth sections, as in the linear theory of
manifolds with cylindrical ends.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.pairs`: the bundle.
* `FurtherProofs.MonopoleKnot.SliceDatum.sectionEquiv`: triples as sections.
* `FurtherProofs.MonopoleKnot.SliceDatum.hessian`: the extended Hessian.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isParallel_slicePair`: the pairs on the cylinder.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory WithLp MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The values of a function, a one-form and a spinor on a slice. -/
abbrev SlicePair : Type := WithLp 2 (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) × ℍ[ℝ])

/-- A one-form on the cylinder is a function and a one-form on the slice. -/
def slicePair : PairSpace ≃ₗᵢ[ℝ] SlicePair :=
  LinearIsometryEquiv.withLpProdCongr 2 (consForm 3 ℝ).symm (.refl ℝ ℍ[ℝ])

namespace SliceDatum

variable (D : SliceDatum)

/-- The bundle of the functions, the one-forms and the spinors on the slice. -/
def pairs : MetricBundle D.metric SlicePair :=
  ((MetricBundle.trivial D.metric ℝ).prod (MetricBundle.trivial D.metric ℝ).forms).prod
    (sliceSpinors D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).toMetricBundle

/-- **Pairs on the cylinder** are paths of triples on the slice. -/
theorem isParallel_slicePair :
    IsParallel D.spinc.pairs D.pairs.cylinder slicePair.toLinearEquiv.toLinearMap := by
  have h := (MetricBundle.trivial D.metric ℝ).isParallel_consForm.symm
  rw [cylinder_trivial] at h
  refine ⟨fun hk p => ofLp_injective 2 (Prod.ext (h.turn hk p.fst) rfl), fun {k p} hk i q =>
    ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · refine Eq.trans ?_ (h.form hk i q.fst)
    exact Fin.cases rfl (fun _ => rfl) i
  · exact Fin.cases rfl (fun _ => rfl) i

/-- The triple of a function, a variation of the connection and one of the spinor as a section. -/
def toSection (w : Extended D.Slice) (y : D.Slice) : SlicePair :=
  toLp 2 (toLp 2 (w.1 y, toLp 2 fun i => w.2.1 y i / 2),
    toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero w.2.2 y)

/-- A field on the cylinder as a path of sections. -/
theorem slicePair_pathEquiv (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice)
    (p : ℝ × D.Slice) : slicePair (D.pathEquiv (c, z) p) = D.toSection (c p.1, z p.1) p.2 := rfl

/-- The section of a triple is smooth if the triple is. -/
theorem isSmooth_toSection {w : Extended D.Slice} (hw : IsSmoothExtended w) :
    D.pairs.IsSmooth (D.toSection w) := by
  have h : D.spinc.pairs.IsSmooth (D.pathEquiv (fun _ => w.1, fun _ => w.2)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2
      ((hw.1.prodMk_space (hw.2.1.prodMk_space hw.2.2)).comp contMDiff_snd)
  exact (D.isParallel_slicePair.isSmooth h).slice 0

theorem toSection_add (w w' : Extended D.Slice) :
    D.toSection (w + w') = D.toSection w + D.toSection w' := funext fun y =>
  (congrArg slicePair (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (fun _ => w.1) (fun _ => w'.1) (fun _ => w.2) (fun _ => w'.2) (0, y))).trans (map_add _ _ _)

theorem toSection_smul (c : ℝ) (w : Extended D.Slice) :
    D.toSection (c • w) = c • D.toSection w := funext fun y =>
  (congrArg slicePair (toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (fun _ => w.1) (fun _ => w.2) (0, y) fun _ => c)).trans (map_smul _ _ _)

theorem norm_toSection (w : Extended D.Slice) (y : D.Slice) :
    ‖D.toSection w y‖ = ‖extendedSection w y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq (extendedSection w y), inner_extendedSection, toSection,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_toSpinor, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
  ring

/-- Triples of a function and a variation as sections of the bundle. -/
def toSections : FrameFields D.isLocalFrameOn SpinorPair →ₗᵢ[ℝ] SmoothSection D.pairs where
  toFun v := .mk D.pairs (D.toSection (extendedSection.symm v))
    (D.isSmooth_toSection (isSmoothExtended_symm v.contMDiff))
  map_add' v w := DFunLike.ext _ _ fun y => congrFun ((congrArg D.toSection
    (map_add extendedSection.symm ⇑v ⇑w)).trans (D.toSection_add _ _)) y
  map_smul' c v := DFunLike.ext _ _ fun y => congrFun ((congrArg D.toSection
    (map_smul extendedSection.symm c ⇑v)).trans (D.toSection_smul _ _)) y
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      FrameFields.inner_def]
    have h (y : D.Slice) : ⟪D.toSection (extendedSection.symm v) y,
        D.toSection (extendedSection.symm v) y⟫ = ⟪v y, v y⟫ := by
      rw [real_inner_self_eq_norm_sq, norm_toSection, extendedSection.apply_symm_apply,
        real_inner_self_eq_norm_sq]
    exact integral_congr_ae (μ := frameVolume D.frame) (ae_of_all _ h)

theorem surjective_toSections : Function.Surjective D.toSections := fun s => by
  obtain ⟨⟨c, z⟩, hc⟩ := D.pathEquiv.surjective fun p => slicePair.symm (s p.2)
  have h1 : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)) := by
    rw [hc]
    exact D.isParallel_slicePair.symm.isSmooth s.isSmooth.comp_snd
  have h2 := ((isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).1 h1).comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun y : D.Slice => ((0 : ℝ), y))
  have h3 : IsSmoothExtended (c 0, z 0) := ⟨contDiff_fst.comp_contMDiff h2,
    (contDiff_fst.comp contDiff_snd).comp_contMDiff h2,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h2⟩
  refine ⟨.mk _ (extendedSection (c 0, z 0)) (contMDiff_extendedSection h3),
    DFunLike.ext _ _ fun y => ?_⟩
  show D.toSection (extendedSection.symm (extendedSection (c 0, z 0))) y = s y
  rw [extendedSection.symm_apply_apply, ← D.slicePair_pathEquiv c z (0, y), hc,
    slicePair.apply_symm_apply]

/-- Triples of a function and a variation are the sections of the bundle. -/
def sectionEquiv : FrameFields D.isLocalFrameOn SpinorPair ≃ₗᵢ[ℝ] SmoothSection D.pairs :=
  .ofSurjective D.toSections D.surjective_toSections

/-- The extended Hessian at a smooth pair as an operator on the sections of the bundle. -/
def hessian {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    Module.End ℝ (SmoothSection D.pairs) :=
  D.sectionEquiv.toLinearEquiv.conj (sliceOperator (SeibergWitten.contMDiff_direction
    D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero) D.isTame.smooth hx)

end SliceDatum

end FurtherProofs.MonopoleKnot
