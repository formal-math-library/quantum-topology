/-
Unit fields in the charts of a 3-manifold are unit vector fields on the manifold.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Unit vector fields and their components

A unit field is given by its components in the charts of an atlas. The components are those of one
smooth vector field on the manifold, and the components of every smooth vector field of length one
are a unit field.

## Main results

* `InstantonFloer.Admissible.UnitField.exists_vectorField`: the vector field of a unit field.
* `InstantonFloer.Admissible.exists_unitField`: the unit field of a vector field.
-/

open Set Filter Function InstantonWeb VectorField
open scoped Manifold ContDiff Topology

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {i : A.Index} {x : Coord 3}

theorem isFree_of_mem (hx : x ∈ A.domain i) : IsFree (A.axes i) x :=
  not_not.1 fun h => notMem_empty _ ((A.chart_mem_iff i x hx).2 h)

/-- The differential of a change of charts between the differentials of the charts. -/
theorem mfderiv_chart_lift {j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : A.IsLift i j U ψ) (hx : x ∈ U) (v : Coord 3) :
    mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (ψ x) (fderiv ℝ ψ x v) =
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x v := by
  obtain ⟨hU, hi, hj, hψ, hc⟩ := h
  have hψ' : MDifferentiableAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ψ x :=
    ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
  have he : A.chart j ∘ ψ =ᶠ[𝓝 x] A.chart i := by
    filter_upwards [hU.mem_nhds hx] with r hr using hc r hr
  rw [← mfderiv_eq_fderiv, ← he.mfderiv_eq, mfderiv_comp x
    ((A.contMDiffAt_chart j _ (hj hx) (isFree_of_mem (hj hx))).mdifferentiableAt (by simp)) hψ']
  rfl

variable [IsManifold I ∞ M]

theorem isLocalDiffeomorphAt_chart (hx : x ∈ A.domain i) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) I ∞ (A.chart i) x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (by filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
          using A.contMDiffAt_chart i y hy (isFree_of_mem hy))
    (A.bijective_mfderiv i x hx (isFree_of_mem hx))

/-- **The vector field of a unit field**: its components in the charts are those of the unit
field. -/
theorem UnitField.exists_vectorField (ξ : UnitField g) : ∃ X : (p : M) → TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)) ∧
      ∀ i, ∀ x ∈ A.domain i,
        mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = X (A.chart i x) := by
  choose j y hy hp using A.exists_chart
  let X : (p : M) → TangentSpace I p := fun p =>
    mfderiv 𝓘(ℝ, Coord 3) I (A.chart (j p)) (y p) (ξ.toFun (j p) (y p))
  have hX : ∀ i, ∀ x ∈ A.domain i,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = X (A.chart i x) := by
    intro i x hx
    obtain ⟨U, ψ, hU, hxU, hUi, hψx, hj, hψ, hc⟩ :=
      A.exists_lift i (j (A.chart i x)) x hx _ (hy _) (hp _).symm
    have hl : A.IsLift i (j (A.chart i x)) U ψ := ⟨hU, hUi, hj, hψ, hc⟩
    rw [← mfderiv_chart_lift hl hxU, ξ.fderiv_lift _ _ _ _ hl x hxU, hψx]
  refine ⟨X, fun p => ?_, hX⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have h := isLocalDiffeomorphAt_chart hx
  have hf : h.localInverse (A.chart i x) = x := h.localInverse_left_inv h.localInverse_mem_target
  let V : (z : Coord 3) → TangentSpace 𝓘(ℝ, Coord 3) z := ξ.toFun i
  have hV : ContMDiffAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3).tangent ∞
      (fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, Coord 3) (Coord 3)))
      (h.localInverse (A.chart i x)) := by
    rw [hf]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2
      ((ξ.contDiffOn_toFun i).contDiffAt ((A.isOpen_domain i).mem_nhds hx))
  refine (ContMDiffAt.mpullback_vectorField_preimage hV
    h.localInverse_contMDiffAt
    ⟨h.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    (by simp)).congr_of_eventuallyEq ?_
  have hn : A.chart i '' (A.domain i ∩ h.localInverse.target) ∈ 𝓝 (A.chart i x) :=
    (A.isOpen_image i _ ((A.isOpen_domain i).inter h.localInverse.open_target)
      inter_subset_left).mem_nhds ⟨x, ⟨hx, h.localInverse_mem_target⟩, rfl⟩
  filter_upwards [hn, h.localInverse_open_source.mem_nhds h.localInverse_mem_source]
  rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩ hs
  have hfz : h.localInverse (A.chart i z) = z := h.localInverse_left_inv hzt
  have hd := h.localInverse.isLocalDiffeomorphAt _ _ _ hs
  have he : h.localInverse ∘ A.chart i =ᶠ[𝓝 z] id :=
    h.localInverse_eqOn_left.eventuallyEq_of_mem (h.localInverse.open_target.mem_nhds hzt)
  refine congrArg (Bundle.TotalSpace.mk (A.chart i z)) ?_
  rw [mpullback_apply, ← hd.mfderivToContinuousLinearEquiv_coe (by simp),
    ContinuousLinearMap.inverse_equiv]
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  rw [← hX i z hz, hfz]
  have hc := mfderiv_comp z (hd.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_chart hz).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc (ξ.toFun i z)).symm

/-- **The unit field of a vector field** of length one: its components in the charts. -/
theorem exists_unitField {X : (p : M) → TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)))
    (hu : ∀ i, ∀ x ∈ A.domain i, ∀ v : Coord 3,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x v = X (A.chart i x) →
        ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν = 1) :
    ∃ ξ : UnitField g, ∀ i, ∀ x ∈ A.domain i,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = X (A.chart i x) := by
  have hv : ∀ i, ∀ x ∈ A.domain i, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
      (mpullback 𝓘(ℝ, Coord 3) I (A.chart i) X x) = X (A.chart i x) := fun i x hx => by
    rw [mpullback_apply, ← (isLocalDiffeomorphAt_chart hx).mfderivToContinuousLinearEquiv_coe
      (by simp), ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  refine ⟨⟨fun i => mpullback 𝓘(ℝ, Coord 3) I (A.chart i) X, fun i x hx => ?_,
    fun i x hx => hu i x hx _ (hv i x hx), fun i j U ψ hl r hr => ?_⟩, hv⟩
  · exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 (ContMDiffAt.mpullback_vectorField_preimage
      (hX _) (isLocalDiffeomorphAt_chart hx).contMDiffAt
      ⟨(isLocalDiffeomorphAt_chart hx).mfderivToContinuousLinearEquiv (by simp), rfl⟩
      (by simp))).contDiffWithinAt
  · refine (A.bijective_mfderiv j _ (hl.2.2.1 hr) (isFree_of_mem (hl.2.2.1 hr))).1 ?_
    refine (mfderiv_chart_lift hl hr _).trans ((hv i r (hl.2.1 hr)).trans ?_)
    exact (hl.2.2.2.2 r hr) ▸ (hv j _ (hl.2.2.1 hr)).symm

end InstantonFloer.Admissible
