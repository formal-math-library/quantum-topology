/-
The area of surfaces with boundary on an exact Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass
import Canon.Lemmas.StatementNotions.CurveArea.PositiveArea

/-!
# The area of surfaces with boundary on an exact Lagrangian

When the form is `dθ` for a one-form `θ` that vanishes on `L`, a surface with boundary on `L` has
area zero by Stokes' theorem.  A bare map whose area form is positive wherever its derivative does
not vanish has positive area.

## Main results

* `SkeinCount.integral_pullback_extDeriv_eq_zero`: the area for an exact form.
* `SkeinCount.integral_pos_of_forall_pos`: bare maps of positive area.
-/

open Filter Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A vector tangent to the boundary of a surface is the velocity of a curve in the boundary. -/
theorem exists_boundary_curve {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    ∃ γ : ℝ → S, γ 0 = p ∧ (∀ᶠ t in 𝓝 0, γ t ∈ (𝓡∂ 2).boundary S) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 2) from v)) := by
  set e := extChartAt (𝓡∂ 2) p
  let l : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e p + t • v
  have hl0 : l 0 = e p := by simp [l]
  have hp0 : e p 0 = 0 := (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source p)).1 hp
  have hr : ∀ t, l t ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [l, hp0, hv]
  have hlc : Continuous l := by fun_prop
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), l t ∈ e.target := by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p
    exact (tendsto_nhdsWithin_iff.2 ⟨hl0 ▸ hlc.tendsto 0, Eventually.of_forall hr⟩).eventually h
  refine ⟨e.symm ∘ l, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hl0]
    exact extChartAt_to_inv p
  · filter_upwards [ht] with t ht
    refine (isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target ht)).2 ?_
    rw [e.right_inv ht]
    simp [l, hp0, hv]
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) e.symm (range (𝓡∂ 2)) (l 0)
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) e.symm (range (𝓡∂ 2)) (l 0)) := by
      rw [hl0]
      exact (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target p)).hasMFDerivWithinAt
    have h2 : HasFDerivAt l ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const v).const_add (e p)
    have h3 := (h1.comp (s := univ) 0 h2.hasMFDerivAt.hasMFDerivWithinAt
      fun t _ => hr t).hasMFDerivAt univ_mem
    refine h3.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun t => ?_
    have h4 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ 2)
      (mem_chart_source _ p)
    have h5 : tangentCoordChange (𝓡∂ 2) p p p ((show ℝ from t) • v) = (show ℝ from t) • v :=
      tangentCoordChange_self (mem_extChartAt_source p)
    rw [hl0]
    exact (DFunLike.congr_fun h4 ((show ℝ from t) • v)).trans h5

/-- The one-form `θ` **vanishes on the set** `L`: on the velocities of the curves in `L`. -/
def VanishesOn (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (L : Set X) : Prop :=
  ∀ γ : ℝ → X, (∀ᶠ t in 𝓝 0, γ t ∈ L) → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 →
    θ (γ 0) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ)] = 0

/-- The area of a compact surface for an exact form `dθ` is zero when its boundary lies in a set on
which `θ` vanishes. -/
theorem integral_pullback_extDeriv_eq_zero {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm 𝓘(ℝ, E) θ)
    {L : Set X} (hL : VanishesOn θ L) {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) L) :
    integral (𝓡∂ 2) o (pullback (𝓡∂ 2) 𝓘(ℝ, E) u (Manifold.extDeriv 𝓘(ℝ, E) θ)) = 0 := by
  rw [← extDeriv_pullback hθ hu]
  refine integral_extDeriv_eq_zero_of_tangential o (hθ.pullback hu) fun p hp v hv => ?_
  obtain ⟨γ, rfl, hγ, hd⟩ := exists_boundary_curve hp (hv 0)
  have h2 := (hu (γ 0)).mdifferentiableAt (by simp)
  have h3 := h2.hasMFDerivAt.comp 0 hd
  have h4 := hL (u ∘ γ) (hγ.mono fun t ht => hb ht) h3.mdifferentiableAt
  rw [h3.mfderiv] at h4
  refine Eq.trans (congrArg (θ (u (γ 0))) (funext fun i => ?_)) h4
  obtain rfl := Subsingleton.elim i 0
  exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ 0)) (one_smul ℝ (v 0)).symm

/-- A map with derivative zero is locally constant. -/
theorem isLocallyConstant_of_mfderiv_eq_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (h : ∀ p, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p = 0) :
    IsLocallyConstant u := by
  refine (IsLocallyConstant.iff_eventually_eq u).2 fun p => ?_
  set U := u ⁻¹' (chartAt E (u p)).source
  have hU : IsOpen U := (chartAt E (u p)).open_source.preimage hu.continuous
  have hpU : p ∈ U := mem_chart_source E (u p)
  have hc : ∀ q ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (u p)) (u q) := fun q hq =>
    mdifferentiableAt_atlas (chart_mem_atlas E (u p)) hq
  have hd : ∀ q, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u q := fun q =>
    (hu q).mdifferentiableAt (by simp)
  filter_upwards [eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) hU (s := chartAt E (u p) ∘ u)
    (fun q hq => (hc q hq).comp q (hd q)) (fun q hq => by
      rw [mfderiv_comp q (hc q hq) (hd q), h q]
      exact ContinuousLinearMap.comp_zero _) hpU, hU.mem_nhds hpU] with q hq hqU
  exact (chartAt E (u p)).injOn hqU hpU hq

/-- A bare map has positive area when its area form is positive wherever its derivative does not
vanish. -/
theorem integral_pos_of_forall_pos {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hpos : ∀ q, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)) ≠ 0 →
      0 < σ.toFun (u.toFun q)
        ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)),
          mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 0 (1 : ℝ))])
    (hzero : ∀ q, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)) = 0 →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 0 (1 : ℝ)) = 0) (p : u.carrier) :
    0 < integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) := by
  let v : SkeinsOnBranes.NodalMap E X :=
    { carrier := u.carrier
      orientation := BorderedRiemannSurface.orientation u.carrier
      orientation_eq := fun _ => rfl
      toFun := u.toFun
      contMDiff_toFun := hu
      nodes := ∅
      isNodeSet := SkeinsOnBranes.isNodeSet_empty _ }
  obtain ⟨q, hq⟩ : ∃ q, v.partialDeriv q 1 ≠ 0 := by
    by_contra! hall
    have hd : ∀ q, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q = 0 := fun q => by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
      have hi : v.partialDeriv q i = 0 := by
        fin_cases i
        exacts [hzero q (hall q), hall q]
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact hi
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact hne ((isLocallyConstant_of_mfderiv_eq_zero hu hd).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hq mem_connectedComponent)
  refine StatementNotions.CurveArea.integral_pullback_pos
    (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1 v (fun q => ?_) ⟨q, hpos q hq⟩
  by_cases h0 : v.partialDeriv q 1 = 0
  · rw [h0]
    exact ((σ.toFun (v.toFun q)).map_coord_zero 0 rfl).ge
  · exact (hpos q h0).le

end SkeinCount
