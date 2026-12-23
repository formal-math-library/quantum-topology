import Canon.Lemmas.Manifold.Pontryagin.DataExists
import Canon.Published2.ProjectionConnection

/-!
# Tangent bundles as direct summands of trivial bundles

## Main definitions

* `Published2.ProjectionConnection.Summand.ofTangentData`,
  `Published2.ProjectionConnection.Summand.tangentData`: the tangent bundle as a direct summand of
  a trivial bundle, from and to the coordinates of its inclusion and projection.

## Main results

* `Published2.ProjectionConnection.exists_summand_tangentSpace`: the tangent bundle of a compact
  manifold is a direct summand of a trivial bundle.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.ProjectionConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A family of linear maps of a finite-dimensional space is smooth if its values are. -/
private theorem contMDiffAt_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {A : M → F →L[ℝ] G} {x : M}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => A y v) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ A x := by
  let b := Module.finBasis ℝ F
  have hA : A = fun y => ∑ i,
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (A y (b i)) := by
    funext y
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    simp [Finsupp.single_apply]
  rw [hA]
  exact contMDiffAt_finsetSum fun i _ => (ContinuousLinearMap.smulRightL ℝ F G
    (LinearMap.toContinuousLinearMap (b.coord i))).contMDiff.contMDiffAt.comp x (h (b i))

variable [IsManifold I ∞ M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inclusion and the projection of the tangent bundle as families of linear maps of the model
space. -/
def Summand.tangentData [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (S : Summand I E (TangentSpace I (M := M)) W) : Manifold.TangentData I M W where
  incl := S.incl
  proj := S.proj
  proj_incl := S.proj_incl
  smooth_incl x := contMDiffAt_clm fun v => by
    let e := trivializationAt E (TangentSpace I (M := M)) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ..
    have he : ∀ᶠ y in 𝓝 x, (e ⟨y, e.symmL ℝ y v⟩).2 = v := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      rw [e.symmL_apply hy]
      exact congrArg Prod.snd (e.apply_mk_symm hy v)
    have hs : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, e.symmL ℝ y v⟩ : TotalSpace _ _)) x :=
      (e.contMDiffAt_section_iff hx).2 (contMDiffAt_const.congr_of_eventuallyEq he)
    refine ((S.contMDiff_incl _).comp x hs).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (fun L : E →L[ℝ] E => S.incl y (L v))
      (TangentBundle.symmL_trivializationAt_eq_core (by simpa [e] using hy)).symm
  smooth_proj x := contMDiffAt_clm fun w =>
    (contMDiffAt_totalSpace.1 (S.contMDiff_proj.comp (contMDiff_id.prodMk contMDiff_const) x)).2

/-- The tangent bundle as a direct summand of a trivial bundle, when the inclusion and the
projection are given as families of linear maps of the model space. -/
def Summand.ofTangentData (D : Manifold.TangentData I M W) :
    Summand I E (TangentSpace I (M := M)) W where
  incl := D.incl
  proj := D.proj
  proj_incl := D.proj_incl
  contMDiff_incl v := by
    have h1 : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞ (fun u : TotalSpace E (TangentSpace I (M := M)) =>
        u.1) v := Bundle.contMDiff_proj _ v
    have h2 := ((contMDiffAt_totalSpace (f := id)).1 (contMDiffAt_id (x := v) (n := ∞)
      (I := I.prod 𝓘(ℝ, E)))).2
    refine ((ContMDiffAt.comp v (D.smooth_incl v.1) h1).clm_apply h2).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) v.1)]
      with u hu
    refine congrArg (D.incl u.1) ?_
    exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source u.1, hu⟩,
      mem_extChartAt_source u.1⟩).trans (tangentCoordChange_self (mem_extChartAt_source u.1))).symm
  contMDiff_proj p := contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst,
    (ContMDiffAt.comp p (D.smooth_proj p.1) contMDiffAt_fst).clm_apply contMDiffAt_snd⟩

variable (I M) in
/-- The tangent bundle of a compact manifold is a direct summand of a trivial bundle. -/
theorem exists_summand_tangentSpace [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] :
    ∃ n : ℕ, Nonempty (Summand I E (TangentSpace I (M := M)) (ℝ × (Fin n → E))) :=
  let ⟨n, ⟨D⟩⟩ := Manifold.nonempty_tangentData I M
  ⟨n, ⟨.ofTangentData D⟩⟩

end Published2.ProjectionConnection
