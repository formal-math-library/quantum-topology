/-
Graphs of differentials in the cotangent bundle of a complex vector space.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianPair
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CotangentForm
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeRoot
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Lagrangians in the cotangent bundle of a vector space

Over an open subset of `ℂⁿ` the graph of the differential of a holomorphic function is a complex
Lagrangian in `T*ℂⁿ`.

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.graphLagrangian f S`: the graph of the differential of
  `f` with a spin structure `S`.
* `FurtherTheory.LagrangianFloer.Cotangent.root`: the spin structure of a volume form on the graph.
* `FurtherTheory.LagrangianFloer.Cotangent.pair f S₀ S₁`: the zero section and the graph.
-/

open Set Function Module Manifold Topology Bundle TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.Cotangent

variable {n : ℕ} {U : Opens (Coord n)}

/-- The holomorphic functions on an open subset of `ℂⁿ`, with any values outside it. -/
abbrev HolomorphicOn (U : Opens (Coord n)) : Type :=
  {f : Coord n → ℂ // AnalyticOnNhd ℂ f U}

variable (f : HolomorphicOn U)

/-- The graph of the differential of a holomorphic function on an open set. -/
def graph : Set (Coord n × Coord n) :=
  {x | x.1 ∈ U ∧ x.2 = fun i => fderiv ℂ f.1 x.1 (Pi.single i 1)}

/-- The point of the graph over a point of the base. -/
def graphMap (q : Coord n) : Coord n × Coord n :=
  (q, fun i => fderiv ℂ f.1 q (Pi.single i 1))

/-- The derivative of the parametrisation of the graph. -/
theorem hasFDerivAt_graphMap {q : Coord n} (hq : q ∈ U) : HasFDerivAt (graphMap f)
    ((ContinuousLinearMap.id ℂ (Coord n)).prod (ContinuousLinearMap.pi fun i =>
      (fderiv ℂ (fderiv ℂ f.1) q).flip (Pi.single i 1))) q := by
  have h := (f.2.fderiv q hq).differentiableAt.hasFDerivAt
  refine (hasFDerivAt_id q).prodMk (hasFDerivAt_pi.2 fun i => ?_)
  exact (h.clm_apply (hasFDerivAt_const (Pi.single i 1) q)).congr_fderiv (by ext; simp)

/-- The parametrisation of the graph is holomorphic. -/
theorem analyticOnNhd_graphMap : AnalyticOnNhd ℂ (graphMap f) U := fun q hq =>
  analyticAt_id.prod (analyticAt_pi_iff.2 fun i =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Coord n)).analyticAt _).comp
      (f.2.fderiv q hq))

/-- The graph of the differential is isotropic. -/
theorem bilin_fderiv_graphMap {q : Coord n} (hq : q ∈ U) (u v : Coord n) :
    bilin n (fderiv ℂ (graphMap f) q u) (fderiv ℂ (graphMap f) q v) = 0 := by
  have h : ∀ u v : Coord n, ∑ i, fderiv ℂ (fderiv ℂ f.1) q u (Pi.single i 1) * v i =
      fderiv ℂ (fderiv ℂ f.1) q u v := fun u v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hs : IsSymmSndFDerivAt ℂ f.1 q :=
    ((f.2 q hq).contDiffAt (n := ω)).isSymmSndFDerivAt (by simp)
  rw [(hasFDerivAt_graphMap f hq).fderiv]
  simp only [bilin_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.flip_apply, Finset.sum_sub_distrib, h]
  exact sub_eq_zero.2 (hs u v)

/-- The graph lies over the open set. -/
def graphHomeomorph : graph f ≃ₜ U where
  toFun x := ⟨x.1.1, x.2.1⟩
  invFun q := ⟨graphMap f q, q.2, rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1
    (analyticOnNhd_graphMap f).continuousOn).subtype_mk _

/-- The projection of the graph to the base. -/
def projection (x : graph f) : Coord n :=
  x.1.1

/-- The projection of the graph is an open embedding. -/
theorem isOpenEmbedding_projection : IsOpenEmbedding (projection f) :=
  U.isOpen.isOpenEmbedding_subtypeVal.comp (graphHomeomorph f).isOpenEmbedding

variable [Nonempty U]

instance : Nonempty (graph f) :=
  (graphHomeomorph f).surjective.nonempty

/-- The complex structure of the graph, with the projection as its chart. -/
abbrev graphChartedSpace : ChartedSpace (Coord n) (graph f) :=
  (isOpenEmbedding_projection f).singletonChartedSpace

attribute [local instance] graphChartedSpace

/-- The graph is a complex manifold. -/
theorem graph_isManifold : IsManifold 𝓘(ℂ, Coord n) ω (graph f) :=
  (isOpenEmbedding_projection f).isManifold_singleton

attribute [local instance] graph_isManifold

/-- The projection of the graph is holomorphic. -/
theorem contMDiff_projection : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω (projection f) :=
  contMDiff_isOpenEmbedding (isOpenEmbedding_projection f)

/-- The derivative of the inclusion of the graph. -/
theorem hasMFDerivAt_val (x : graph f) :
    HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : graph f → _) x
      ((fderiv ℂ (graphMap f) x.1.1).comp
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) x)) := by
  have h := (hasFDerivAt_graphMap f x.2.1).differentiableAt.hasFDerivAt.hasMFDerivAt.comp x
    ((contMDiff_projection f).mdifferentiable (by simp) x).hasMFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Prod.ext rfl y.2.2)

/-- The inclusion of the graph is holomorphic. -/
theorem contMDiff_val :
    ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) ω (Subtype.val : graph f → _) := fun x =>
  (ContMDiffAt.comp x (g := graphMap f) (f := projection f)
    (analyticOnNhd_graphMap f x.1.1 x.2.1).contDiffAt.contMDiffAt
      (contMDiff_projection f x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Prod.ext rfl y.2.2)

/-- The graph of the differential of a holomorphic function, with a spin structure. -/
def graphLagrangian (S : CanonicalRoot n (graph f)) :
    SpinLagrangian (isHolomorphicSymplecticForm_form (n := n)) where
  carrier := graph f
  isSmoothEmbedding := by
    refine ⟨SkeinFloer.isImmersion_of_injective_mfderiv (contMDiff_val f) fun x => ?_,
      IsEmbedding.subtypeVal⟩
    rw [(hasMFDerivAt_val f x).mfderiv, (hasFDerivAt_graphMap f x.2.1).fderiv]
    exact fun u v h => (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mfderiv_injective
      (mem_chart_source _ x) (congrArg Prod.fst h)
  isotropic x v w := by
    rw [(hasMFDerivAt_val f x).mfderiv]
    exact bilin_fderiv_graphMap f x.2.1 _ _
  spin := S

/-- The form `w dq₁ ∧ ⋯ ∧ dqₙ` on the graph, for a function `w` on it. -/
def graphVolume (w : graph f → ℂ) (x : graph f) : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ :=
  w x • (coordVolume n).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) x)

/-- For a nowhere vanishing function `w` this is a volume form. -/
theorem isVolumeForm_graphVolume {w : graph f → ℂ} (hw : Continuous w) (hw0 : ∀ x, w x ≠ 0) :
    SkeinFloer.IsVolumeForm (graphVolume f w) where
  ne_zero x h := by
    have hs := (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mfderiv_surjective
      (mem_chart_source _ x)
    choose v hv using fun i : Fin n => hs (Pi.single i 1)
    have h₁ : w x * coordVolume n (fun i => Pi.single i 1) = 0 := by
      rw [← funext hv]
      exact congrArg (fun η : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ => η v) h
    rw [coordVolume_apply, det_coordVectors, mul_one] at h₁
    exact hw0 x h₁
  continuous := by
    have hT : Continuous fun v : TangentBundle 𝓘(ℂ, Coord n) (graph f) =>
        ((tangentMap 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) v).2 : Coord n) :=
      (contMDiff_snd_tangentBundle_modelSpace (Coord n) 𝓘(ℂ, Coord n) (n := 0)).continuous.comp
        ((contMDiff_projection f).continuous_tangentMap (by simp))
    have hv : ∀ (x : graph f) (v : TangentBundle 𝓘(ℂ, Coord n) (graph f)), v.proj = x →
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) x v.2 : Coord n) =
          (tangentMap 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) v).2 := by
      rintro x v rfl
      rfl
    refine ((hw.comp (continuous_fst.comp continuous_subtype_val)).mul ((coordVolume n).cont.comp
      (continuous_pi fun i => hT.comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val))))).congr fun p => ?_
    exact congrArg (w p.1.1 * coordVolume n ·) (funext fun i => (hv _ _ (p.2 i)).symm)

/-- The spin structure of the graph with a section whose square is `w dq₁ ∧ ⋯ ∧ dqₙ`. -/
def root {w : graph f → ℂ} (hw : Continuous w) (hw0 : ∀ x, w x ≠ 0) : CanonicalRoot n (graph f) :=
  SkeinFloer.volumeRoot (isVolumeForm_graphVolume f hw hw0)

/-- The zero function. -/
def zeroOn (U : Opens (Coord n)) : HolomorphicOn U :=
  ⟨0, fun _ _ => analyticAt_const⟩

omit [Nonempty U] in
/-- The graph of the differential of the zero function is the zero section. -/
theorem mem_graph_zeroOn {x : Coord n × Coord n} : x ∈ graph (zeroOn U) ↔ x.1 ∈ U ∧ x.2 = 0 := by
  have h : (fun i => fderiv ℂ (zeroOn U).1 x.1 (Pi.single i 1)) = 0 := funext fun i => by
    simp [zeroOn]
  rw [graph, mem_ofPred_eq, h]

/-- The zero section over an open set and the graph of the differential of a function on it, with
spin structures. -/
abbrev pair (S₀ : CanonicalRoot n (graph (zeroOn U))) (S₁ : CanonicalRoot n (graph f)) :
    LagrangianPair n where
  fst := graphLagrangian (zeroOn U) S₀
  snd := graphLagrangian f S₁

end FurtherTheory.LagrangianFloer.Cotangent

end
