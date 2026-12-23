/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Bundles
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The tangent bundle of a manifold with a smooth action

## Main definitions

* `KTheory.EquivariantVectorBundle.tangent`: the tangent bundle, an equivariant vector bundle.
* `KTheory.EquivariantVectorBundle.derivative`: the derivative of a map to a vector space.
-/

noncomputable section

open Bundle Module Set Topology Manifold
open scoped ContDiff

namespace KTheory

namespace EquivariantVectorBundle

section tangent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I' : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H) (G X : Type*) [Group G]
  [TopologicalSpace G] [ChartedSpace H' G] [TopologicalSpace X] [ChartedSpace H X]
  [MulAction G X] [ContMDiffSMul I' I 1 G X]

variable {G X} in
include I' in
/-- The elements of the group act by differentiable maps. -/
theorem mdifferentiable_smul (g : G) : MDifferentiable I I fun x : X => g • x :=
  have h : ContMDiff I I 1 fun x : X => g • x :=
    ContMDiff.smul (I := I') (I' := I) contMDiff_const contMDiff_id
  h.mdifferentiable one_ne_zero

/-- The action on the tangent bundle by the derivatives. -/
abbrev tangentAction : MulAction G (TangentBundle I X) where
  smul g := tangentMap I I (g • ·)
  one_smul v := by
    change tangentMap I I (fun x : X => (1 : G) • x) v = v
    simp only [one_smul]
    exact congrFun tangentMap_id v
  mul_smul g h v := by
    change tangentMap I I (fun x : X => (g * h) • x) v = _
    simp only [mul_smul]
    exact tangentMap_comp_at v (mdifferentiable_smul I' I g (h • v.1))
      (mdifferentiable_smul I' I h v.1)

/-- It is continuous. -/
theorem continuousSMul_tangentAction [IsManifold I' 1 G] [IsManifold I 1 X] :
    let _ := tangentAction I' I G X
    ContinuousSMul G (TangentBundle I X) := by
  intro _
  have h1 : ContMDiff (I'.prod I) I 1 fun p : G × X => p.1 • p.2 := contMDiff_smul
  have h2 : Continuous fun p : G × TangentBundle I X =>
      (equivTangentBundleProd I' G I X).symm (zeroSection E' (TangentSpace I') p.1, p.2) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((Trivialization.continuous_zeroSection ℝ).comp continuous_fst).prodMk continuous_snd)
  refine ⟨((h1.continuous_tangentMap le_rfl).comp h2).congr fun p => ?_⟩
  obtain ⟨g, v⟩ := p
  have h3 : MDifferentiableAt I (I'.prod I) (fun y : X => (g, y)) v.1 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  refine Eq.trans ?_ (tangentMap_comp_at v (h1.mdifferentiable one_ne_zero (g, v.1)) h3).symm
  exact congrArg _ (tangentMap_prod_right (I := I') (I' := I) (p := v) (x₀ := g)).symm

/-- A tangent vector, as an element of the tangent bundle of the manifold. -/
private def tangentPair (v : TotalSpace ℝ fun x : X => TangentSpace I x) : TangentBundle I X :=
  ⟨v.1, v.2⟩

omit [TopologicalSpace G] in
/-- The group acts on the tangent vectors by linear maps. -/
private theorem exists_linearMap_tangent (g : G) (x : X) :
    ∃ L : TangentSpace I x →ₗ[ℝ] TangentSpace I (g • x),
      ∀ v, tangentPair I X ⟨g • x, L v⟩ = tangentMap I I (g • ·) (tangentPair I X ⟨x, v⟩) :=
  ⟨(mfderiv I I (g • ·) x).toLinearMap, fun _ => rfl⟩

variable [IsManifold I 1 X]

/-- The topology of the total space. -/
@[instance_reducible] private def tangentTopology :
    TopologicalSpace (TotalSpace ℝ fun x : X => TangentSpace I x) :=
  .induced (tangentPair I X) inferInstance

attribute [local instance] tangentTopology

/-- It is the topology of the tangent bundle. -/
private theorem isEmbedding_tangentPair : IsEmbedding (tangentPair I X) :=
  ⟨⟨rfl⟩, fun v w h => by cases v; cases w; cases h; rfl⟩

variable [FiniteDimensional ℝ E]

/-- The tangent bundle is locally trivial. -/
private theorem exists_trivialization_tangent (x : X) :
    ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ fun x : X => TangentSpace I x)),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : TangentSpace I y => (e ⟨y, v⟩).2 := by
  have hi := isEmbedding_tangentPair I X
  let e := trivializationAt E (TangentSpace I) x
  refine FibreCoordinates.exists_trivialization (F := E)
    { baseSet := e.baseSet
      isOpen_baseSet := e.open_baseSet
      coord := fun y => e.linearMapAt ℝ y
      vec := fun y => e.symmₗ ℝ y
      continuousOn_coord := ?_
      continuousOn_vec := ?_
      vec_coord := fun y hy v => e.symmₗ_linearMapAt hy v
      coord_vec := fun y hy w => e.linearMapAt_symmₗ hy w }
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp hi.continuous)
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  · refine ((continuous_snd.comp_continuousOn e.continuousOn_toFun).comp
      hi.continuous.continuousOn fun v hv => e.mem_source.2 hv).congr fun v hv => ?_
    exact congrFun (e.coe_linearMapAt_of_mem hv) v.2
  · refine hi.continuousOn_iff.2 ((e.continuousOn_invFun.mono
      (e.target_eq ▸ subset_rfl)).congr fun q hq => ?_)
    exact (congrArg (TotalSpace.mk q.1) (e.symmₗ_apply hq.1 q.2)).trans (e.mk_symm hq.1 q.2)

variable [IsTopologicalGroup G] [ContinuousSMul G X] [IsManifold I' 1 G]

/-- The **tangent bundle** of a manifold with a smooth action. -/
def tangent : EquivariantVectorBundle G X :=
  letI := tangentAction I' I G X
  haveI := continuousSMul_tangentAction I' I G X
  ofEmbedding (isEmbedding_tangentPair I X) (exists_trivialization_tangent I X)
    (exists_linearMap_tangent I G X)

variable {G X}

/-- A tangent vector, as an element of the tangent bundle of the manifold. -/
def toTangentBundle (v : (tangent I' I G X).Total) : TangentBundle I X :=
  ⟨v.1, v.2⟩

/-- The total space has the topology of the tangent bundle. -/
theorem isEmbedding_toTangentBundle :
    IsEmbedding (toTangentBundle I' I : (tangent I' I G X).Total → TangentBundle I X) :=
  isEmbedding_tangentPair I X

/-- The elements of the group act by their derivatives. -/
theorem smul_tangent (g : G) (v : (tangent I' I G X).Total) :
    g • v = ⟨g • v.1, mfderiv I I (g • ·) v.1 v.2⟩ :=
  let _ := tangentAction I' I G X
  have := continuousSMul_tangentAction I' I G X
  (isEmbedding_toTangentBundle I' I).injective (ofEmbedding_map_smul (isEmbedding_tangentPair I X)
    (exists_trivialization_tangent I X) (exists_linearMap_tangent I G X) g v)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MulAction G W] {j : X → W}

/-- **The derivative** of an equivariant map to a vector space with an isometric action. -/
def derivative (hj : ContMDiff I 𝓘(ℝ, W) 1 j) (hW : ∀ g : G, ∃ L : W →ₗᵢ[ℝ] W, ∀ w, L w = g • w)
    (hg : ∀ (g : G) (x), j (g • x) = g • j x) : EquivariantMap G (tangent I' I G X).Total W :=
  ⟨⟨fun v => mvfderiv I j v.1 v.2,
    (contMDiff_snd_tangentBundle_modelSpace W 𝓘(ℝ, W) (n := 0)).continuous.comp
      ((hj.continuous_tangentMap le_rfl).comp (isEmbedding_toTangentBundle I' I).continuous)⟩,
    fun g v => by
      obtain ⟨L, hL⟩ := hW g
      rw [smul_tangent]
      have hd := hj.mdifferentiable one_ne_zero
      have h1 := ((hd (g • v.1)).hasMFDerivAt.comp v.1
        (mdifferentiable_smul I' I g v.1).hasMFDerivAt).mfderiv
      have h2 := (L.toContinuousLinearMap.hasMFDerivAt.comp v.1 (hd v.1).hasMFDerivAt).mfderiv
      have h3 : j ∘ (g • ·) = L.toContinuousLinearMap ∘ j :=
        funext fun x => (hg g x).trans (hL _).symm
      rw [h3] at h1
      exact (DFunLike.congr_fun (h1.symm.trans h2) v.2).trans (hL _)⟩

end tangent

end EquivariantVectorBundle

end KTheory
