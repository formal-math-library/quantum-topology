import Canon.Lemmas.FurtherTheory.StolzTeichner.FunctionsTopology
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.ContinuousMap.LocallyConvex

/-!
# The topological algebra of functions

The functions on an open subset of a supermanifold with complex functions are a complete Hausdorff
locally convex topological algebra, whose topology is induced by the restrictions to the members of
any open cover.

## Main results

* `FurtherTheory.CSManifold.completeSpace_functions`: completeness.
* `FurtherTheory.CSManifold.isInducing_restrict_functions`: the topology is local.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage chartPreimage_mono)

instance isUniformAddGroup_continuousMap {α : Type*} [TopologicalSpace α] :
    IsUniformAddGroup C(α, ℂ) where
  uniformContinuous_sub :=
    have h := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := α) (β := ℂ)
    h.isUniformInducing.uniformContinuous_iff.2 (uniformContinuous_sub.comp
      (h.uniformContinuous.prodMap h.uniformContinuous))

namespace CSManifold

variable {S : CSManifold.{u}} {U : Opens S.space}

theorem isTopologicalAddGroup_functions (U : Opens S.space) :
    @IsTopologicalAddGroup (S.functions U) (S.functionsTopology U) _ := by
  rw [functionsTopology_eq]
  exact topologicalAddGroup_iInf fun i => topologicalAddGroup_induced (jet U i)

theorem locallyConvexSpace_functions (U : Opens S.space) :
    @LocallyConvexSpace ℝ (S.functions U) _ _ _ _ (S.functionsTopology U) := by
  rw [functionsTopology_eq]
  exact LocallyConvexSpace.iInf fun i => LocallyConvexSpace.induced ((jet U i).restrictScalars ℝ)

theorem continuous_jet (i) : @Continuous _ _ (S.functionsTopology U) _ (jet U i) := by
  rw [functionsTopology_eq]
  exact continuous_iInf_dom continuous_induced_dom

theorem t2Space_functions (U : Opens S.space) :
    @T2Space (S.functions U) (S.functionsTopology U) := by
  let _ := S.functionsTopology U
  refine T2Space.of_injective_continuous (f := fun a i => jet U i a) (fun a b h => S.ext_eval
    fun t x hx hxU => (grassmannBasis _).repr.injective (Finsupp.ext fun s => ?_))
    (continuous_pi continuous_jet)
  exact congrArg (fun f : C(t.coords U, ℂ) => f (t.point hx hxU)) (congrFun h (t, s, []))

theorem continuous_mul_functions (U : Opens S.space) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (S.functionsTopology U) (S.functionsTopology U))
      (S.functionsTopology U) fun p : S.functions U × S.functions U => p.1 * p.2 := by
  let _ := S.functionsTopology U
  refine continuous_iff_continuousAt.2 fun p => tendsto_functions_iff.2 fun t => ?_
  simp only [map_mul]
  exact (tendsto_functions_iff.1 continuousAt_fst t).mul
    (tendsto_functions_iff.1 continuousAt_snd t)

/-- The topology of the functions on a union is induced by the restrictions to the members. -/
theorem isInducing_restrict_functions {ι : Type*} (U : ι → Opens S.space) :
    @Topology.IsInducing _ (∀ i, S.functions (U i)) (S.functionsTopology (iSup U))
      (@Pi.topologicalSpace _ _ fun i => S.functionsTopology (U i))
      fun a i => S.restrict (le_iSup U i) a := by
  let _ := fun V => S.functionsTopology V
  refine Topology.isInducing_iff_nhds.2 fun a => le_antisymm (Tendsto.le_comap
    (tendsto_pi_nhds.2 fun i => tendsto_restrict tendsto_id _)) ?_
  refine tendsto_id'.1 (tendsto_functions_of_local fun x hx => ?_)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨U i, le_iSup U i, hi, tendsto_pi_nhds.1 (tendsto_comap
    (f := fun (a : S.functions (iSup U)) i => S.restrict (le_iSup U i) a)) i⟩

/-- A family of functions of which all derivatives of all coefficients converge has a limit. -/
theorem exists_tendsto_functions {l : Filter (S.functions U)} [l.NeBot]
    (h : ∀ i, ∃ c, Tendsto (jet U i) l (𝓝 c)) : ∃ a, l ≤ @nhds _ (S.functionsTopology U) a := by
  let _ := fun V => S.functionsTopology V
  have := fun V => t2Space_functions (S := S) V
  choose c hc using h
  choose t ht using S.locallyTrivial
  let W : S.space → Opens S.space := fun x => chartPreimage (t x).chart ((t x).coords U)
  have hWU : ∀ x, W x ≤ U := fun x => (t x).preimage_coords_le U
  have key : ∀ x, ∃ b : S.functions (W x), Tendsto (S.restrict (hWU x)) l (𝓝 b) := fun x => by
    choose g hg using fun s => exists_tendstoSmooth (F := (t x).coeff U s) fun w => hc (t x, s, w)
    let G : grassmannFunctions S.evenDim S.oddDim ((t x).coords U) :=
      ∑ s, ofSmooth _ (g s) * ofGrassmann _ (grassmannBasis _ s)
    have hG : ∀ s, coeffFunction s G = g s := fun s => Subtype.ext (funext fun y => by
      have : G.1 y = ∑ s, (g s).1 y • grassmannBasis _ s := by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ => (Algebra.smul_def ((g s).1 y) _).symm
      change (grassmannBasis _).repr (G.1 y) s = _
      rw [this, Module.Basis.repr_sum_self])
    let b : S.functions (W x) := ((t x).triv _ ((t x).coords_le U)).symm G
    have hb : ∀ s, coeffFunction s ((t x).onCoords (W x) b) =
        restrictSmooth ((t x).coords_mono (hWU x)) (g s) := fun s => Subtype.ext (funext fun y => by
      change (grassmannBasis _).repr (((t x).triv _ _ (S.restrict _ b)).1 y) s = _
      rw [(t x).triv_restrict _ _ ((t x).coords_mono (hWU x)) ((t x).coords_le U),
        AlgEquiv.apply_symm_apply, ← hG]
      rfl)
    refine ⟨b, tendsto_pullback_of_le (.id S) (t x) ?_ fun s => ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      exact y.2
    · have h : TendstoSmooth ((t x).coeff U s) l (g s) := fun w => by
        rw [hg s w]
        exact hc (t x, s, w)
      change TendstoSmooth
        (fun a => coeffFunction s ((t x).onCoords (W x) (S.restrict (hWU x) a))) l
          (coeffFunction s ((t x).onCoords (W x) b))
      rw [hb, funext fun a => coeffFunction_onCoords_restrict (t x) (hWU x) a s]
      exact h.comp _ _
  choose b hb using key
  obtain ⟨a, ha, -⟩ := S.glue W b fun x y => tendsto_nhds_unique
    (by simpa only [S.restrict_restrict] using tendsto_restrict (hb x) inf_le_left)
    (by simpa only [S.restrict_restrict] using tendsto_restrict (hb y) inf_le_right)
  have hU : U ≤ iSup W := fun x hx => Opens.mem_iSup.2 ⟨x, (t x).mem_preimage_coords (ht x) hx⟩
  refine ⟨S.restrict hU a, tendsto_id'.1 (tendsto_functions_of_local fun x hx =>
    ⟨W x, hWU x, (t x).mem_preimage_coords (ht x) hx, ?_⟩)⟩
  rw [S.restrict_restrict, ha]
  exact hb x

theorem completeSpace_functions (U : Opens S.space) :
    letI := S.functionsTopology U
    letI := isTopologicalAddGroup_functions U
    @CompleteSpace (S.functions U) (IsTopologicalAddGroup.rightUniformSpace (S.functions U)) := by
  let _ := S.functionsTopology U
  have := isTopologicalAddGroup_functions U
  let _ := IsTopologicalAddGroup.rightUniformSpace (S.functions U)
  have := isUniformAddGroup_of_addCommGroup (G := S.functions U)
  refine ⟨fun {l} hl => ?_⟩
  have := hl.1
  refine exists_tendsto_functions fun i => ?_
  exact cauchy_iff_exists_le_nhds.1 (hl.map (uniformContinuous_addMonoidHom_of_continuous
    (f := (jet U i).toAddMonoidHom) (continuous_jet i)))

end CSManifold

end FurtherTheory

end
