/-
Existence of functions with given polar parts at the marks of a stable curve.
-/
import Canon.Lemmas.GromovWitten.Functions.Basic
import Canon.Lemmas.GromovWitten.Functions.Pairing
import Canon.Lemmas.GromovWitten.Hodge.Dimension

/-!
# Existence of functions with given polar parts

Polar parts at the marks of a stable curve are those of a function on it exactly when their
pairing with every regular differential is zero.  The holomorphic differentials of the
normalisation give a function there; the differentials with residues at the nodes show that
constants on the components make it equal at the branches of each node.

## Main results

* `GromovWitten.exists_isPolarFunction_iff`.
* `GromovWitten.meromorphicAt_polarPart`: the polar parts that are used are meromorphic.
-/

open Set Filter Topology RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- A polynomial in the inverse of a meromorphic function is meromorphic. -/
theorem meromorphicAt_polarPart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (Q : Polynomial ℂ) (u : ℂ) {z : X → ℂ} {x : X}
    (hz : RiemannSurface.MeromorphicAt z x) :
    RiemannSurface.MeromorphicAt (polarPart Q u z) x := by
  have h : polarPart Q u z ∘ (chartAt ℂ x).symm =
      fun w => ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (u / (z ∘ (chartAt ℂ x).symm) w) ^ k := by
    funext w
    exact Polynomial.eval_eq_sum_range _
  rw [RiemannSurface.MeromorphicAt, h]
  exact MeromorphicAt.fun_sum fun k _ => (by fun_prop : _root_.MeromorphicAt _ _).mul
    ((((by fun_prop : _root_.MeromorphicAt (fun _ => u) _).div hz)).pow k)

variable {g n : ℕ} {C : StableNodalCurve g n} {R : Fin n → C.carrier → ℂ}

/-- Polar parts whose pairing with every regular differential is zero are those of a function on
the normalisation. -/
private theorem exists_function (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i))
    (h : ∀ θ ∈ regularOneForms C.node, polarPairing C R θ = 0) :
    ∃ f : C.carrier → ℂ, (∀ y, (∀ i, C.mark i ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - R i y) (C.mark i) := by
  have := C.compactSpace
  obtain ⟨f, -, hfd, hfp⟩ := (exists_principalParts_iff C.injective_mark
    (p := fun i w => R i ((chartAt ℂ (C.mark i)).symm w)) hR).2 fun θ hθ => by
      have hev : ∀ i, (fun w => R i ((chartAt ℂ (C.mark i)).symm w) *
          θ ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩ w)
          =ᶠ[𝓝[≠] (chartAt ℂ (C.mark i) (C.mark i))] fun w =>
          R i ((chartAt ℂ (C.mark i)).symm w) * (toRegularOneForms C.node ⟨θ, hθ⟩).1
            ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩ w := fun i => by
        filter_upwards [(tendsto_chartAt_symm_punctured (C.mark i)).eventually
          (eventually_ne_mark_and_ne_node C (C.mark i))] with w hw
        have hb : w ∈ (chartAt ℂ (C.mark i)).symm ⁻¹' (branches C.node)ᶜ := by
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          exacts [(hw.2 k).1 hk, (hw.2 k).2 hk]
        exact congrArg _ (indicator_of_mem hb _).symm
      have hm : ∀ i, _root_.MeromorphicAt (fun w => R i ((chartAt ℂ (C.mark i)).symm w) *
          θ ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩ w)
          (chartAt ℂ (C.mark i) (C.mark i)) := fun i => (hR i).mul
        (((hθ ⟨_, chart_mem_atlas ℂ (C.mark i)⟩ ⟨_, chart_mem_atlas ℂ (C.mark i)⟩).1.analyticAt
          ((chartAt ℂ (C.mark i)).open_target.mem_nhds (mem_chart_target ℂ _))).meromorphicAt)
      filter_upwards [eventually_all.2 fun i => hasCircleResidue_residue (hm i)] with r hr
      rw [Finset.sum_congr rfl fun i _ => (hr i).2, ← Finset.mul_sum,
        Finset.sum_congr rfl fun i _ => residue_congr (hev i)]
      exact mul_eq_zero_of_right _ (h _ (toRegularOneForms C.node ⟨θ, hθ⟩).2)
  choose p hpa hpe using hfp
  classical
  set F := Function.extend C.mark
    (fun i => R i (C.mark i) + p i (chartAt ℂ (C.mark i) (C.mark i))) f
  have hF : ∀ y ∉ range C.mark, F y = f y := fun y hy => Function.extend_apply' _ _ _ hy
  refine ⟨F, fun y hy => ?_, fun i => ?_⟩
  · have hy' : y ∉ range C.mark := fun ⟨i, hi⟩ => hy i hi
    refine (hfd y hy').congr_of_eventuallyEq ?_
    filter_upwards [(finite_range C.mark).isClosed.isOpen_compl.mem_nhds hy'] with z hz
    exact hF z hz
  · have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => p i (chartAt ℂ (C.mark i) y)) (C.mark i) :=
      (mdifferentiableAt_iff_differentiableAt.2 (hpa i).differentiableAt).comp (C.mark i)
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.mark i))
          (mem_chart_source ℂ _)).mdifferentiableAt (n := 1) (by simp))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((tendsto_chartAt_punctured (C.mark i)).eventually
      (hpe i)), (chartAt ℂ (C.mark i)).open_source.mem_nhds (mem_chart_source ℂ _),
      eventually_nhdsWithin_iff.1 (eventually_ne_mark_and_ne_node C (C.mark i))] with y hy hys hym
    by_cases hyi : y = C.mark i
    · rw [hyi, show F (C.mark i) = _ from C.injective_mark.extend_apply _ _ i, add_sub_cancel_left]
    · have := hy hyi
      rw [Function.comp_apply, (chartAt ℂ (C.mark i)).left_inv hys] at this
      rw [hF y fun ⟨j, hj⟩ => (hym hyi).1 j hj, this, add_sub_cancel_left]

/-- **Existence**: functions meromorphic at the marks are the polar parts of a function on a stable
curve exactly when their pairings with the regular differentials vanish. -/
theorem exists_isPolarFunction_iff (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i)) :
    (∃ f, IsPolarFunction C R f) ↔ ∀ θ ∈ regularOneForms C.node, polarPairing C R θ = 0 := by
  classical
  have := C.compactSpace
  refine ⟨fun ⟨f, hf⟩ θ hθ => ?_, fun h => ?_⟩
  · choose r hr using hθ.2
    have key := polarPairing_add_sum_node hf.mdifferentiableAt hf.sub hR hθ hr
    rwa [Finset.sum_eq_zero fun k _ => by rw [hf.node_eq, sub_self, mul_zero], add_zero] at key
  obtain ⟨f, hf, hs⟩ := exists_function hR h
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  -- the jumps at the nodes are those of a locally constant function
  have hT : (fun k => f (C.node k).1 - f (C.node k).2) ∈
      LinearMap.range (componentDifferences C.node) := by
    by_contra hT
    obtain ⟨φ, hφ, hφT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hT inferInstance
    have hφv : ∀ v, φ v = ∑ k, φ (Pi.single k 1) * v k := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hφ0 : ∀ c, φ (componentDifferences C.node c) = 0 := fun c => by
      have : φ (componentDifferences C.node c) ∈
          (LinearMap.range (componentDifferences C.node)).map φ :=
        Submodule.mem_map_of_mem ⟨c, rfl⟩
      rwa [hφT, Submodule.mem_bot] at this
    obtain ⟨θ, hθ⟩ := exists_regularOneForm_of_residue C.injective_branch
      (r := fun k => φ (Pi.single k 1)) fun K => by
        have h0 := hφ0 (Pi.single K 1)
        rw [hφv] at h0
        simp only [componentDifferences, LinearMap.pi_apply, LinearMap.sub_apply,
          LinearMap.proj_apply, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, ← Finset.sum_filter] at h0
        exact sub_eq_zero.1 h0
    have key := polarPairing_add_sum_node hf hs hR θ.2 (hasSimpleResidue_nodeResidues θ)
    rw [h θ θ.2, zero_add, hθ] at key
    exact hφ ((hφv _).trans key)
  obtain ⟨c, hc⟩ := hT
  have hcd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y : C.carrier => c (ConnectedComponents.mk y) :=
    fun y => (mdifferentiableAt_const (c := c (ConnectedComponents.mk y))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun z hz => congrArg c (ConnectedComponents.coe_eq_coe'.2 hz))
  refine ⟨fun y => f y - c (ConnectedComponents.mk y), fun y hy => (hf y hy).sub (hcd y),
    fun k => ?_, fun i => ((hs i).sub (hcd _)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)⟩
  have := congrFun hc k
  simp only [componentDifferences, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.proj_apply] at this
  linear_combination -this

end GromovWitten
