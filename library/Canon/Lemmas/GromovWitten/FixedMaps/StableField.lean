/-
Stable curves have no infinitesimal automorphisms.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FieldValue
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Vector fields on stable curves

A holomorphic vector field on a compact Riemann surface of genus `g` has `2 - 2 g` zeros, if it is
not zero.  So the only one that vanishes at the nodes and marked points of a stable curve is zero.

## Main result

* `RiemannSurface.apply_eq_zero_of_mem_connectedComponent`.
-/

open Filter Module Set StableMappingClass.Moduli
open scoped Manifold Topology

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {S : Set X} {v : atlas ℂ X → ℂ → ℂ}

/-- A vector field with more than `2 - 2 g` zeros on a compact connected surface of genus `g` is
zero. -/
theorem eq_zero_of_mem_vectorFieldsVanishing [ConnectedSpace X] (hS : S.Finite)
    (hv : v ∈ vectorFieldsVanishing S)
    (h : 2 < 2 * finrank ℂ (holomorphicOneForms X) + S.ncard) : v = 0 := by
  classical
  -- the inverse is a differential, which has `2 g - 2` zeros less poles
  have ha (x : X) : AnalyticAt ℂ (v (chartMem x)) (chartAt ℂ x x) :=
    (hv.1 _ (chartMem x)).1.analyticAt ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  have hθ : IsMeromorphicFamily fun e z => (v e z)⁻¹ :=
    ⟨fun x => (ha x).meromorphicAt.inv, fun e e' z hz => by
      rw [(hv.1 e e').2.2 z hz, mul_inv,
        inv_mul_cancel_right₀ (deriv_transition_ne_zero e e' hz)]⟩
  have hord (x : X) : formOrder (fun e z => (v e z)⁻¹) x =
      -((analyticOrderAt (v (chartMem x)) (chartAt ℂ x x)).map (↑)) := by
    rw [← (ha x).meromorphicOrderAt_eq]
    exact meromorphicOrderAt_inv
  by_contra h0
  obtain ⟨e, he⟩ := Function.ne_iff.1 h0
  obtain ⟨z, hz⟩ := Function.ne_iff.1 he
  have hzt : z ∈ e.1.target := by_contra fun h => hz ((hv.1 e e).2.1 h)
  have hne := hθ.formOrder_ne_top (x₀ := e.1.symm z) <| by
    have h1 : v (chartMem (e.1.symm z)) (chartAt ℂ (e.1.symm z) (e.1.symm z)) ≠ 0 :=
      fun h => hz <| by
      have h2 := isTensorAt_of_mem_vectorFields hv.1 (e.1.symm z) (chartMem (e.1.symm z)) e
        (mem_chart_source ℂ _) (e.1.map_target hzt)
      rwa [e.1.right_inv hzt, show (chartMem (e.1.symm z)).1 (e.1.symm z) = _ from rfl, h,
        zero_mul] at h2
    rw [hord, (ha _).analyticOrderAt_eq_zero.2 h1]
    simp
  have hle (x : X) : (formOrder (fun e z => (v e z)⁻¹) x).untop₀ ≤ if x ∈ S then -1 else 0 := by
    have h1 := hne x
    have h2 : x ∈ S → analyticOrderAt (v (chartMem x)) (chartAt ℂ x x) ≠ 0 :=
      fun h => (ha x).analyticOrderAt_ne_zero.2 (hv.2 x h)
    rw [hord] at h1 ⊢
    generalize analyticOrderAt (v (chartMem x)) (chartAt ℂ x x) = k at h1 h2
    cases k with
    | top => simp at h1
    | coe k =>
      split_ifs with h3
      · have := h2 h3
        simp at this ⊢
        omega
      · simp
  have hF := (hθ.finite_formOrder_ne_zero hne).union hS
  have h1 := Finset.sum_le_sum fun y (_ : y ∈ hF.toFinset) => hle y
  have h2 : (hF.toFinset.filter (· ∈ S)).card = S.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp +contextual
  rw [← finsum_eq_sum_of_support_subset _ fun y hy =>
      hF.mem_toFinset.2 (.inl fun h => hy (by simp [h])), finsum_formOrder_eq_finrank hθ hne,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, h2, smul_neg, nsmul_one] at h1
  omega

/-- **A stable curve has no infinitesimal automorphisms**: a vector field with more than `2 - 2 g`
zeros on a component of genus `g` is zero there. -/
theorem apply_eq_zero_of_mem_connectedComponent (hS : S.Finite) (hv : v ∈ vectorFieldsVanishing S)
    {x : X} (h : 2 < 2 * Surface.genus (connectedComponent x) + (S ∩ connectedComponent x).ncard)
    (e : atlas ℂ X) {z : ℂ} (hz : e.1.symm z ∈ connectedComponent x) : v e z = 0 := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let U : TopologicalSpace.Opens X := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have ho : Topology.IsOpenEmbedding (Subtype.val : U → X) := U.2.isOpenEmbedding_subtypeVal
  have hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) :=
    contMDiff_subtype_val.mdifferentiable (n := 1) one_ne_zero
  set E := ho.toOpenPartialHomeomorph Subtype.val
  have h1 : tensorMap (-1) E.symm v ∈ vectorFieldsVanishing (Subtype.val ⁻¹' S : Set U) := by
    refine ⟨tensorMap_mem_vectorFields (hj.mdifferentiableOn (s := univ)) (by simp [E])
      (fun _ _ _ => differentiableAt_of_mem_vectorFields hv.1)
      fun y _ => isTensorAt_of_mem_vectorFields hv.1 y, fun y hy => ?_⟩
    have hm : chartAt ℂ y y ∈ (chartMem y).1.target ∩ (chartMem y).1.symm ⁻¹' E.symm.target :=
      ⟨mem_chart_target ℂ y, by simp [E]⟩
    refine (indicator_of_mem hm _).trans (mul_eq_zero_of_left (hv.2 _ ?_) _)
    change ((chartAt ℂ y).symm (chartAt ℂ y y) : U).1 ∈ S
    rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have h2 : tensorMap (-1) E.symm v = 0 := by
    refine eq_zero_of_mem_vectorFieldsVanishing (hS.preimage Subtype.val_injective.injOn) h1 ?_
    rwa [finrank_holomorphicOneForms, ← ncard_image_of_injective _ Subtype.val_injective,
      show Subtype.val '' (Subtype.val ⁻¹' S : Set U) = connectedComponent x ∩ S from
        Subtype.image_preimage_coe _ _, inter_comm]
  by_cases hze : z ∈ e.1.target
  · rw [← tensorMap_symm_tensorMap (E := E.symm) (k := -1)
      (mdifferentiableOn_symm_of_holomorphic (hj.mdifferentiableOn (s := univ)))
      (hj.mdifferentiableOn (s := univ)) hze (by simp [E]; exact hz)
      (isTensorAt_of_mem_vectorFields hv.1 _), h2]
    exact indicator_apply_eq_zero.2 fun _ => zero_mul _
  · exact (hv.1 e e).2.1 hze

end RiemannSurface
