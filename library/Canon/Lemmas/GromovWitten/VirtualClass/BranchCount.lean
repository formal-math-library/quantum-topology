/-
How often a point is a branch point of a map to the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPoints
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.RiemannSurface.InjectiveMaps

/-!
# How often a point is a branch point

## Main results

* `GromovWitten.finite_mapRamification`: a map has finitely many critical points.
* `GromovWitten.FixedMaps.count_branchPoints`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section Surface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f : X → Y} {x : X}

/-- A map that is injective near a point is not ramified there. -/
theorem mapRamification_eq_zero_of_injOn (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (h : ∃ U ∈ 𝓝 x, InjOn f U) : mapRamification f x = 0 := by
  obtain ⟨U, hU, hUf⟩ := h
  have h1 := isLocalDiffeomorphAt_of_injOn isOpen_interior hf.mdifferentiableOn
    (hUf.mono interior_subset) (mem_interior_iff_mem_nhds.2 hU)
  have h2 := order_sub_eq_one_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ)) (f x)) (mem_chart_source ℂ (f x)))
  rw [mapRamification, ramification]
  have h3 := order_comp_isLocalDiffeomorphAt h1 fun w => chartAt ℂ (f x) w - chartAt ℂ (f x) (f x)
  rw [show (fun y => chartAt ℂ (f x) (f y) - chartAt ℂ (f x) (f x)) =
    (fun w => chartAt ℂ (f x) w - chartAt ℂ (f x) (f x)) ∘ f from rfl, h3, h2]
  rfl

omit [RiemannSurface Y] in
/-- A map that is constant near a point is not ramified there. -/
theorem mapRamification_eq_zero_of_eventually (h : ∀ᶠ y in 𝓝 x, f y = f x) :
    mapRamification f x = 0 := by
  have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
  have h1 : RiemannSurface.order
      (fun y => chartAt ℂ (f x) (f y) - chartAt ℂ (f x) (f x)) x = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ?_)
    filter_upwards [hc h] with w hw
    rw [comp_apply, hw, sub_self]
  rw [mapRamification, ramification, h1]
  rfl

/-- A map of a compact surface has finitely many critical points. -/
theorem finite_mapRamification [CompactSpace X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    {x | mapRamification f x ≠ 0}.Finite := by
  have hloc : ∀ x : X, ∃ U ∈ 𝓝 x, U ∩ {x | mapRamification f x ≠ 0} ⊆ {x} := fun x => by
    rcases RiemannSurfaceFibre.eventually_eq_or_simple hf x with h | h
    · refine ⟨_, eventually_eventually_nhds.2 h, fun y hy => absurd ?_ hy.2⟩
      exact mapRamification_eq_zero_of_eventually ((show ∀ᶠ z in 𝓝 y, f z = f x from hy.1).mono
        fun z hz => hz.trans (show ∀ᶠ z in 𝓝 y, f z = f x from hy.1).self_of_nhds.symm)
    · refine ⟨_, mem_nhdsWithin_iff_eventually.1 h, fun y hy => by_contra fun hyx => hy.2 ?_⟩
      exact mapRamification_eq_zero_of_injOn hf (hy.1 hyx)
  choose U hU hsub using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht.symm.subset (mem_univ y))
  rwa [mem_singleton_iff.1 (hsub x ⟨hyx, hy⟩)]

end Surface

namespace FixedMaps

variable {n : ℕ} {C : NodalCurve n} {f : C.carrier → OnePoint ℂ}

open scoped Classical in
/-- **How often a point is a branch point**: the components on which the map has this value, and the
other points over it. -/
theorem count_branchPoints (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (q : OnePoint ℂ) :
    (branchPoints C f).count q =
      (∑ᶠ K ∈ connectedComponent '' {x | ∀ y ∈ connectedComponent x, f y = q},
        (2 * Surface.genus K + (C.branchSet ∩ K).ncard - 2)) +
      ∑ᶠ x ∈ {x | f x = q ∧ ¬ ∀ y ∈ connectedComponent x, f y = f x},
        (mapRamification f x + if x ∈ C.branchSet then 1 else 0) := by
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  set w : C.carrier → ℕ := fun x => mapRamification f x + if x ∈ C.branchSet then 1 else 0 with hw
  have hfin : {x | w x ≠ 0}.Finite := by
    refine ((finite_mapRamification hf).union (finite_range C.branch)).subset fun x hx => ?_
    by_contra h
    simp only [mem_union, mem_ofPred, not_or, not_not] at h
    refine hx ?_
    simp only [hw]
    rw [h.1, if_neg (show x ∉ C.branchSet from h.2)]
  set B : Set C.carrier := {x | f x = q ∧ ¬ ∀ y ∈ connectedComponent x, f y = f x} with hB
  set m : Set C.carrier → ℕ := fun K => 2 * Surface.genus K + (C.branchSet ∩ K).ncard - 2 with hm
  -- the part of one component
  have hK : ∀ x, (componentBranchPoints C f x).count q =
      (if ∀ y ∈ connectedComponent x, f y = q then m (connectedComponent x) else 0) +
        ∑ᶠ y ∈ connectedComponent x ∩ B ∩ support w, w y := fun x => by
    rw [finsum_mem_inter_support]
    by_cases h : ∀ y ∈ connectedComponent x, f y = f x
    · have h1 : connectedComponent x ∩ B = ∅ := eq_empty_of_forall_notMem fun y hy =>
        hy.2.2 fun z hz => by
          rw [← connectedComponent_eq hy.1] at hz
          rw [h z hz, h y hy.1]
      rw [componentBranchPoints, if_pos h, Multiset.count_replicate, h1, finsum_mem_empty, add_zero]
      refine if_congr ⟨fun hx y hy => (h y hy).trans hx, fun hx => hx x mem_connectedComponent⟩
        rfl rfl
    · rw [if_neg fun h' => h fun y hy => (h' y hy).trans (h' x mem_connectedComponent).symm,
        zero_add, componentBranchPoints, if_neg h, ← Multiset.coe_countAddMonoidHom,
        (Multiset.countAddMonoidHom q).map_finsum_mem' (hfin.subset fun y hy hy0 => hy.2 (by
          show Multiset.replicate (w y) (f y) = 0
          rw [hy0, Multiset.replicate_zero]))]
      have h1 : ∀ y ∈ connectedComponent x, ¬ ∀ z ∈ connectedComponent y, f z = f y :=
        fun y hy h' => h fun z hz => by
          rw [← connectedComponent_eq hy] at h'
          rw [h' z hz, h' x mem_connectedComponent]
      simp only [Multiset.coe_countAddMonoidHom, Multiset.count_replicate]
      rw [finsum_mem_congr (s := connectedComponent x ∩ B) rfl fun y hy => (if_pos hy.2.1).symm]
      refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun y => ?_)
      refine and_congr_left fun hy => ⟨fun hyx => ⟨hyx, ?_, h1 y hyx⟩, fun hyx => hyx.1⟩
      exact by_contra fun hne => hy (if_neg hne)
  -- the sum over the components
  have hmk : ∀ (K : ConnectedComponents C.carrier) (x : C.carrier),
      x ∈ connectedComponent (componentPoint K) ↔ ConnectedComponents.mk x = K := fun K x => by
    rw [← ConnectedComponents.coe_eq_coe', componentPoint,
      surjInv_eq ConnectedComponents.surjective_coe]
  rw [branchPoints, finsum_eq_sum_of_fintype, ← Multiset.coe_countAddMonoidHom, map_sum]
  simp only [Multiset.coe_countAddMonoidHom, hK, Finset.sum_add_distrib]
  congr 1
  · have himg : connectedComponent '' {x | ∀ y ∈ connectedComponent x, f y = q} =
        (fun K => connectedComponent (componentPoint K)) ''
          {K : ConnectedComponents C.carrier |
            ∀ y ∈ connectedComponent (componentPoint K), f y = q} := by
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 := connectedComponent_eq ((hmk (ConnectedComponents.mk x) x).2 rfl)
        exact ⟨ConnectedComponents.mk x, by simpa only [mem_ofPred, h1] using hx, h1⟩
      · rintro ⟨K, hK, rfl⟩
        exact ⟨_, hK, rfl⟩
    rw [himg, finsum_mem_image, ← finsum_eq_sum_of_fintype, finsum_mem_def]
    · refine finsum_congr fun K => ?_
      rw [indicator_apply]
      rfl
    · intro K _ L _ h
      have h1 : componentPoint K ∈ connectedComponent (componentPoint L) :=
        (h : connectedComponent (componentPoint K) = _).subset mem_connectedComponent
      exact ((hmk K _).1 mem_connectedComponent).symm.trans ((hmk L _).1 h1)
  · rw [← finsum_eq_sum_of_fintype, ← finsum_mem_iUnion, ← finsum_mem_inter_support w B]
    · refine finsum_mem_congr (Set.ext fun x => ?_) fun _ _ => rfl
      rw [mem_iUnion]
      exact ⟨fun ⟨K, hx⟩ => ⟨hx.1.2, hx.2⟩, fun hx => ⟨_, ⟨(hmk _ x).2 rfl, hx.1⟩, hx.2⟩⟩
    · refine fun K L hKL => disjoint_left.2 fun x hx hx' => hKL ?_
      exact ((hmk K x).1 hx.1.1).symm.trans ((hmk L x).1 hx'.1.1)
    · exact fun K => hfin.subset fun x hx => hx.2

end FixedMaps

end GromovWitten

end
