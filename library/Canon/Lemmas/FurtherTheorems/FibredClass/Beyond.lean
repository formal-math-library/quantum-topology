/-
The parts of a simply connected space beyond a connected open set.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Beyond a connected open set

In a simply connected space each component of the complement of a connected open set meets the
frontier of this set in one connected part, in the following sense: a locally constant function on
the frontier extends to the complement.

## Main results

* `FurtherTheorems.FibredClass.exists_isCompact_isPreconnected_superset`: compact connected sets.
* `FurtherTheorems.FibredClass.exists_locallyConstant_beyond`: the extension.
-/

open Filter Topology Set Real

namespace FurtherTheorems.FibredClass

variable {Y : Type*} [TopologicalSpace Y]

/-- In a connected and locally connected space each component of the complement of an open set
reaches the closure of this set. -/
theorem exists_mem_closure_connectedComponentIn [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) {y : Y} (hy : y ∉ U) :
    ∃ y' ∈ connectedComponentIn Uᶜ y, y' ∈ closure U := by
  by_contra! h
  set C := connectedComponentIn Uᶜ y
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have hCo : C = connectedComponentIn (closure U)ᶜ y :=
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyC h).antisymm
      (connectedComponentIn_mono _ (compl_subset_compl.2 subset_closure))
  have ho : IsOpen C := hCo ▸ isClosed_closure.isOpen_compl.connectedComponentIn
  have hc : IsClosed C := isClosed_of_closure_subset <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hyC)
      (closure_minimal (connectedComponentIn_subset _ _) hU.isClosed_compl)
  obtain ⟨u, hu⟩ := hne
  exact h u (IsClopen.eq_univ ⟨hc, ho⟩ ⟨y, hyC⟩ ▸ mem_univ u) (subset_closure hu)

/-- In a connected, locally connected and locally compact space a compact set lies in a compact and
connected one. -/
theorem exists_isCompact_isPreconnected_superset [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] {K : Set Y} (hK : IsCompact K) :
    ∃ K', IsCompact K' ∧ IsPreconnected K' ∧ K ⊆ K' := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact ⟨∅, hK, isPreconnected_empty, Subset.rfl⟩
  have hloc : ∀ y : Y, ∃ V ∈ 𝓝 y, IsCompact V ∧ IsPreconnected V := fun y => by
    obtain ⟨C, hC, hCy⟩ := exists_compact_mem_nhds y
    obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVC⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 hCy
    exact ⟨closure V, mem_of_superset (hVo.mem_nhds hyV) subset_closure,
      hC.of_isClosed_subset isClosed_closure (closure_minimal hVC hC.isClosed),
      hVc.isPreconnected.closure⟩
  have hjoin : ∀ y : Y, ∃ C, IsCompact C ∧ IsPreconnected C ∧ x₀ ∈ C ∧ y ∈ C := fun y => by
    refine PreconnectedSpace.induction₂' (fun x y : Y => ∃ C, IsCompact C ∧ IsPreconnected C ∧
      x ∈ C ∧ y ∈ C) (fun x => ?_) ⟨?_⟩ x₀ y
    · obtain ⟨V, hV, hVc, hVp⟩ := hloc x
      filter_upwards [hV] with y hy
      exact ⟨⟨V, hVc, hVp, mem_of_mem_nhds hV, hy⟩, V, hVc, hVp, hy, mem_of_mem_nhds hV⟩
    · rintro x y z ⟨C, hC, hCp, hx, hy⟩ ⟨C', hC', hCp', hy', hz⟩
      exact ⟨C ∪ C', hC.union hC', hCp.union y hy hy' hCp', .inl hx, .inr hz⟩
  obtain ⟨K', h1, h2, -, h3⟩ : ∃ K', IsCompact K' ∧ IsPreconnected K' ∧ x₀ ∈ K' ∧ K ⊆ K' := by
    refine hK.induction_on (p := fun S => ∃ K', IsCompact K' ∧ IsPreconnected K' ∧ x₀ ∈ K' ∧
      S ⊆ K') ⟨{x₀}, isCompact_singleton, isPreconnected_singleton, rfl, empty_subset _⟩
      (fun S S' hS ⟨K', h1, h2, h3, h4⟩ => ⟨K', h1, h2, h3, hS.trans h4⟩)
      (fun S S' ⟨K₁, h1, h2, h3, h4⟩ ⟨K₂, h1', h2', h3', h4'⟩ => ⟨K₁ ∪ K₂, h1.union h1',
        h2.union x₀ h3 h3' h2', .inl h3, union_subset_union h4 h4'⟩) fun y _ => ?_
    obtain ⟨V, hV, hVc, hVp⟩ := hloc y
    obtain ⟨C, hC, hCp, hx, hy⟩ := hjoin y
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, C ∪ V, hC.union hVc,
      hCp.union y hy (mem_of_mem_nhds hV) hVp, .inl hx, subset_union_right⟩
  exact ⟨K', h1, h2, h3⟩

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- A continuous function with integral values on the frontier of a connected set may be changed
outside this set so that all values there are integral. -/
theorem exists_continuous_eqOn_integral {U : Set Y} (hUc : IsConnected U) (φ : C(Y, ℝ))
    (hφ : ∀ y ∈ frontier U, ∃ n : ℤ, φ y = n) :
    ∃ F : C(Y, ℝ), EqOn F φ (closure U) ∧ ∀ y ∉ U, ∃ n : ℤ, F y = n := by
  classical
  let f : Y → Circle := fun y => if y ∈ U then Circle.exp (2 * π * φ y) else 1
  have hfU : EqOn f (fun y => Circle.exp (2 * π * φ y)) U := fun y hy => if_pos hy
  have hf : Continuous f := by
    refine Continuous.if (fun y hy => ?_) (by fun_prop) continuous_const
    obtain ⟨n, hn⟩ := hφ y hy
    rw [hn, Circle.exp_two_pi_mul_int]
  obtain ⟨u₀, hu₀⟩ := hUc.nonempty
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ u₀
    (2 * π * φ u₀) (hfU hu₀).symm
  have hF' : ∀ y, Circle.exp (F y) = f y := congrFun hF
  have hpi : 2 * π ≠ 0 := by positivity
  have hFU : EqOn F (fun y => 2 * π * φ y) U :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hUc.isPreconnected F.continuous.continuousOn
      (by fun_prop) (fun y hy => (hF' y).trans (hfU hy)) hu₀ hF₀
  refine ⟨⟨fun y => F y / (2 * π), by fun_prop⟩, ?_, fun y hy => ?_⟩
  · refine EqOn.closure (fun y hy => ?_) (by fun_prop) φ.continuous
    simp only [ContinuousMap.coe_mk]
    rw [hFU hy, mul_div_cancel_left₀ _ hpi]
  · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ((hF' y).trans (if_neg hy))
    exact ⟨n, by simp [hn]⟩

/-- **Beyond a connected open set.**  In a simply connected normal space a locally constant function
on the frontier of a connected open set extends to a locally constant function outside the set. -/
theorem exists_locallyConstant_beyond [NormalSpace Y] {U : Set Y} (hU : IsOpen U)
    (hUc : IsConnected U) {ι : Type*} {q : Y → ι}
    (hq : ∀ y ∈ frontier U, ∀ᶠ y' in 𝓝 y, y' ∈ frontier U → q y' = q y) :
    ∃ b : Y → ι, EqOn b q (frontier U) ∧ (∀ y ∉ U, ∃ y' ∈ frontier U, b y = q y') ∧
      ∀ y ∉ U, ∀ᶠ y' in 𝓝 y, y' ∉ U → b y' = b y := by
  classical
  have hclosed : ∀ A : Set ι, IsClosed (frontier U ∩ q ⁻¹' A) := fun A =>
    isClosed_of_closure_subset fun y hy => by
      have hyU := isClosed_frontier.closure_subset (closure_mono inter_subset_left hy)
      obtain ⟨y', h, hy', hA⟩ := mem_closure_iff_nhds.1 hy _ (hq y hyU)
      rw [mem_preimage, h hy'] at hA
      exact ⟨hyU, hA⟩
  have hφ : ∀ k, ∃ φ : C(Y, ℝ), ∀ y ∈ frontier U, φ y = if q y = k then 1 else 0 := fun k => by
    obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (hclosed {k}ᶜ) (hclosed {k})
      (disjoint_left.2 fun y h h' => h.2 h'.2)
    refine ⟨φ, fun y hy => ?_⟩
    split_ifs with h
    exacts [h1 ⟨hy, h⟩, h0 ⟨hy, h⟩]
  choose φ hφ using hφ
  choose F hFU hF using fun k => exists_continuous_eqOn_integral hUc (φ k) fun y hy =>
    ⟨if q y = k then 1 else 0, by rw [hφ k y hy]; split_ifs <;> simp⟩
  choose! r hr hrU using fun y (hy : y ∉ U) =>
    exists_mem_closure_connectedComponentIn hU hUc.nonempty hy
  have hfr : ∀ y ∉ U, r y ∈ frontier U := fun y hy =>
    hU.frontier_eq ▸ ⟨hrU y hy, connectedComponentIn_subset Uᶜ y (hr y hy)⟩
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    ⟨Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology⟩
  have hval : ∀ y ∉ U, ∀ k, F k y = if q (r y) = k then 1 else 0 := fun y hy k => by
    have hsub := connectedComponentIn_subset Uᶜ y
    rw [isPreconnected_connectedComponentIn.constant_of_mapsTo hdisc (F k).continuous.continuousOn
      (fun z hz => (hF k z (hsub hz)).imp fun n hn => hn.symm) (mem_connectedComponentIn hy)
      (hr y hy), hFU k (hrU y hy)]
    exact hφ k _ (hfr y hy)
  refine ⟨fun y => q (r y), fun y hy => ?_, fun y hy => ⟨r y, hfr y hy, rfl⟩, fun y hy => ?_⟩
  · have hyU := (hU.frontier_eq ▸ hy : y ∈ closure U \ U)
    have h := hval y hyU.2 (q y)
    rw [hFU _ hyU.1, hφ _ y hy, if_pos rfl] at h
    by_contra hne
    rw [if_neg hne] at h
    exact one_ne_zero h
  · have h := hval y hy (q (r y))
    rw [if_pos rfl] at h
    filter_upwards [(F (q (r y))).continuous.continuousAt.eventually_ne
      (h ▸ one_ne_zero : F (q (r y)) y ≠ 0)] with y' hy' hyU
    by_contra hne
    exact hy' ((hval y' hyU _).trans (if_neg hne))

end FurtherTheorems.FibredClass
