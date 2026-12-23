/-
The components of the strata of a punctured four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FreeTime
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# The strata of punctured four-orbifolds

If all components of the strata of a four-orbifold have ends, then this stays true without some of
its points: a stratum which ends at such a point has a new end there.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_lt_of_mfderiv_ne_zero`: functions without critical
  points grow in the strata.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.exists_time_pos_outer`: the components have ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace Metric

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- **Functions grow in the strata** near the points where their derivative does not vanish. -/
theorem MetricFrame.exists_lt_of_mfderiv_ne_zero [I.Boundaryless] {n : ℕ} (T : MetricFrame I M n)
    {U : Set M} {x : M} (hU : IsClopenOnStratumAt I U x) (hx : x ∈ U) {f : M → ℝ}
    (hf : IsSmoothFunction I f) (h : mfderiv I 𝓘(ℝ) (f ∘ proj : Cover I M → ℝ) (lift x) ≠ 0) :
    ∃ y ∈ U, f x < f y := by
  obtain ⟨W, S, hxW, hW, hS, hWU⟩ := hU
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, hpW⟩ :=
    T.exists_isLinearChart hk (hW.isOpen.mem_nhds hxW) one_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self hp.pos
  let g (z : EuclideanSpace ℝ (Fin n)) : ℝ := f (proj (p z : Cover I M))
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ g 0 :=
      ContMDiffAt.comp (g := f ∘ proj) (f := fun z => (p z : Cover I M)) 0 (hf (p 0))
        (hp.contMDiffAt_val h0)
    exact (h1.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the function in the chart
  have hg0 : fderiv ℝ g 0 ≠ 0 := by
    intro e
    have h1 : p '' ball 0 R ∈ 𝓝 (p 0) := hp.isOpen_image.mem_nhds (mem_image_of_mem p h0)
    have h2 : (f ∘ proj) ∘ (Subtype.val : T.cover.piece k → Cover I M) =ᶠ[𝓝 (p 0)] g ∘ r := by
      filter_upwards [h1]
      rintro _ ⟨z, hz, rfl⟩
      show f (proj (p z : Cover I M)) = f (proj (p (r (p z)) : Cover I M))
      rw [hp.left_inv z hz]
    have hr0 : r (p 0) = 0 := hp.left_inv 0 h0
    have h3 : HasMFDerivAt I 𝓘(ℝ) (g ∘ r) (p 0) _ := HasMFDerivAt.comp (p 0)
      (hasMFDerivAt_iff_hasFDerivAt.2 (hr0.symm ▸ hg))
      ((hp.contMDiffOn_inv.contMDiffAt h1).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : MDifferentiableAt I 𝓘(ℝ) (f ∘ proj : Cover I M → ℝ) (p 0) :=
      (hf _).mdifferentiableAt (by simp)
    have h5 := mfderiv_comp (I' := I) (p 0) h4
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val, h2.mfderiv_eq, h3.mfderiv] at h5
    have h6 : fderiv ℝ g (r (p 0)) = 0 := by rw [hr0, e]
    rw [← hp0] at h
    exact h (ContinuousLinearMap.ext fun v =>
      (DFunLike.congr_fun h5 v).symm.trans (DFunLike.congr_fun h6 _))
  -- its gradient is kept by all moves
  obtain ⟨a, ha⟩ := (InnerProductSpace.toDual ℝ _).surjective (fderiv ℝ g 0)
  have haL (m) (hm : m ∈ s) : L m a = a := by
    have h1 : g ∘ L m =ᶠ[𝓝 0] g := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      show f (proj (p (L m z) : Cover I M)) = f (proj (p z : Cover I M))
      rw [hp.apply_isometry hm hz, proj_move m (hp.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]
    have h2 : HasFDerivAt (g ∘ L m) ((fderiv ℝ g 0).comp
        (L m).toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      HasFDerivAt.comp 0 (by rwa [map_zero]) (L m).toContinuousLinearEquiv.hasFDerivAt
    have h3 := h2.unique (hg.congr_of_eventuallyEq h1)
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨w, rfl⟩ := (L m).surjective v
    rw [(L m).inner_map_map, ← InnerProductSpace.toDual_apply_apply,
      ← InnerProductSpace.toDual_apply_apply, ha]
    exact (DFunLike.congr_fun h3 w).symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hg0 (ha.symm.trans (map_zero _))
  -- the function grows along the gradient
  have h1 : HasDerivAt (fun t : ℝ => g (t • a)) (‖a‖ ^ 2) 0 := by
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => t • a) (by rwa [zero_smul])
      ((hasDerivAt_id (0 : ℝ)).smul_const a)
    rw [← ha, one_smul, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at h2
    exact h2
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, f x < g (t • a) := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).eventually_const_lt
      (pow_pos (norm_pos_iff.2 ha0) 2)
    filter_upwards [h3.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
      self_mem_nhdsWithin] with t h4 (ht : 0 < t)
    rw [slope_def_field, sub_zero, zero_smul] at h4
    have h5 : g 0 = f x := by
      show f (proj (p 0 : Cover I M)) = f x
      rw [hp0, proj_lift]
    exact h5 ▸ sub_pos.1 ((div_pos_iff_of_pos_right ht).1 h4)
  have h3 : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
    have h4 : Continuous fun t : ℝ => t • a := by fun_prop
    simpa using h4.tendsto 0
  have h4 : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ m ∈ S,
      move m (p z) ∈ (fun z => (p z : Cover I M)) '' ball 0 R := by
    refine (eventually_all_finset S).2 fun m hm => ?_
    have h5 := ((move m).continuousAt (hW.subset_source hm hxW)).tendsto
    rw [hS m hm] at h5
    have h6 := (hp.contMDiffAt_val h0).continuousAt.tendsto
    rw [hp0] at h6
    exact (h5.comp h6) (hp.isUniformized.isOpen.mem_nhds ⟨0, h0, hp0⟩)
  obtain ⟨t, ht, h5, h6⟩ := (h2.and (((h3.eventually h4).and
    (h3 (ball_mem_nhds 0 hp.pos))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, (hWU (p (t • a)) (hpW ⟨_, h6, rfl⟩) fun m hm => ?_).2 hx, ht⟩
  obtain ⟨m', hm', h7⟩ := hp.isUniformized.surjOn ⟨_, h6, rfl⟩
    ⟨h5 m hm, proj_move m (hW.subset_source hm (hpW ⟨_, h6, rfl⟩))⟩
  rw [← h7]
  show move m' (p (t • a)) = p (t • a)
  rw [← hp.apply_isometry hm' h6, map_smul, haL m' hm']

namespace ModTwoSlice

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ ι : Type} {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {j : OpenPartialHomeomorph O M} {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}

/-- The points of the old ends are points of the orbifold without the points. -/
private theorem exists_map_eq (p : Puncture W' W j q K) (hj : ∀ y, j y = y) {y : O}
    (hy : 0 < W.time y) : ∃ (k : κ) (x : ℝ × (N k).datum.Slice),
      0 < ε k * x.1 ∧ (W'.endAt (.inl k)).map x = y := by
  obtain ⟨k, x, hx, h1⟩ := W.isEndSystem.exists_map_eq hy
  have hx' : 0 < ε k * x.1 := ((W.endAt k).mem_source_map x).1 hx
  exact ⟨k, x, hx', Subtype.ext (((hj _).symm.trans (p.apply_inl k x hx')).trans h1)⟩

/-- Sets which are open and closed without the points. -/
private theorem IsConical.isClopen_closure [T2Space M] [Finite ι]
    (h : IsConical F W G N₀ q c r O C ν) {U : Set O} (hU : IsClopen U) :
    IsClopen (closure (Subtype.val '' U)) := by
  have hUo : IsOpen (Subtype.val '' U : Set M) := O.2.isOpenMap_subtype_val U hU.isOpen
  have hUc : IsOpen (Subtype.val '' Uᶜ : Set M) := O.2.isOpenMap_subtype_val _ hU.compl.isOpen
  refine ⟨isClosed_closure, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  by_cases hxO : x ∈ O
  · have h1 : ⟨x, hxO⟩ ∈ closure U := closure_subtype.2 hx
    rw [hU.isClosed.closure_eq] at h1
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨_, h1, rfl⟩) subset_closure
  obtain ⟨i, rfl⟩ : ∃ i, x = q i := by simpa [h.mem_iff] using hxO
  have hq := h.isConeAt i
  -- near the point there is a connected set without other points
  have h1 : ∀ᶠ y in 𝓝 (q i), ∀ i', i' ≠ i → y ≠ q i' := eventually_all.2 fun i' => by
    by_cases e : i' = i
    · exact .of_forall fun _ h2 => absurd e h2
    · exact (isOpen_ne.eventually_mem fun h2 => e (h.injective h2.symm)).mono fun _ h2 _ => h2
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 (hq.tendsto.eventually h1))
  set S := c i '' {p | max R 0 < p.1}
  have hS : IsPreconnected S := by
    have h2 : {p : ℝ × N₀.datum.Slice | max R 0 < p.1} = Ioi (max R 0) ×ˢ univ := by
      ext
      simp
    refine (h2 ▸ isPreconnected_Ioi.prod isPreconnected_univ).image _ ((c i).continuousOn.mono ?_)
    exact fun p hp => hq.source_eq.ge (show 0 < p.1 from (le_max_right R 0).trans_lt hp)
  have hSO : S ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    refine (h.mem_iff _).2 fun i' e => ?_
    by_cases hi : i' = i
    · rw [hi] at e
      exact hq.notMem (e ▸ (c i).map_source
        (hq.source_eq.ge (show 0 < p.1 from (le_max_right R 0).trans_lt hp)))
    · exact hR p.1 ((le_max_left R 0).trans hp.le) p rfl i' hi e
  have hSU : S ⊆ Subtype.val '' U := by
    refine hS.subset_left_of_subset_union hUo hUc ?_ (fun y hy => ?_) ?_
    · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
    · exact (em (⟨y, hSO hy⟩ ∈ U)).imp (fun h2 => ⟨_, h2, rfl⟩) fun h2 => ⟨_, h2, rfl⟩
    · obtain ⟨_, h2 | h2, y, hy, rfl⟩ := mem_closure_iff_nhds.1 hx _ (hq.mem_nhds (max R 0))
      · exact absurd (h2 ▸ y.2) hxO
      · exact ⟨_, h2, y, hy, rfl⟩
  exact Filter.mem_of_superset (hq.mem_nhds (max R 0))
    (insert_subset hx (hSU.trans subset_closure))

/-- Sets which are open and closed in the strata without the points. -/
private theorem IsConical.isClopenOnStrata_image (h : IsConical F W G N₀ q c r O C ν)
    (p : Puncture W' W j q K) {U : Set O} (hU : IsClopenOnStrata I U) :
    IsClopenOnStrata I (j '' U) := by
  intro x
  by_cases hx : x ∈ j.target
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ j.source, j y = x := ⟨_, j.map_target hx, j.right_inv hx⟩
    obtain ⟨e, he, -⟩ := p.isPositive y hy
    have h1 : IsClopenOnStratumAt I U (j.symm (j y)) := hU _
    refine (h1.preimage he.symm).congr ((j.open_target.eventually_mem hx).mono fun z hz => ?_)
    exact ⟨fun h2 => ⟨_, h2, j.right_inv hz⟩, fun ⟨w, hw, hwz⟩ => by
      rwa [← hwz, mem_preimage, j.left_inv (p.source_eq ▸ mem_univ w)]⟩
  · obtain ⟨i, rfl⟩ : x ∈ range q := by rwa [p.target_eq, notMem_compl_iff] at hx
    obtain ⟨V, s, h1, h2, h3, h4⟩ := h.isClopenOnStrata i (q i)
    exact ⟨V, s, h1, h2, h3, fun u hu hm => by rw [mem_singleton_iff.1 ((h4 u hu hm).2 rfl)]⟩

/-- **The components without the points have ends.** -/
theorem IsConical.exists_time_pos_outer [I.Boundaryless] [T2Space M] [Finite ι]
    (h : IsConical F W G N₀ q c r O C ν) (p : Puncture W' W j q K) (hj : ∀ y, j y = y) :
    (∀ U : Set O, IsClopen U → U.Nonempty → ∃ (k : κ) (x : ℝ × (N k).datum.Slice),
      0 < ε k * x.1 ∧ (W'.endAt (.inl k)).map x ∈ U) ∧
      ∀ U : Set O, IsClopenOnStrata I U → (U ∩ p.outer C).Nonempty → ∃ y ∈ U, 0 < W'.time y := by
  constructor
  · rintro U hU ⟨x, hx⟩
    obtain ⟨y, hyU, hy⟩ := h.exists_time_pos _ (h.isClopen_closure hU)
      ⟨x, subset_closure (mem_image_of_mem _ hx)⟩
    have hyO : y ∈ O := (h.mem_iff y).2 fun i e => h.notMem i (e ▸ h.mem y hy)
    obtain ⟨k, z, hz, h1⟩ := exists_map_eq p hj (y := ⟨y, hyO⟩) hy
    exact ⟨k, z, hz, h1 ▸ hU.isClosed.closure_eq.le (closure_subtype.2 hyU)⟩
  · rintro U hU ⟨x, hx, hxC | hxC⟩
    · obtain ⟨_, ⟨y, hyU, rfl⟩, hy⟩ := h.exists_time_pos_strata _ (h.isClopenOnStrata_image p hU)
        ⟨j x, mem_image_of_mem j hx, hxC⟩
      rw [hj] at hy
      obtain ⟨k, z, hz, rfl⟩ := exists_map_eq p hj hy
      exact ⟨_, hyU, hz.trans_eq (W'.isEndSystem.apply_map (.inl k) z
        (((W'.endAt (.inl k)).mem_source_map z).2 hz)).symm⟩
    · -- from the boundary of a new end the time grows
      rw [closure_iUnion_of_finite] at hxC
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxC
      have h1 : 0 ≤ W'.time x := closure_minimal (fun y hy => (W'.isEndSystem.iUnion_target.le
        (mem_iUnion.2 ⟨.inr i, hy⟩) : 0 < W'.time y).le)
          (isClosed_le continuous_const W'.isEndSystem.contMDiff.continuous) hi
      obtain ⟨y, hyU, hy⟩ := T'.exists_lt_of_mfderiv_ne_zero (hU x) hx W'.isEndSystem.contMDiff
        (W'.isEndSystem.mfderiv_ne_zero (k := .inr i) hi)
      exact ⟨y, hyU, h1.trans_lt hy⟩

end ModTwoSlice

end FurtherProofs.Orbifold
