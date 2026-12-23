/-
Paths in the strata of a bifold.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.AxesNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Paths in the strata of a bifold

The singular set of a bifold of dimension four sees the strata: along a path of points near which it
looks the same, the local group does not change.

## Main results

* `InstantonWeb.BifoldAtlas.mem_iff_of_path`
* `InstantonWeb.BifoldAtlas.mem_iff_of_chart`: lines in a product lie in strata.
* `InstantonWeb.BifoldAtlas.not_isClopenOnStrata_singleton`: strata which are no points.
* `InstantonWeb.BifoldAtlas.isClopenOnStrata_singleton`: strata which are points.
-/

open scoped Manifold Topology
open Set Filter FoamBifolds FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace InstantonWeb.BifoldAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas 4 I M S}

/-- Moves which keep a point keep the points near by at which as many axes vanish. -/
private theorem eventually_move_eq {y : Over A} {m : Move 𝓘(ℝ, Coord 4) (Bifold A)}
    (hm : y ∈ (move m).source) (hmy : move m y = y) :
    ∀ᶠ u : Over A in 𝓝 y, (A.chart y.index y.coord ∈ S → {k ∈ A.axes y.index | y.coord k = 0}.card =
      {k ∈ A.axes u.index | u.coord k = 0}.card) → move m u = u := by
  have h1 : Tendsto (move m) (𝓝 y) (𝓝 y) := by
    have h := (move m).continuousAt hm
    rwa [ContinuousAt, hmy] at h
  have h2 : Tendsto (Over.coord (A := A)) (𝓝 y) (𝓝 y.coord) :=
    Over.contMDiff_coord.continuous.continuousAt
  have h3 := (h2.prodMk_nhds (h2.comp h1)).eventually (eventually_signAct_eq y.coord)
  have h4 := (Over.isOpen_index_eq y.index).mem_nhds rfl
  filter_upwards [(move m).open_source.mem_nhds hm, h3, h4, h1 h4,
    h2.eventually (eventually_eq_zero y.coord)] with u hu h3 (hui : u.index = y.index)
      (hmi : Over.index (move m u) = y.index) h5 h6
  have h7 : A.chart u.index u.coord = A.chart (Over.index (move m u)) (Over.coord (move m u)) :=
    (proj_move m hu).symm
  rw [hmi, hui] at h7
  obtain ⟨r, hr, h8⟩ := (A.chart_eq_iff _ _ (hui ▸ u.coord_mem) _
    (hmi ▸ Over.coord_mem (move m u))).1 h7
  have h9 := h3 r h8.symm
  have h10 : signAct r u.coord = u.coord := by
    by_cases hS : A.chart y.index y.coord ∈ S
    · ext k
      obtain h11 | h11 := Int.units_eq_one_or (r k)
      · simp [signAct, h11]
      · have hk : k ∈ A.axes y.index := by_contra fun h => by simp [hr.1 k h] at h11
        have hyk : y.coord k = 0 := by
          have h12 := congrArg (fun v : Coord 4 => v k) h9
          simp only [signAct, h11] at h12
          norm_num at h12
          linarith
        have h12 := Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ fun k _ => h5 k)
          ((h6 hS).trans (by rw [hui])).le
        have h13 : u.coord k = 0 := by simpa [hk, hyk] using Finset.ext_iff.1 h12 k
        simp [signAct, h13]
    · have h11 := not_not.1 (mt (A.chart_mem_iff _ _ y.coord_mem).2 hS) r hr h9
      ext k
      simp [signAct, h11]
  rw [← Over.mk_coord (move m u), h8, h10, hmi, ← hui, Over.mk_coord]

/-- **Paths of points with the same singularity** lie in strata. -/
theorem mem_iff_of_path {V : Set (Bifold A)} (hV : IsClopenOnStrata 𝓘(ℝ, Coord 4) V) {T : Set ℝ}
    (hT : IsPreconnected T) {γ : ℝ → M} (hγ : ContinuousOn γ T)
    (h : ∀ s ∈ T, ∀ t ∈ T, ∃ e : OpenPartialHomeomorph M M, γ s ∈ e.source ∧ e (γ s) = γ t ∧
      ∀ q ∈ e.source, q ∈ S ↔ e q ∈ S) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    γ s ∈ (V : Set M) ↔ γ t ∈ (V : Set M) := by
  have : PreconnectedSpace T := Subtype.preconnectedSpace hT
  have h1 (t : T) : ∀ᶠ t' : T in 𝓝 t, (γ t' ∈ (V : Set M)) = (γ t ∈ (V : Set M)) := by
    obtain ⟨W, s, h1, h2, h3, h4⟩ := hV (γ t : Bifold A)
    set y : Over A := lift (γ t : Bifold A)
    have hy : A.chart y.index y.coord = γ t :=
      proj_lift (I := 𝓘(ℝ, Coord 4)) (X := Bifold A) (γ t)
    have h5 := isOpenMap_proj.image_mem_nhds ((h2.isOpen.eventually_mem h1).and
      ((Filter.eventually_all_finset s).2 fun m hm =>
        eventually_move_eq (h2.subset_source hm h1) (h3 m hm)))
    rw [show (proj y : Bifold A) = γ t from hy] at h5
    have h6 : ContinuousAt (fun t' : T => γ t') t := hγ.domRestrict.continuousAt
    filter_upwards [h6.preimage_mem_nhds h5] with t' ⟨u, ⟨huW, hu⟩, hut⟩
    refine propext ((iff_of_eq (congrArg (· ∈ V) hut.symm)).trans (h4 u huW fun m hm =>
      hu m hm fun hyS => ?_))
    obtain ⟨e, he, het, heS⟩ := h t t.2 t' t'.2
    exact card_eq_card heS y.coord_mem (hy ▸ he) hyS (Over.coord_mem u)
      (hut.trans (het.symm.trans (congrArg e hy.symm)))
  have h2 : IsLocallyConstant fun t : T => γ t ∈ (V : Set M) :=
    (IsLocallyConstant.iff_eventually_eq _).2 h1
  exact (h2.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩).to_iff

/-- **Lines in a product** lie in strata. -/
theorem mem_iff_of_chart {V : Set (Bifold A)} (hV : IsClopenOnStrata 𝓘(ℝ, Coord 4) V)
    {N : Type*} [TopologicalSpace N] (φ : OpenPartialHomeomorph (ℝ × N) M) {B : Set N}
    (hφ : ∀ q ∈ φ.source, φ q ∈ S ↔ q.2 ∈ B) {T : Set ℝ} (hT : IsPreconnected T) {z : N}
    (hz : ∀ s ∈ T, (s, z) ∈ φ.source) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    φ (s, z) ∈ (V : Set M) ↔ φ (t, z) ∈ (V : Set M) := by
  refine mem_iff_of_path hV hT (γ := fun s => φ (s, z)) (φ.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hz) (fun s hs t ht => ?_) hs ht
  let τ : ℝ × N ≃ₜ ℝ × N := (Homeomorph.addRight (t - s)).prodCongr (.refl N)
  have hτ : τ (s, z) = (t, z) := Prod.ext (add_sub_cancel s t) rfl
  have h1 := φ.left_inv (hz s hs)
  refine ⟨(φ.symm.trans τ.toOpenPartialHomeomorph).trans φ, ?_, ?_, fun q hq => ?_⟩
  · simp [φ.map_source (hz s hs), h1, hτ, hz t ht]
  · simp [h1, hτ]
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage] at hq
    have h2 := hφ _ (φ.map_target hq.1.1)
    rw [φ.right_inv hq.1.1] at h2
    exact h2.trans (hφ _ hq.2).symm

/-- **No stratum is a point** unless all axes vanish there. -/
theorem not_isClopenOnStrata_singleton {x : Bifold A}
    (hx : ∀ y : Over A, proj y = x → {k ∈ A.axes y.index | y.coord k = 0}.card ≠ 4) :
    ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x} := by
  intro h
  obtain ⟨W, s, h1, h2, h3, h4⟩ := h x
  set y : Over A := lift x
  have hy : (proj y : Bifold A) = x := proj_lift x
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({k ∈ A.axes y.index | y.coord k = 0} : Finset (Fin 4)) := by
    by_contra! h
    exact hx y hy (congrArg Finset.card (Finset.eq_univ_iff_forall.2 h))
  -- the point moves along an axis
  let c (t : ℝ) : Coord 4 := y.coord + t • EuclideanSpace.single k 1
  have hc0 : Tendsto c (𝓝 0) (𝓝 y.coord) := by
    have h : Continuous c := by fun_prop
    simpa [c] using h.tendsto 0
  have hc : Tendsto (fun t => (Over.mk y.index (c t) : Over A)) (𝓝 0) (𝓝 y) := by
    rw [y.nhds_eq]
    exact tendsto_map.comp hc0
  have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
    filter_upwards [hc0 ((A.isOpen_domain _).mem_nhds y.coord_mem), hc (h2.isOpen.mem_nhds h1),
      hc ((eventually_all_finset s).2 fun m hm =>
        eventually_move_eq (h2.subset_source hm h1) (h3 m hm)), hc0 (eventually_eq_zero y.coord),
      (tendsto_const_nhds.prodMk_nhds hc0) (eventually_signAct_eq y.coord)] with t h5 h6 h7 h8 h9
    have h10 : {j ∈ A.axes y.index | y.coord j = 0} = {j ∈ A.axes y.index | c t j = 0} := by
      refine Finset.filter_congr fun j hj => ⟨fun h => ?_, h8 j⟩
      have hjk : j ≠ k := fun e => hk (e ▸ Finset.mem_filter.2 ⟨hj, h⟩)
      simp [c, h, hjk]
    have h11 := (h4 _ h6 fun m hm => h7 m hm fun _ => by
      rw [Over.index_mk, Over.coord_mk h5, h10]).2 rfl
    obtain ⟨r, hr, h12⟩ := (A.chart_eq_iff _ _ y.coord_mem _ h5).1 
      (hy.trans (h11.symm.trans (proj_mk h5)))
    have h13 := congrArg (fun v : Coord 4 => v k) (h12.trans (h9 r h12.symm))
    simpa [c] using h13
  obtain ⟨t, h6, h7⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t = 0 ∧ t ≠ 0).exists
  exact h7 h6

/-- **Points at which all axes vanish** are strata. -/
theorem isClopenOnStrata_singleton {x : Bifold A}
    (hx : A.axes (Over.index (lift x : Over A)) = Finset.univ)
    (hx0 : Over.coord (lift x : Over A) = 0) : IsClopenOnStrata 𝓘(ℝ, Coord 4) {x} := by
  intro x'
  have : T2Space (Bifold A) := ‹T2Space M›
  obtain hne | rfl := ne_or_eq x' x
  · exact isClopenOnStratumAt (mem_of_superset (isOpen_ne.mem_nhds hne)
      fun z hz => iff_of_false hz hne)
  set y : Over A := lift x'
  obtain ⟨W, s, h1, -, h2, h3⟩ := exists_isUniformized_centred (univ_mem : univ ∈ 𝓝 y)
  -- all sign changes keep the points near `y` in `W`
  have h4 : ∀ᶠ z : Over A in 𝓝 y, z.index = y.index ∧
      ∀ r : Fin 4 → ℤˣ, signAct r z.coord ∈ A.domain y.index ∧
        (Over.mk y.index (signAct r z.coord) : Over A) ∈ W := by
    refine ((Over.isOpen_index_eq _).eventually_mem rfl).and (eventually_all.2 fun r => ?_)
    have h5 : Tendsto (fun z : Over A => signAct r z.coord) (𝓝 y) (𝓝 y.coord) := by
      have h5 := ((GaugeAnalysis.continuous_signAct r).comp
        (Over.contMDiff_coord (A := A)).continuous).tendsto y
      rwa [Function.comp_apply, hx0, show signAct r (0 : Coord 4) = 0 from PiLp.ext fun k =>
        mul_zero _, ← hx0] at h5
    have h6 : Tendsto (Over.mk (A := A) y.index) (𝓝 y.coord) (𝓝 y) := y.nhds_eq.ge
    exact (h5.eventually ((A.isOpen_domain _).eventually_mem y.coord_mem)).and
      ((h6.comp h5).eventually (h2.isOpen.eventually_mem h1))
  obtain ⟨Q, hQ, hQo, hyQ⟩ := eventually_nhds_iff.1 h4
  refine ⟨W ∩ proj ⁻¹' (proj '' Q), s, ⟨h1, y, hyQ, rfl⟩,
    h2.inter_preimage (isOpenMap_proj Q hQo), h3, ?_⟩
  rintro u ⟨hu, (z : Over A), hz, hzu⟩ hs
  obtain ⟨hzi, hzW⟩ := hQ z hz
  have hzA : z.coord ∈ A.domain y.index := hzi ▸ z.coord_mem
  have h5 {r} (hr : r ∈ signGroup (Finset.univ : Finset (Fin 4))) :
      (Over.mk y.index (signAct r z.coord) : Over A) = u := by
    have h6 : (proj (Over.mk y.index (signAct r z.coord)) : Bifold A) = proj u := by
      rw [← hzu, proj_mk (hzW r).1, ← chart_coord, hzi]
      exact ((A.chart_eq_iff _ _ hzA _ (hzW r).1).2 ⟨r, hx.symm ▸ hr, rfl⟩).symm
    obtain ⟨m, hm, h7⟩ := h2.surjOn hu ⟨(hzW r).2, h6⟩
    exact h7.symm.trans (hs m hm)
  have h6 : z.coord = 0 := PiLp.ext fun k => by
    have h7 : ∀ k : Fin 4, ∃ r : Fin 4 → ℤˣ, r k = -1 ∧ ∏ j, r j = 1 := by decide
    obtain ⟨r, hrk, hr⟩ := h7 k
    have h8 := congrArg Over.coord ((h5 ⟨by simp, hr⟩).trans (h5 (r := 1) ⟨by simp, by simp⟩).symm)
    rw [Over.coord_mk (hzW _).1, Over.coord_mk (hzW _).1] at h8
    have h9 := congrArg (fun v : Coord 4 => v k) h8
    simp only [signAct, hrk, Pi.one_apply] at h9
    norm_num at h9
    exact self_eq_neg.1 h9.symm
  have h7 : z = y := by rw [← z.mk_coord, ← y.mk_coord, hzi, h6, hx0]
  exact iff_of_true (hzu.symm.trans (h7 ▸ proj_lift x')) rfl

end InstantonWeb.BifoldAtlas
