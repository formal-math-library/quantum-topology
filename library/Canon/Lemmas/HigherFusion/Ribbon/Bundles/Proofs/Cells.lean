import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionMaps
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.StandardCells
import Canon.Lemmas.HigherFusion.Ribbon.Regions.CellTotalSpace

/-!
# The stratified spaces of cells are manifolds with walls

The stratified space of a cell is a bounded part of a box between the first and the last wall, and
over the parameters it is a fibre bundle: a move of the coordinates carries the intervals and their
middles at one value of the parameter to those at another.

## Main results

* `HigherFusion.Cell.isBoundedManifold_region`: it is a fibre bundle of bounded manifolds with
  horizontal walls.
-/

open Set Filter Topology
open scoped ContDiff Matrix

open HigherBord TangleGeneral.Generation

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)

namespace Cell

variable (J : Cell)

/-- The middles of the slabs depend smoothly on the parameter. -/
theorem isSmooth_middle (j : Fin (J.len 2 + 1)) : ExtSimplex.IsSmooth (J.middle j) := by
  obtain ⟨A, hA, hA'⟩ := (J.I 2).smooth_a j
  obtain ⟨B, hB, hB'⟩ := (J.I 2).smooth_b j
  exact ⟨fun v => (A v + B v) / 2, (hA.add hB).div_const 2, fun s => by
    simp only [hA', hB', middle]⟩

/-- Near every point of its stratified space a cell has the heights and the walls of one of the
standard manifolds with a wall. -/
theorem exists_wallModel {w : SpacePoint J.dim} (hw : w ∈ J.region.space) :
    ∃ m ∈ wallModels, ∃ μ : ExtSimplex J.dim → ℝ, ExtSimplex.IsSmooth μ ∧
      (∀ᶠ z in 𝓝 w, z ∈ J.region.space ↔ z.1 2 - μ z.2 ∈ m.1) ∧
        ∀ᶠ z in 𝓝 w, z ∈ J.region.wall ↔ z.1 2 - μ z.2 ∈ m.2 := by
  have hc : ∀ j, Continuous fun z : SpacePoint J.dim => J.middle j z.2 := fun j =>
    (continuous_of_isSmooth (J.isSmooth_middle j)).comp' continuous_snd
  have h2 : Continuous fun z : SpacePoint J.dim => z.1 2 :=
    (continuous_apply 2).comp' continuous_fst
  have hT : ∀ᶠ z in 𝓝 w, z ∈ J.tubeSpace := J.isOpen_tubeSpace.mem_nhds hw.1
  have hm := J.strictMono_middle w.2
  by_cases h : ∃ j, w.1 2 = J.middle j w.2
  · obtain ⟨j, hj⟩ := h
    have hne : ∀ᶠ z in 𝓝 w, ∀ i, i ≠ j → z.1 2 ≠ J.middle i z.2 := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : i = j
      · exact .of_forall fun _ h => absurd hi h
      · have h : w.1 2 ≠ J.middle i w.2 := fun h => hi (hm.injective (h.symm.trans hj))
        exact Eventually.mono ((isOpen_ne_fun h2 (hc i)).mem_nhds h) fun z hz _ => hz
    have hwall : ∀ᶠ z in 𝓝 w, z ∈ J.region.wall ↔ z.1 2 - J.middle j z.2 ∈ ({0} : Set ℝ) := by
      filter_upwards [hne] with z hz
      refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨j, sub_eq_zero.1 h⟩⟩
      obtain rfl : i = j := by
        by_contra h
        exact hz i h hi
      exact sub_eq_zero.2 hi
    have h0 : j ≠ 0 → ∀ᶠ z in 𝓝 w, J.middle 0 z.2 < z.1 2 := fun h =>
      (isOpen_lt (hc 0) h2).mem_nhds ((hm (Fin.pos_iff_ne_zero.2 h)).trans_eq hj.symm)
    have hl : j ≠ Fin.last _ → ∀ᶠ z in 𝓝 w, z.1 2 < J.middle (Fin.last _) z.2 := fun h =>
      (isOpen_lt h2 (hc _)).mem_nhds (hj.trans_lt (hm (Fin.lt_last_iff_ne_last.2 h)))
    by_cases hj0 : j = 0 <;> by_cases hjl : j = Fin.last _
    · refine ⟨({0}, {0}), by simp [wallModels], J.middle j, J.isSmooth_middle j, ?_, hwall⟩
      filter_upwards [hT] with z hz
      refine ⟨fun h => ?_, fun h => ⟨hz, ?_⟩⟩
      · exact sub_eq_zero.2 (le_antisymm (hjl ▸ h.2.2) (hj0 ▸ h.2.1))
      · have h : z.1 2 = J.middle j z.2 := sub_eq_zero.1 h
        exact ⟨hj0 ▸ h.ge, hjl ▸ h.le⟩
    · refine ⟨(Ici 0, {0}), by simp [wallModels], J.middle j, J.isSmooth_middle j, ?_, hwall⟩
      filter_upwards [hT, hl hjl] with z hz hz'
      exact ⟨fun h => sub_nonneg.2 (hj0 ▸ h.2.1), fun h => ⟨hz, hj0 ▸ sub_nonneg.1 h, hz'.le⟩⟩
    · refine ⟨(Iic 0, {0}), by simp [wallModels], J.middle j, J.isSmooth_middle j, ?_, hwall⟩
      filter_upwards [hT, h0 hj0] with z hz hz'
      exact ⟨fun h => sub_nonpos.2 (hjl ▸ h.2.2), fun h => ⟨hz, hz'.le, hjl ▸ sub_nonpos.1 h⟩⟩
    · refine ⟨(univ, {0}), by simp [wallModels], J.middle j, J.isSmooth_middle j, ?_, hwall⟩
      filter_upwards [hT, h0 hj0, hl hjl] with z hz hz' hz''
      exact ⟨fun _ => mem_univ _, fun _ => ⟨hz, hz'.le, hz''.le⟩⟩
  · push Not at h
    refine ⟨(univ, ∅), by simp [wallModels], fun _ => 0, ExtSimplex.isSmooth_const 0, ?_, ?_⟩
    · have h0 : ∀ᶠ z in 𝓝 w, J.middle 0 z.2 < z.1 2 :=
        (isOpen_lt (hc 0) h2).mem_nhds (lt_of_le_of_ne hw.2.1 (h 0).symm)
      have hl : ∀ᶠ z in 𝓝 w, z.1 2 < J.middle (Fin.last _) z.2 :=
        (isOpen_lt h2 (hc _)).mem_nhds (lt_of_le_of_ne hw.2.2 (h _))
      filter_upwards [hT, h0, hl] with z hz hz' hz''
      exact ⟨fun _ => mem_univ _, fun _ => ⟨hz, hz'.le, hz''.le⟩⟩
    · have hne : ∀ᶠ z in 𝓝 w, ∀ i, z.1 2 ≠ J.middle i z.2 :=
        Filter.eventually_all.2 fun i => (isOpen_ne_fun h2 (hc i)).mem_nhds (h i)
      filter_upwards [hne] with z hz
      exact ⟨fun ⟨i, hi⟩ => hz i hi, fun h => h.elim⟩

/-- The stratified space of a cell is a family of manifolds with walls. -/
theorem isManifold_region : J.region.family.IsManifold univ where
  exists_isChartAt w hw := by
    obtain ⟨m, hm, μ, ⟨G, hG, hGμ⟩, hs, hwall⟩ := J.exists_wallModel hw
    let e : (Fin 3 → ℝ) × (simplex J.dim).Vec → Fin 3 → ℝ := fun v =>
      Pi.single 2 (G (retractToSimplex v.2))
    have he : ContDiff ℝ ∞ e := contDiff_pi.2 fun i => by
      by_cases hi : i = 2
      · subst hi
        simp only [e, Pi.single_eq_same]
        exact hG.comp ((contDiff_retractToSimplex _).comp contDiff_snd)
      · simpa only [e, Pi.single_eq_of_ne hi] using contDiff_const
    have hφ : ∀ z : SpacePoint J.dim, (z.1 - e (z.1, (simplex J.dim).vec z.2)) 2 =
        z.1 2 - μ z.2 := fun z => by
      simp only [e, Pi.sub_apply, Pi.single_eq_same, hGμ]
      exact congrArg (z.1 2 - μ ·) ((simplex J.dim).retract_vec z.2)
    refine ⟨m, fun v : (Fin 3 → ℝ) × _ => v.1 - e v, fun v : (Fin 3 → ℝ) × _ => v.1 + e v, hm,
      .of_forall fun _ => (contDiff_fst.sub he).contDiffAt,
      .of_forall fun _ => (contDiff_fst.add he).contDiffAt,
      .of_forall fun y => add_sub_cancel_right _ _, ?_, ?_⟩
    · filter_upwards [hs] with z hz
      exact hz.trans ⟨fun h => ⟨mem_univ _, (hφ z).symm ▸ h, sub_add_cancel _ _⟩,
        fun h => hφ z ▸ h.2.1⟩
    · filter_upwards [hwall] with z hz
      exact and_congr_right fun _ => hz.trans (iff_of_eq (congrArg (· ∈ m.2) (hφ z).symm))
  subset := inter_subset_left
  continuousOn := continuousOn_const.congr fun _ hx => indicator_of_mem hx _
  injOn w hw v _ v' _ e := by
    have h (v : Fin 3 → ℝ) : J.region.family.frame w *ᵥ v = v :=
      (congrArg (· *ᵥ v) (indicator_of_mem hw _)).trans (Matrix.one_mulVec v)
    exact (h v).symm.trans (e.trans (h v'))
  eq_zero w hw := indicator_of_notMem hw _

/-- The intervals of a cell at one value of the parameter. -/
def frozen (b : ExtSimplex J.dim) (i : Fin 3) : IntSimplex (J.len i) J.dim where
  a j _ := (J.I i).a j b
  b j _ := (J.I i).b j b
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := (J.I i).lt j b
  a_mono j j' h _ := (J.I i).a_mono j j' h b
  b_mono j j' h _ := (J.I i).b_mono j j' h b

/-- The stratified space of a cell is a fibre bundle over the parameters. -/
theorem isFibreBundle_region : J.region.family.IsFibreBundle univ := by
  intro b _
  have hI : ∀ i, IsSeparatedFamily (J.I i) := fun i _ _ h s => J.separated i h s
  have hK : ∀ i, IsSeparatedFamily (J.frozen b i) := fun i _ _ h _ => J.separated i h b
  have hsm : ∀ (φ : BoxMove 3 J.dim) (S : Set (SpacePoint J.dim)),
      (simplex J.dim).IsSmoothOn (N := 3) (fun w => (movedSpacePoint φ w).1) S := by
    intro φ S w _
    choose G hG hGφ using φ.smooth
    refine ⟨fun v i => G i (v.2, v.1 i), .of_forall fun _ => ContDiff.contDiffAt (contDiff_pi.2
      fun i => (hG i).comp (contDiff_snd.prodMk ((contDiff_apply ℝ ℝ i).comp contDiff_fst))),
      .of_forall fun y => funext fun i => (hGφ i y.2 (y.1 i)).symm⟩
  have hmem := (isMove_region hI hK).mem_space
  have hmem' := (isMove_region hK hI).mem_space
  refine ⟨univ, univ_mem, fun w => (movedSpacePoint (middleMove hI hK) w).1,
    fun w => (movedSpacePoint (middleMove hK hI) w).1, hsm _ _, hsm _ _, fun w hw _ => ⟨?_, ?_, ?_⟩,
    fun w hw _ => ⟨?_, ?_⟩⟩
  · exact (hmem w).2 hw
  · exact funext fun i => middleMove_middleMove hI hK i w.2 (w.1 i)
  · refine ⟨fun ⟨_, j, hj⟩ => ⟨hw, j, ((middleMove hI hK).strictMono 2 w.2).injective ?_⟩,
      fun h => ⟨(hmem w).2 hw, (isMove_region hI hK).wall w h.2⟩⟩
    exact Eq.trans hj (middleMove_divide hI hK 2 j w.2).2.1.symm
  · exact (hmem' w).2 hw
  · exact funext fun i => middleMove_middleMove hK hI i w.2 (w.1 i)

/-- The tangent planes of the walls of a cell are horizontal. -/
theorem wallPlane_region {x : SpacePoint J.dim} (hx : x ∈ J.region.space)
    (hx' : x ∈ J.region.wall) : J.region.family.wallPlane x = {v | v 2 = 0} := by
  have h1 : ∀ v : Fin 3 → ℝ, J.region.family.frame x *ᵥ v = v := fun v =>
    (congrArg (· *ᵥ v) (indicator_of_mem hx _)).trans (Matrix.one_mulVec v)
  obtain ⟨m, hm, μ, -, hs, hw⟩ := J.exists_wallModel hx
  have h0 : x.1 2 - μ x.2 ∈ m.2 := hw.self_of_nhds.1 hx'
  have hm' : m.2 = {0} ∧ 0 ∈ m.1 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    exacts [h0.elim, ⟨rfl, mem_univ _⟩, ⟨rfl, self_mem_Ici⟩, ⟨rfl, self_mem_Iic⟩, ⟨rfl, rfl⟩]
  have hμ : μ x.2 = x.1 2 := (sub_eq_zero.1 (hm'.1.le h0)).symm
  have hc : Tendsto (fun y : Fin 3 → ℝ => (y, x.2)) (𝓝 x.1) (𝓝 x) :=
    (Continuous.prodMk_left x.2).tendsto' _ _ rfl
  have hset : {y : Fin 3 → ℝ | (y, x.2) ∈ J.region.space ∩ J.region.wall} =ᶠ[𝓝 x.1]
      {y | y 2 = x.1 2} := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [hc.eventually hs, hc.eventually hw] with y hs hw
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (sub_eq_zero.1 (hm'.1.le (hw.1 h.2))).trans hμ
    · have h : y 2 - μ x.2 = 0 := sub_eq_zero.2 (Eq.trans h hμ.symm)
      exact ⟨hs.2 (h.symm ▸ hm'.2), hw.2 (hm'.1.ge h)⟩
  have ht : tangentConeAt ℝ {y : Fin 3 → ℝ | (y, x.2) ∈ J.region.space ∩ J.region.wall} x.1 =
      {v | v 2 = 0} := by
    rw [tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hset)]
    refine Set.ext fun v => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨α, l, hl, c, d, -, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt h
      refine tendsto_nhds_unique ((continuous_apply 2).tendsto' _ _ rfl |>.comp hcd)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hd] with n hn
      have hn : d n 2 = 0 := add_eq_left.1 hn
      simp [hn]
    · have h : v 2 = 0 := h
      exact mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : ℝ)) tendsto_id
        (.of_forall fun t => by simp [h])
  refine (congrArg (_ '' ·) ht).trans (Set.ext fun v => ⟨?_, fun hv => ⟨v, hv, h1 v⟩⟩)
  rintro ⟨u, hu, rfl⟩
  exact (congrArg (fun v : Fin 3 → ℝ => v ∈ {v | v 2 = 0}) (h1 u)).mpr hu

/-- **The stratified space of a cell is a bundle of bounded manifolds with horizontal walls.** -/
theorem isBoundedManifold_region : J.region.IsBoundedManifold where
  isManifold := J.isManifold_region
  isFibreBundle := J.isFibreBundle_region
  wallPlane_eq _ := J.wallPlane_region
  box_eq := rfl
  bounded K hK := by
    choose N hN L hL h using J.exists_isCompact_region
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover N fun s _ => hN s
    refine ⟨⋃ s ∈ t, L s, t.isCompact_biUnion fun s _ => hL s, fun x hx hxK => ?_⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (ht hxK)
    exact mem_iUnion₂.2 ⟨s, hs, h s x hx hxs⟩

end Cell

end HigherFusion

end
