/-
Every interval bundle of the proofs is the inner part of an official bundle of closed intervals.
-/
import Canon.Lemmas.Links2.Proofs.IntervalBundle.OpenFibres
import Canon.Lemmas.Links2.Proofs.IntervalBundle.Straighten
import Canon.Lemmas.Manifold.MobiusBand

/-!
# Closing the fibres of an interval bundle

The fibres of the interval bundles of the proofs (`Canon.IsIntervalBundleWithZeroSection`) are open
intervals, those of the official ones (`Manifold.IsIBundleWithZeroSection`) closed intervals.  Here
the open fibres are closed by their two end points.

## Main results

* `Published2.Links.IntervalBundle.isIntervalBundleWithZeroSection_iff`: the interval bundles of the
  proofs are exactly the inner parts of the official ones.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IntervalBundle

open Canon (FibreChart)

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M}

/-- Half the distance of a level in `[0, 1]` from the middle is a height. -/
theorem half_sub_mem (t : unitInterval) : ((t : ℝ) - 1 / 2) / 2 ∈ heights :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The change of levels in `[0, 1]` between two trivialisations. -/
def levelChange (B : F → FibreChart I J p s) (i j y : F) (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (1 / 2 + 2 * (B i).transition (B j) y ((t - 1 / 2) / 2))

namespace IsStraight

variable {B : F → FibreChart I J p s} (hB : IsStraight B)
include hB

/-- The changes of heights are linear. -/
theorem exists_transition_eq {i j y : F} (hi : y ∈ (B i).dom) (hj : y ∈ (B j).dom) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ a ∈ heights, (B i).transition (B j) y a = σ * a := by
  obtain ⟨σ, hσ, h⟩ := hB.exists_sign i j y hi hj
  refine ⟨σ, hσ, fun a ha => ?_⟩
  rw [FibreChart.transition, h _ ((B i).proj_point y hi a ha), (B i).height_point y hi a ha]

/-- The changes of levels are linear. -/
theorem level_mem {i j y : F} (hi : y ∈ (B i).dom) (hj : y ∈ (B j).dom) (t : unitInterval) :
    1 / 2 + 2 * (B i).transition (B j) y ((t - 1 / 2) / 2) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, h⟩ := hB.exists_transition_eq hi hj
  rw [h _ (half_sub_mem t)]
  obtain ⟨h0, h1⟩ := t.2
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- The change of levels, written out. -/
theorem coe_levelChange {i j y : F} (hi : y ∈ (B i).dom) (hj : y ∈ (B j).dom) (t : unitInterval) :
    (levelChange B i j y t : ℝ) = 1 / 2 + 2 * (B i).transition (B j) y ((t - 1 / 2) / 2) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (hB.level_mem hi hj t))

/-- The changes of levels are smooth. -/
theorem contMDiffOn_levelChange (i j : F) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞
      (fun q : F × unitInterval => (q.1, levelChange B i j q.1 q.2))
      (((B i).dom ∩ (B j).dom : Set F) ×ˢ univ) := by
  refine contMDiffOn_fst.prodMk (contMDiffOn_projIcc.comp (t := Icc (0 : ℝ) 1)
    (f := fun q : F × unitInterval =>
      1 / 2 + 2 * (B i).transition (B j) q.1 ((q.2 - 1 / 2) / 2)) ?_
    fun q hq => hB.level_mem hq.1.1 hq.1.2 q.2)
  rintro q ⟨⟨hi, hj⟩, -⟩
  have ha := half_sub_mem q.2
  have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : F × unitInterval => ((q.2 : ℝ) - 1 / 2) / 2) q :=
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).sub contMDiff_const).div_const 2 |>.contMDiffAt
  have h2 : ContMDiffAt (I.prod (𝓡∂ 1)) J ∞
      (fun q : F × unitInterval => (B i).point (q.1, ((q.2 : ℝ) - 1 / 2) / 2)) q :=
    ContMDiffAt.comp q (g := (B i).point) ((B i).contMDiffAt_point _ hi _ ha)
      (contMDiffAt_fst.prodMk h1)
  have h3 : ContMDiffAt (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : F × unitInterval => (B i).transition (B j) q.1 ((q.2 - 1 / 2) / 2)) q :=
    ContMDiffAt.comp q (g := (B j).height) ((B j).contMDiffAt_height _ (by
      show p ((B i).point (q.1, ((q.2 : ℝ) - 1 / 2) / 2)) ∈ (B j).dom
      rw [(B i).proj_point _ hi _ ha]
      exact hj)) h2
  exact (contMDiffAt_const.add (contMDiffAt_const.mul h3)).contMDiffWithinAt

/-- The bundle of closed intervals with the given changes of levels. -/
def core : FiberBundleCore F F unitInterval where
  baseSet i := (B i).dom
  isOpen_baseSet i := (B i).dom.isOpen
  indexAt y := y
  mem_baseSet_at := hB.mem_dom
  coordChange := levelChange B
  coordChange_self i y hy t := Subtype.ext <| by
    rw [hB.coe_levelChange hy hy, FibreChart.transition, (B i).height_point y hy _ (half_sub_mem t)]
    ring
  continuousOn_coordChange i j :=
    continuous_snd.comp_continuousOn (hB.contMDiffOn_levelChange i j).continuousOn
  coordChange_comp i j k y hy t := Subtype.ext <| by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hy
    have ha := half_sub_mem t
    have h1 : ((levelChange B i j y t : ℝ) - 1 / 2) / 2 =
        (B j).height ((B i).point (y, ((t : ℝ) - 1 / 2) / 2)) := by
      rw [hB.coe_levelChange hi hj, FibreChart.transition]
      ring
    have h2 := (B j).point_height ((B i).point (y, ((t : ℝ) - 1 / 2) / 2))
      (by rw [(B i).proj_point y hi _ ha]; exact hj)
    rw [(B i).proj_point y hi _ ha] at h2
    rw [hB.coe_levelChange hj hk, hB.coe_levelChange hi hk, h1, FibreChart.transition, h2,
      FibreChart.transition]

/-- The total space of the bundle of closed intervals is charted by its trivialisations. -/
instance : ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) hB.core.TotalSpace :=
  hB.core.totalSpaceChartedSpace

/-- The zero section of the bundle of closed intervals: the middle of each fibre. -/
def zero (y : F) : hB.core.TotalSpace := ⟨y, ⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- The total space of the bundle of closed intervals is a manifold. -/
theorem isManifold [IsManifold I ∞ F] : IsManifold (I.prod (𝓡∂ 1)) ∞ hB.core.TotalSpace :=
  hB.core.isManifold_totalSpace I (𝓡∂ 1) hB.contMDiffOn_levelChange

/-- The level of a point of the bundle of closed intervals in the trivialisation attached to its
fibre. -/
def level (x : hB.core.TotalSpace) : unitInterval := x.2

/-- The level of a point of the bundle of closed intervals in a trivialisation. -/
theorem coe_localTriv_snd {i : F} {x : hB.core.TotalSpace} (hi : x.proj ∈ (B i).dom) :
    ((hB.core.localTriv i x).2 : ℝ) =
      1 / 2 + 2 * (B x.proj).transition (B i) x.proj ((hB.level x - 1 / 2) / 2) :=
  hB.coe_levelChange (hB.mem_dom _) hi (hB.level x)

/-- The zero section is the middle level in every trivialisation. -/
theorem coe_localTriv_zero (hps : ∀ x, p (s x) = x) {i y : F} (hy : y ∈ (B i).dom) :
    ((hB.core.localTriv i (hB.zero y)).2 : ℝ) = 1 / 2 := by
  rw [hB.coe_localTriv_snd (x := hB.zero y) hy]
  show 1 / 2 + 2 * (B y).transition (B i) y ((1 / 2 - 1 / 2) / 2) = 1 / 2
  rw [sub_self, zero_div, FibreChart.transition, (B y).point_zero (hB.mem_dom y) hps,
    (B i).height_section y hy, mul_zero, add_zero]

/-- The closed intervals form an official bundle. -/
theorem isIBundleWithZeroSection (hps : ∀ x, p (s x) = x) :
    Manifold.IsIBundleWithZeroSection (I.prod (𝓡∂ 1)) I hB.core.proj hB.zero := fun b =>
  ⟨hB.core.localTriv b, hB.mem_dom b,
    hB.core.contMDiffOn_localTriv I (𝓡∂ 1) hB.contMDiffOn_levelChange b,
    hB.core.contMDiffOn_localTriv_symm I (𝓡∂ 1) hB.contMDiffOn_levelChange b,
    fun _ hy => ⟨rfl, hB.coe_localTriv_zero hps hy⟩⟩

/-- The changes of heights are linear. -/
theorem two_mul_transition {i j y : F} (hi : y ∈ (B i).dom) (hj : y ∈ (B j).dom) {a : ℝ}
    (ha : a ∈ heights) : 2 * (B i).transition (B j) y (a / 2) = (B i).transition (B j) y a := by
  obtain ⟨σ, -, h⟩ := hB.exists_transition_eq hi hj
  obtain ⟨h0, h1⟩ : -(1 / 2) < a ∧ a < 1 / 2 := ha
  rw [h a ⟨h0, h1⟩, h (a / 2) ⟨by linarith, by linarith⟩]
  ring

/-- The level of a height. -/
def levelOf (a : ℝ) : unitInterval := projIcc 0 1 zero_le_one (1 / 2 + a)

omit hB in
/-- The level of a height, written out. -/
theorem coe_levelOf {a : ℝ} (ha : a ∈ heights) : (levelOf a : ℝ) = 1 / 2 + a :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by linarith [show -(1 / 2) < a from ha.1], by linarith [show a < 1 / 2 from ha.2]⟩)

/-- A point of the given bundle as a point of the bundle of closed intervals. -/
def toClosed (m : M) : hB.core.TotalSpace := ⟨p m, levelOf ((B (p m)).height m)⟩

/-- The level of a point of the given bundle in a trivialisation. -/
theorem coe_localTriv_toClosed {i : F} {m : M} (hi : p m ∈ (B i).dom) :
    ((hB.core.localTriv i (hB.toClosed m)).2 : ℝ) = 1 / 2 + (B i).height m := by
  have hm := (B (p m)).height_mem m (hB.mem_dom _)
  rw [hB.coe_localTriv_snd (x := hB.toClosed m) hi]
  show 1 / 2 + 2 * (B (p m)).transition (B i) (p m)
    (((levelOf ((B (p m)).height m) : ℝ) - 1 / 2) / 2) = _
  rw [coe_levelOf hm, add_sub_cancel_left, hB.two_mul_transition (hB.mem_dom _) hi hm,
    FibreChart.transition, (B (p m)).point_height m (hB.mem_dom _)]

/-- The points of the given bundle are no end points of the closed intervals. -/
theorem toClosed_mem (m : M) : hB.toClosed m ∈ openFibres hB.core.proj := by
  refine ⟨hB.core.localTriv (p m), hB.mem_dom _, ?_⟩
  obtain ⟨h0, h1⟩ : -(1 / 2) < (B (p m)).height m ∧ (B (p m)).height m < 1 / 2 :=
    (B (p m)).height_mem m (hB.mem_dom _)
  rw [hB.coe_localTriv_toClosed (hB.mem_dom _)]
  constructor <;> linarith

/-- A point of the bundle of closed intervals that is no end point, as a point of the given
bundle. -/
def ofClosed (x : hB.core.TotalSpace) : M := (B x.proj).point (x.proj, hB.level x - 1 / 2)

/-- The level of an inner point is that of a height. -/
theorem level_sub_mem {x : hB.core.TotalSpace} (hx : x ∈ openFibres hB.core.proj) :
    (hB.level x : ℝ) - 1 / 2 ∈ heights := by
  have h := (mem_openFibres_iff (hB.core.localTriv x.proj)
    (show x ∈ (hB.core.localTriv x.proj).source from hB.mem_dom _)).1 hx
  have h1 : hB.core.localTriv x.proj x = (x.proj, hB.level x) :=
    Prod.ext rfl (hB.core.coordChange_self _ _ (hB.mem_dom _) _)
  rw [h1] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The point of the given bundle in any trivialisation. -/
theorem ofClosed_eq {i : F} {x : hB.core.TotalSpace} (hi : x.proj ∈ (B i).dom)
    (hx : x ∈ openFibres hB.core.proj) :
    hB.ofClosed x = (B i).point (x.proj, (hB.core.localTriv i x).2 - 1 / 2) := by
  have ha := hB.level_sub_mem hx
  have h := (B i).point_height (hB.ofClosed x)
    (by rw [ofClosed, (B x.proj).proj_point _ (hB.mem_dom _) _ ha]; exact hi)
  rw [hB.coe_localTriv_snd hi, hB.two_mul_transition (hB.mem_dom _) hi ha, add_sub_cancel_left]
  rw [ofClosed, (B x.proj).proj_point _ (hB.mem_dom _) _ ha] at h
  exact h.symm

/-- A point of the given bundle is recovered from the bundle of closed intervals. -/
theorem ofClosed_toClosed (m : M) : hB.ofClosed (hB.toClosed m) = m := by
  show (B (p m)).point (p m, (levelOf ((B (p m)).height m) : ℝ) - 1 / 2) = m
  rw [coe_levelOf ((B (p m)).height_mem m (hB.mem_dom _)), add_sub_cancel_left,
    (B (p m)).point_height m (hB.mem_dom _)]

/-- An inner point of a closed interval is recovered from the given bundle. -/
theorem toClosed_ofClosed {x : hB.core.TotalSpace} (hx : x ∈ openFibres hB.core.proj) :
    hB.toClosed (hB.ofClosed x) = x := by
  have ha : ((hB.core.localTriv x.proj x).2 : ℝ) - 1 / 2 ∈ heights := by
    have h := (mem_openFibres_iff (hB.core.localTriv x.proj)
      (show x ∈ (hB.core.localTriv x.proj).source from hB.mem_dom _)).1 hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hm : p (hB.ofClosed x) = x.proj := by
    rw [hB.ofClosed_eq (hB.mem_dom _) hx, (B _).proj_point _ (hB.mem_dom _) _ ha]
  have hd : p (hB.ofClosed x) ∈ (B x.proj).dom := by rw [hm]; exact hB.mem_dom _
  refine (hB.core.localTriv x.proj).injOn hd (hB.mem_dom _) (Prod.ext hm (Subtype.ext ?_))
  refine (hB.coe_localTriv_toClosed hd).trans ?_
  rw [hB.ofClosed_eq (hB.mem_dom _) hx, (B _).height_point _ (hB.mem_dom _) _ ha,
    add_sub_cancel]
  rfl

/-- The map into the bundle of closed intervals is smooth. -/
theorem contMDiff_toClosed (hp : ContMDiff J I ∞ p) :
    ContMDiff J (I.prod (𝓡∂ 1)) ∞ hB.toClosed := fun m => by
  set e := hB.core.localTriv (p m) with he
  have hm : ∀ᶠ m' in 𝓝 m, p m' ∈ (B (p m)).dom :=
    hp.continuous.continuousAt.eventually ((B (p m)).dom.isOpen.mem_nhds (hB.mem_dom _))
  have h1 : ContMDiffAt J (𝓡∂ 1) ∞ (fun m' => levelOf ((B (p m)).height m')) m := by
    obtain ⟨h0, h1⟩ : -(1 / 2) < (B (p m)).height m ∧ (B (p m)).height m < 1 / 2 :=
      (B (p m)).height_mem m (hB.mem_dom _)
    have h2 : ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞ levelOf ((B (p m)).height m) :=
      ContMDiffAt.comp _ (g := projIcc (0 : ℝ) 1 zero_le_one)
        ((contMDiffOn_projIcc _ ⟨by linarith, by linarith⟩).contMDiffAt
          (Icc_mem_nhds (by linarith) (by linarith))) (contMDiffAt_const.add contMDiffAt_id)
    exact ContMDiffAt.comp m (g := levelOf) h2 ((B (p m)).contMDiffAt_height m (hB.mem_dom _))
  have h3 : ContMDiffAt J (I.prod (𝓡∂ 1)) ∞
      (fun m' => e.toOpenPartialHomeomorph.symm (p m', levelOf ((B (p m)).height m'))) m := by
    have h4 : ((p m, levelOf ((B (p m)).height m)) : F × unitInterval) ∈ e.target :=
      e.mem_target.2 (hB.mem_dom _)
    exact ContMDiffAt.comp m (g := e.toOpenPartialHomeomorph.symm)
      ((hB.core.contMDiffOn_localTriv_symm I (𝓡∂ 1) hB.contMDiffOn_levelChange (p m) _
        h4).contMDiffAt (e.open_target.mem_nhds h4)) (hp.contMDiffAt.prodMk h1)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hm] with m' hm'
  have h5 : e (hB.toClosed m') = (p m', levelOf ((B (p m)).height m')) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [hB.coe_localTriv_toClosed hm', coe_levelOf ((B (p m)).height_mem m' hm')]
  rw [← h5]
  exact (e.toOpenPartialHomeomorph.left_inv (show hB.toClosed m' ∈ e.source from hm')).symm

/-- The map out of the inner points of the closed intervals is smooth. -/
theorem contMDiff_ofClosed : ContMDiff (I.prod (𝓡∂ 1)) J ∞
    fun x : openFibres hB.core.proj => hB.ofClosed x := fun x => by
  set e := hB.core.localTriv x.1.proj with he
  have hx : x.1 ∈ e.source := hB.mem_dom _
  have hn : ∀ᶠ x' : openFibres hB.core.proj in 𝓝 x, x'.1.proj ∈ (B x.1.proj).dom :=
    continuous_subtype_val.continuousAt.eventually (e.open_source.mem_nhds hx)
  have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞
      (fun x' : openFibres hB.core.proj => e x') x :=
    ContMDiffAt.comp x (g := e)
      ((hB.core.contMDiffOn_localTriv I (𝓡∂ 1) hB.contMDiffOn_levelChange x.1.proj _
        hx).contMDiffAt (e.open_source.mem_nhds hx)) contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) ∞
      (fun x' : openFibres hB.core.proj => ((e x').1, ((e x').2 : ℝ) - 1 / 2)) x :=
    (contMDiffAt_fst.comp x h1).prodMk
      ((contMDiff_subtypeVal_Icc.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)).sub
        contMDiffAt_const)
  have h := (mem_openFibres_iff e hx).1 x.2
  have h3 := ContMDiffAt.comp x (g := (B x.1.proj).point)
    ((B x.1.proj).contMDiffAt_point _ (hB.mem_dom _) _
      ⟨by linarith [h.1], by linarith [h.2]⟩) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hn] with x' hx'
  exact hB.ofClosed_eq hx' x'.2

/-- The given bundle is diffeomorphic to the inner points of the bundle of closed intervals. -/
def diffeomorph (hp : ContMDiff J I ∞ p) :
    M ≃ₘ^∞⟮J, I.prod (𝓡∂ 1)⟯ openFibres hB.core.proj where
  toFun m := ⟨hB.toClosed m, hB.toClosed_mem m⟩
  invFun x := hB.ofClosed x
  left_inv := hB.ofClosed_toClosed
  right_inv x := Subtype.ext (hB.toClosed_ofClosed x.2)
  contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (hB.contMDiff_toClosed hp)
  contMDiff_invFun := hB.contMDiff_ofClosed

end IsStraight

/-- A bundle diffeomorphic to an interval bundle of the proofs is one. -/
theorem isIntervalBundleWithZeroSection_of_diffeomorph {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] {q : N → F} {z : F → N}
    (h : Canon.IsIntervalBundleWithZeroSection I K q z) (Φ : M ≃ₘ^∞⟮J, K⟯ N)
    (hp : ∀ m, q (Φ m) = p m) (hs : ∀ y, Φ (s y) = z y) :
    Canon.IsIntervalBundleWithZeroSection I J p s := by
  obtain ⟨hq, hz, hqz, htriv⟩ := h
  obtain rfl : q ∘ Φ = p := funext hp
  obtain rfl : Φ.symm ∘ z = s := funext fun y => by
    rw [comp_apply, ← hs, Φ.symm_apply_apply]
  refine ⟨hq.comp Φ.contMDiff, Φ.symm.contMDiff.comp hz, fun y => ?_, fun b => ?_⟩
  · rw [comp_apply, comp_apply, Φ.apply_symm_apply, hqz]
  obtain ⟨U, e, hb, hfst, hmid⟩ := htriv b
  let r : (⟨(q ∘ Φ) ⁻¹' U, U.isOpen.preimage (hq.comp Φ.contMDiff).continuous⟩ :
      TopologicalSpace.Opens M) ≃ₘ^∞⟮J, K⟯
        (⟨q ⁻¹' U, U.isOpen.preimage hq.continuous⟩ : TopologicalSpace.Opens N) :=
    { toFun := fun m => ⟨Φ m, m.2⟩
      invFun := fun x => ⟨Φ.symm x, by
        show q (Φ (Φ.symm x)) ∈ U
        rw [Φ.apply_symm_apply]
        exact x.2⟩
      left_inv := fun m => Subtype.ext (Φ.symm_apply_apply m)
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x)
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (Φ.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun :=
        Manifold.contMDiff_opens_iff.2 (Φ.symm.contMDiff.comp contMDiff_subtype_val) }
  refine ⟨U, r.trans e, hb, fun m => hfst _, fun y hy => ?_⟩
  have hy' : q (z y) ∈ U := by
    rw [hqz]
    exact y.2
  exact (congrArg e (show r ⟨(Φ.symm ∘ z) y, hy⟩ = ⟨z y, hy'⟩ from
    Subtype.ext (Φ.apply_symm_apply (z y)))).trans (hmid y hy')

/-- **Interval bundles.**  Over a finite-dimensional manifold that is Hausdorff and `σ`-compact, a
projection and a section form an interval bundle of the proofs, with open fibres, if and only if
they are the projection and the zero section of the inner points of an official bundle, with closed
fibres. -/
theorem isIntervalBundleWithZeroSection_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type u} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    [SigmaCompactSpace F] {p : M → F} {s : F → M} :
    Canon.IsIntervalBundleWithZeroSection I J p s ↔
      ∃ (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) N)
        (_ : IsManifold (I.prod (𝓡∂ 1)) ∞ N) (q : N → F) (z : F → N)
        (h : Manifold.IsIBundleWithZeroSection (I.prod (𝓡∂ 1)) I q z)
        (Φ : M ≃ₘ^∞⟮J, I.prod (𝓡∂ 1)⟯ openFibres q),
        (∀ m, openProj q (Φ m) = p m) ∧ ∀ y, Φ (s y) = openSection h y := by
  refine ⟨fun h => ?_, fun ⟨N, _, _, _, q, z, h, Φ, hp, hs⟩ =>
    isIntervalBundleWithZeroSection_of_diffeomorph
      (isIntervalBundleWithZeroSection_openFibres h) Φ hp hs⟩
  have hps : ∀ x, p (s x) = x := h.2.2.1
  obtain ⟨B, hB⟩ := exists_isStraight h
  refine ⟨hB.core.TotalSpace, inferInstance, inferInstance, hB.isManifold, hB.core.proj, hB.zero,
    hB.isIBundleWithZeroSection hps, hB.diffeomorph h.1, fun m => rfl, fun y => Subtype.ext ?_⟩
  have hy : p (s y) ∈ (B y).dom := by
    rw [hps]
    exact hB.mem_dom y
  refine (hB.core.localTriv y).injOn hy (hB.mem_dom y) (Prod.ext (hps y) (Subtype.ext ?_))
  refine (hB.coe_localTriv_toClosed hy).trans ?_
  rw [(B y).height_section y (hB.mem_dom y), add_zero]
  exact (hB.coe_localTriv_zero hps (hB.mem_dom y)).symm

end Published2.Links.IntervalBundle

end
