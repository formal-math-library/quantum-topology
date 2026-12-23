/-
The amount by which a framing is twisted along a circle of the surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Exchange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Winding

/-!
# The amount of a twist on the surface

A twist along the disc of a circle turns the framing along the surface about the normal, on the left
of the circle only. The amount of the turn is a function on the surface which jumps by one across
the circle.

## Main definitions

* `FurtherProofs.KuperbergFramed.rimAmount`: the amount.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistChart.isJump`: it jumps along the circle.
* `FurtherProofs.KuperbergFramed.isJumpSystem_rimAmount`: the amounts for all circles.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The amount of the twist at a given height above the disc. -/
def heightAmount (t : ℝ) : ℝ := if -2 < t then 1 - rampAngle t / π else 0

variable {t : ℝ}

/-- Below the disc. -/
theorem heightAmount_of_le (ht : t ≤ -2) : heightAmount t = 0 := if_neg ht.not_gt

/-- Just above the disc. -/
theorem heightAmount_of_mem (ht : t ∈ Ioc (-2) (-1)) : heightAmount t = 1 := by
  rw [heightAmount, if_pos ht.1, rampAngle_of_le ht.2, zero_div, sub_zero]

/-- Far above the disc. -/
theorem heightAmount_of_ge (ht : 1 ≤ t) : heightAmount t = 0 := by
  rw [heightAmount, if_pos (by linarith), rampAngle_of_ge ht, div_self Real.pi_ne_zero, sub_self]

/-- It jumps at the height of the disc only. -/
theorem continuousAt_heightAmount (ht : t ≠ -2) : ContinuousAt heightAmount t := by
  rcases ht.lt_or_gt with h1 | h1
  · exact continuousAt_const.congr ((eventually_lt_nhds h1).mono fun s hs =>
      (heightAmount_of_le hs.le).symm)
  · have h2 : Continuous fun s => 1 - rampAngle s / π := by
      unfold rampAngle
      fun_prop
    exact h2.continuousAt.congr ((eventually_gt_nhds h1).mono fun s hs => (if_pos hs).symm)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : VecThree → M}

/-- **The amount of the twist** along the disc in the chart `E`. -/
def rimAmount (E : VecThree → M) : M → ℝ :=
  Function.extend E (fun x => heightAmount (x 2)) fun _ => 0

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Off the chart nothing is twisted. -/
theorem rimAmount_of_notMem {p : M} (hp : p ∉ range E) : rimAmount E p = 0 :=
  Function.extend_apply' _ _ _ hp

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M}

namespace IsTwistChart

variable (hE : IsTwistChart o h c E)

include hE

/-- The amount in the chart. -/
theorem rimAmount_apply (x : VecThree) : rimAmount E (E x) = heightAmount (x 2) :=
  hE.injective.extend_apply _ _ x

/-- The circle in the chart. -/
theorem mem_range_iff {x : VecThree} (hx : ‖planeCoord x‖ = 1) : E x ∈ range c ↔ x 2 = -2 := by
  rw [← hE.range_rimCircle]
  refine ⟨fun ⟨z, hz⟩ => ?_, fun h2 => ⟨⟨planeCoord x, mem_sphere_zero_iff_norm.2 hx⟩, ?_⟩⟩
  · rw [← hE.injective hz]
    rfl
  · change E !₂[x 0, x 1, -2] = E x
    congr 1
    ext i
    fin_cases i
    exacts [rfl, rfl, h2.symm]

/-- The points of the circle. -/
theorem exists_of_mem_range {p : M} (hp : p ∈ range c) :
    ∃ x, E x = p ∧ ‖planeCoord x‖ = 1 ∧ x 2 = -2 := by
  rw [← hE.range_rimCircle] at hp
  obtain ⟨z, rfl⟩ := hp
  exact ⟨_, rfl, z.norm_coe, rfl⟩

/-- Along the circle nothing is twisted. -/
theorem rimAmount_circle (z : Circle) : rimAmount E (c z) = 0 := by
  obtain ⟨x, hx, -, hx2⟩ := hE.exists_of_mem_range ⟨z, rfl⟩
  rw [← hx, hE.rimAmount_apply, heightAmount_of_le hx2.le]

/-- Off the chart nothing is twisted nearby on the surface. -/
theorem eventually_rimAmount_eq_zero [T2Space M] {p : M} (hp : p ∉ range E) :
    ∀ᶠ q in 𝓝[{q | h q = 0}] p, rimAmount E q = 0 := by
  have h1 := ((isCompact_solidCylinder 1 2).image
    hE.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      (notMem_subset (image_subset_range _ _) hp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with q hq hq'
  by_cases h2 : q ∈ range E
  · obtain ⟨x, rfl⟩ := h2
    have h3 : ¬ |x 2| ≤ 2 := fun h3 => hq' ⟨x, ⟨((hE.apply_eq_zero_iff x).1 hq).le, h3⟩, rfl⟩
    rw [hE.rimAmount_apply]
    rcases lt_abs.1 (not_le.1 h3) with h4 | h4
    exacts [heightAmount_of_ge (by linarith), heightAmount_of_le (by linarith)]
  · exact rimAmount_of_notMem h2

/-- Near the circle the amount is zero or one. -/
theorem eventually_rimAmount {q : M} (hq : q ∈ range c) :
    ∀ᶠ p in 𝓝 q, rimAmount E p = 0 ∨ rimAmount E p = 1 := by
  obtain ⟨x, rfl, -, hx⟩ := hE.exists_of_mem_range hq
  have h1 : ∀ᶠ y : VecThree in 𝓝 x, y 2 < -1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually_lt_const
      (show x 2 < -1 by linarith)
  rw [← hE.isOpenEmbedding.map_nhds_eq, eventually_map]
  filter_upwards [h1] with y hy
  rw [hE.rimAmount_apply]
  rcases le_or_gt (y 2) (-2) with h2 | h2
  exacts [.inl (heightAmount_of_le h2), .inr (heightAmount_of_mem ⟨h2, hy.le⟩)]

/-- **The amount jumps along the circle.** -/
theorem isJump [T2Space M] : IsJump {p | h p = 0} c (rimAmount E) := by
  refine ⟨fun p hp => ?_, fun q hq => (hE.eventually_rimAmount hq).filter_mono inf_le_left,
    c 1, ⟨1, rfl⟩, ?_⟩
  · by_cases h1 : p ∈ range E
    · obtain ⟨x, rfl⟩ := h1
      have h2 : x 2 ≠ -2 := fun h2 =>
        hp.2 ((hE.mem_range_iff ((hE.apply_eq_zero_iff x).1 hp.1)).2 h2)
      refine (hE.isOpenEmbedding.continuousAt_iff.1 ?_).continuousWithinAt
      exact (ContinuousAt.comp (g := heightAmount) (f := fun x : VecThree => x 2)
        (continuousAt_heightAmount h2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).congr
          (.of_forall fun y => (hE.rimAmount_apply y).symm)
    · have h2 := (hE.eventually_rimAmount_eq_zero h1).filter_mono
        (nhdsWithin_mono p (sdiff_subset (t := range c)))
      exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq h2
        (rimAmount_of_notMem h1)
  · have h1 : Continuous fun s : ℝ => E !₂[1, 0, s - 2] :=
      hE.contMDiff.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        exacts [continuous_const, continuous_const, continuous_id.sub continuous_const]))
    have h2 : Tendsto (fun s : ℝ => E !₂[1, 0, s - 2]) (𝓝[≠] 0)
        (𝓝[{p | h p = 0} \ range c] (c 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hE.base]
        convert h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 3
        norm_num
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have h3 : ‖planeCoord (!₂[1, 0, s - 2] : VecThree)‖ = 1 := by
          rw [planeCoord_apply]
          exact norm_one (α := ℂ)
        refine ⟨(hE.apply_eq_zero_iff _).2 h3, fun h4 => hs ?_⟩
        have h5 : s - 2 = -2 := (hE.mem_range_iff h3).1 h4
        exact (by linarith : s = 0)
    refine ⟨(h2.mono_left (nhdsWithin_mono 0 (s := Iio 0) fun s hs => hs.ne)).frequently
      (Eventually.frequently ?_), (h2.mono_left (nhdsWithin_mono 0 (s := Ioi 0) fun s hs =>
        hs.ne')).frequently (Eventually.frequently ?_)⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hE.rimAmount_apply]
      exact heightAmount_of_le (show s - 2 ≤ -2 by linarith [mem_Iio.1 hs])
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
      rw [hE.rimAmount_apply]
      exact heightAmount_of_mem (show s - 2 ∈ Ioc (-2 : ℝ) (-1) from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)

end IsTwistChart

variable {g : ℕ} {α β : Fin g → Circle → M} {χ : VecThree → M} {i₀ : Fin g} {p : M}

/-- Near all base points the amount is zero or one. -/
theorem IsTwistPlace.eventually_rimAmount [T2Space M] (hE : IsTwistPlace o h α β χ i₀ E)
    (hp : p ∈ range (fun i => α i 1) ∪ range fun j => β j 1) :
    ∀ᶠ q in 𝓝[{q | h q = 0}] p, rimAmount E q = 0 ∨ rimAmount E q = 1 := by
  by_cases h1 : p ∈ range E
  · refine (hE.chart.eventually_rimAmount ?_).filter_mono inf_le_left
    rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · by_cases hi : i = i₀
      · exact ⟨1, by rw [hi]⟩
      · exact (hE.lower i hi 1 h1).elim
    · exact (hE.upper j h1).elim
  · exact (hE.chart.eventually_rimAmount_eq_zero h1).mono fun q hq => .inl hq

/-- Where the fans start nothing is twisted. -/
theorem IsTwistPlace.rimAmount_of_mem_startSet (hE : IsTwistPlace o h α β χ i₀ E)
    (hp : p ∈ startSet χ) : rimAmount E p = 0 := by
  obtain ⟨v, hv, rfl⟩ := hp
  refine rimAmount_of_notMem (hE.ball v ?_)
  exact hv.elim (norm_le_one_of_mem_startBall (.inl rfl)) (norm_le_one_of_mem_startBall (.inr rfl))

/-- **The amounts of the twists along all circles** form a jump system. -/
theorem isJumpSystem_rimAmount [T2Space M] {E E' : Fin g → VecThree → M}
    (hE : ∀ i, IsTwistPlace o h α β χ i (E i))
    (hE' : ∀ j, IsTwistPlace o (fun p => -h p) β α (χ ∘ halfTurn) j (E' j)) :
    IsJumpSystem h α β χ (fun i => rimAmount (E i)) fun j => rimAmount (E' j) := by
  refine ⟨fun i => (hE i).chart.isJump, fun j => ?_, fun i p hp =>
    ⟨(hE i).rimAmount_of_mem_startSet hp, (hE' i).rimAmount_of_mem_startSet ?_⟩, fun q hq i =>
      ((hE i).eventually_rimAmount hq).and ?_⟩
  · simpa only [neg_eq_zero] using (hE' j).chart.isJump
  · rwa [startSet_comp_halfTurn]
  · simpa only [neg_eq_zero] using (hE' i).eventually_rimAmount hq.symm

end FurtherProofs.KuperbergFramed

end
