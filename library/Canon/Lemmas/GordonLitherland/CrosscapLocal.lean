/-
Transfer numbers of the pushed loops and of the core of a crosscap.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLift
import Canon.Lemmas.Knot.GordonLitherland.Transfer
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingJump

/-!
# The form on the surface with a crosscap, away from the core

Pushed off the box, loops of the old surface keep their transfer linking numbers on the new one.
The push-offs of the core stay in a small ball of the box, which the pushed loops avoid, and the
other way round, so the core has transfer linking number zero with every pushed loop.

## Main results

* `Knot.GordonLitherland.EdgeBox.isTransferLinkingNumber_push`.
* `Knot.GordonLitherland.EdgeBox.isTransferLinkingNumber_push_coreLoop`,
  `Knot.GordonLitherland.EdgeBox.isTransferLinkingNumber_coreLoop_push`.
-/

open Set Metric Filter Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.EdgeBox

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n} (B : EdgeBox L F j)

/-- Outside a smaller ball of the box the tangent vectors of the two surfaces are the same. -/
theorem tangentConeAt_surface_eq {x : E3} (hx : x ∉ B.map '' closedBall 0 4) :
    tangentConeAt ℝ B.surface x = tangentConeAt ℝ F x := by
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 ?_)
  filter_upwards [(B.isClosed_image_closedBall 4).isOpen_compl.mem_nhds hx] with y hy
  exact propext ⟨fun h => (B.surface_diff_eq.subset ⟨h, hy⟩).1,
    fun h => (B.surface_diff_eq.symm.subset ⟨h, hy⟩).1⟩

/-- A pushed point avoids the middle of the box. -/
theorem push_one_notMem {x : E3} (hx : x ∈ F) {r : ℝ} (hr : r ≤ 5) :
    B.push 1 x ∉ B.map '' closedBall 0 r := fun h =>
  (B.push_one_mem hx).2 (image_mono (closedBall_subset_closedBall hr) h)

/-- **Pushed loops keep their transfer linking numbers.** -/
theorem isTransferLinkingNumber_push (hF : L.IsSpanningSurface F) {a b : ℝ → E3}
    (ha : IsLoopIn F a) (hb : IsLoopIn F b) {m : ℤ} (hm : IsTransferLinkingNumber F a b m) :
    IsTransferLinkingNumber B.surface (fun t => B.push 1 (a t)) (fun t => B.push 1 (b t)) m := by
  have hloop : ∀ {x}, IsLoopIn F x → IsLoopIn F fun t => B.push 1 (x t) := fun hx =>
    ⟨B.contDiff_push.comp ((contDiff_const (c := (1 : ℝ))).prodMk hx.contDiff),
      fun t => congrArg (B.push 1) (hx.periodic t), fun t => B.push_mem 1 (hx.mem t)⟩
  obtain ⟨hac, ham, hae⟩ := B.isHomotopy_push ha
  obtain ⟨hbc, hbm, hbe⟩ := B.isHomotopy_push hb
  obtain ⟨ν, hν, h⟩ := isTransferLinkingNumber_of_homotopy_right hF.2.2.1 hF.2.2.2 hF.1
    (hloop ha) hb (hloop hb) hbc hbm hbe (fun t _ => B.push_zero _) (fun t _ => rfl)
    (isTransferLinkingNumber_of_homotopy_left hF.2.2.1 hF.2.2.2 hF.1 ha (hloop ha) hb hac ham hae
      (fun t _ => B.push_zero _) (fun t _ => rfl) hm)
  exact ⟨ν, ⟨hν.1, fun t => ⟨(hν.2 t).1, fun w hw => (hν.2 t).2 w
    (B.tangentConeAt_surface_eq (B.push_one_notMem (hb.mem t) (by norm_num)) ▸ hw)⟩⟩, h⟩

/-- The short push-offs, twice round, of a loop in an open set lie in it. -/
theorem eventually_doublePushOff_mem {U : Set E3} (hU : IsOpen U) {b ν : ℝ → E3}
    (hb : Continuous b) (hbU : ∀ t, b t ∈ U) (hbp : Function.Periodic b (2 * Real.pi))
    (hν : Continuous ν) (hνp : Function.Periodic (fun t => ν (2 * t)) (2 * Real.pi)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, b (2 * t) + ε • ν (2 * t) ∈ U ∧ b (2 * t) - ε • ν (2 * t) ∈ U := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi),
      b (2 * t) + ε • ν (2 * t) ∈ U ∧ b (2 * t) - ε • ν (2 * t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hp : Continuous fun z : ℝ × ℝ => b (2 * z.2) + z.1 • ν (2 * z.2) := by fun_prop
    have hm : Continuous fun z : ℝ × ℝ => b (2 * z.2) - z.1 • ν (2 * z.2) := by fun_prop
    filter_upwards [(hp.continuousAt (x := ((0 : ℝ), t))).eventually_mem
        (hU.mem_nhds (by simpa using hbU (2 * t))),
      (hm.continuousAt (x := ((0 : ℝ), t))).eventually_mem
        (hU.mem_nhds (by simpa using hbU (2 * t)))] with z h1 h2 using ⟨h1, h2⟩
  filter_upwards [nhdsWithin_le_nhds h] with ε hε t
  obtain ⟨s, hs, e⟩ := (show Function.Periodic (fun t => (b (2 * t), ν (2 * t))) (2 * Real.pi) from
    fun t => Prod.ext (by
      show b (2 * (t + 2 * Real.pi)) = b (2 * t)
      rw [mul_add, ← hbp.int_mul 2 (2 * t)]
      push_cast
      ring_nf) (hνp t)).exists_mem_Ico₀
    Real.two_pi_pos t
  simp only [Prod.mk.injEq] at e
  rw [e.1, e.2]
  exact hε s (Ico_subset_Icc_self hs)

/-- A loop that avoids a small ball of the box does not link a loop in it. -/
theorem linkingIntegral_map_eq_zero {r : ℝ} {a w : ℝ → E3} (ha : ContDiff ℝ ∞ a)
    (hap : Function.Periodic a (2 * Real.pi)) (haoff : ∀ t, a t ∉ B.map '' closedBall 0 r)
    (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w (2 * Real.pi))
    (hwr : ∀ t, w t ∈ closedBall (0 : E3) r) :
    linkingIntegral a (fun t => B.map (w t)) = 0 ∧ linkingIntegral (fun t => B.map (w t)) a = 0 := by
  have hne : ∀ v ∈ uIcc (0 : ℝ) 1, ∀ s t, a s ≠ B.map ((1 - v) • w t) := by
    intro v hv s t e
    rw [uIcc_of_le zero_le_one] at hv
    refine haoff s ⟨(1 - v) • w t, ?_, e.symm⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hv.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hv.1])).trans
      (mem_closedBall_zero_iff.1 (hwr t))
  have hmap : ContDiff ℝ 1 fun t => B.map (w t) := (B.contDiff_map.comp hw).of_le (by simp)
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => a)
    (g₂ := fun v t => B.map ((1 - v) • w t)) ((ha.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((B.contDiff_map.comp ((contDiff_const.sub contDiff_fst).smul (hw.comp contDiff_snd))).of_le
      ENat.LEInfty.out)
    (fun _ => hap) (fun v t => by simp only [hwp t]) hne
  simp only [sub_zero, one_smul, sub_self, zero_smul, linkingIntegral_const_right] at key
  refine ⟨key, ?_⟩
  rw [linkingIntegral_symm hmap (ha.of_le (by simp)) fun s t e =>
    haoff t ⟨w s, hwr s, e⟩]
  exact key

/-- **The core has number zero with a pushed loop.** -/
theorem isTransferLinkingNumber_push_coreLoop (hF : L.IsSpanningSurface F) {a : ℝ → E3}
    (ha : IsLoopIn F a) :
    IsTransferLinkingNumber B.surface (fun t => B.push 1 (a t)) B.coreLoop 0 := by
  have hS := B.isSpanningSurface_surface hF
  have hC := B.isLoopIn_coreLoop
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hS.2.2.1 hS.2.2.2 hC.contDiff hC.mem
  have hνp := hν.periodic_double hS.2.2.1 hS.2.2.2 hC.mem hC.periodic
  have hPa := B.isLoopIn_push ha
  have hsub : B.map '' ball 0 3 ⊆ B.chart.target :=
    B.image_ball ▸ image_mono (ball_subset_ball (by norm_num))
  have hsymm : ContDiffOn ℝ ∞ B.chart.symm B.chart.target := by
    have hg := B.mem_groupoid
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg
    simpa [contDiffPregroupoid] using hg.2
  have hzero : ∀ {z : ℝ → E3}, ContDiff ℝ ∞ z → Function.Periodic z (2 * Real.pi) →
      (∀ t, z t ∈ B.map '' ball 0 3) →
      curveLinkingNumber (fun t => B.push 1 (a t)) z = 0 := by
    intro z hz hzp hzU
    have e : z = fun t => B.map (B.chart.symm (z t)) := funext fun t => by
      obtain ⟨p, hp, he⟩ := hzU t
      rw [← he, B.symm_map (ball_subset_ball (by norm_num) hp)]
    rw [curveLinkingNumber, e]
    have h0 := (B.linkingIntegral_map_eq_zero (r := 3) (w := fun t => B.chart.symm (z t))
      hPa.contDiff hPa.periodic (fun t => B.push_one_notMem (ha.mem t) (by norm_num))
      (hsymm.comp_contDiff hz fun t => hsub (hzU t)) (fun t => by simp only [hzp t])
      fun t => by
        obtain ⟨p, hp, he⟩ := hzU t
        simp only [← he, B.symm_map (ball_subset_ball (by norm_num) hp)]
        exact ball_subset_closedBall hp).1
    rw [h0, zero_div, round_zero]
  refine ⟨ν, hν, ?_⟩
  filter_upwards [eventually_doublePushOff_mem (B.isOpen_image (S := ball 0 3) isOpen_ball
      (ball_subset_ball (by norm_num))) hC.contDiff.continuous
    (fun t => ⟨core t, mem_ball_zero_iff.2 (by linarith [norm_core_lt t]), rfl⟩) hC.periodic
    hν.1.continuous hνp] with ε hε
  have hb2 : ContDiff ℝ ∞ fun t => B.coreLoop (2 * t) :=
    hC.contDiff.comp (contDiff_const.mul contDiff_id)
  have hn2 : ContDiff ℝ ∞ fun t => ε • ν (2 * t) :=
    (hν.1.comp (contDiff_const.mul contDiff_id)).const_smul ε
  have hb2p : ∀ t, B.coreLoop (2 * (t + 2 * Real.pi)) = B.coreLoop (2 * t) := fun t => by
    rw [mul_add]
    refine Eq.trans ?_ (hC.periodic.int_mul 2 (2 * t))
    push_cast
    ring_nf
  rw [hzero (hb2.add hn2)
      (fun t => by simp only [hb2p t, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hνp t])
      fun t => (hε t).1,
    hzero (hb2.sub hn2)
      (fun t => by simp only [hb2p t, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hνp t])
      fun t => (hε t).2]
  norm_num

/-- **A pushed loop has number zero with the core.** -/
theorem isTransferLinkingNumber_coreLoop_push (hF : L.IsSpanningSurface F) {b : ℝ → E3}
    (hb : IsLoopIn F b) :
    IsTransferLinkingNumber B.surface B.coreLoop (fun t => B.push 1 (b t)) 0 := by
  have hS := B.isSpanningSurface_surface hF
  have hPb := B.isLoopIn_push hb
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hS.2.2.1 hS.2.2.2 hPb.contDiff hPb.mem
  have hνp := hν.periodic_double hS.2.2.1 hS.2.2.2 hPb.mem hPb.periodic
  refine ⟨ν, hν, ?_⟩
  filter_upwards [eventually_doublePushOff_mem (B.isClosed_image_closedBall 2).isOpen_compl
    hPb.contDiff.continuous (fun t => B.push_one_notMem (hb.mem t) (by norm_num)) hPb.periodic
    hν.1.continuous hνp] with ε hε
  have hb2 : ContDiff ℝ ∞ fun t => B.push 1 (b (2 * t)) :=
    hPb.contDiff.comp (contDiff_const.mul contDiff_id)
  have hn2 : ContDiff ℝ ∞ fun t => ε • ν (2 * t) :=
    (hν.1.comp (contDiff_const.mul contDiff_id)).const_smul ε
  have hb2p : ∀ t, B.push 1 (b (2 * (t + 2 * Real.pi))) = B.push 1 (b (2 * t)) := fun t => by
    rw [mul_add]
    refine Eq.trans ?_ (hPb.periodic.int_mul 2 (2 * t))
    push_cast
    ring_nf
  have hzero : ∀ {z : ℝ → E3}, ContDiff ℝ ∞ z → Function.Periodic z (2 * Real.pi) →
      (∀ t, z t ∉ B.map '' closedBall 0 2) → curveLinkingNumber B.coreLoop z = 0 := by
    intro z hz hzp hzU
    rw [curveLinkingNumber, show B.coreLoop = fun t => B.map (core t) from rfl,
      (B.linkingIntegral_map_eq_zero hz hzp hzU contDiff_core periodic_core
        fun t => ball_subset_closedBall (mem_ball_zero_iff.2 (norm_core_lt t))).2,
      zero_div, round_zero]
  rw [hzero (hb2.add hn2)
      (fun t => by simp only [hb2p t, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hνp t])
      fun t => (hε t).1,
    hzero (hb2.sub hn2)
      (fun t => by simp only [hb2p t, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hνp t])
      fun t => (hε t).2]
  norm_num

end Knot.GordonLitherland.EdgeBox
