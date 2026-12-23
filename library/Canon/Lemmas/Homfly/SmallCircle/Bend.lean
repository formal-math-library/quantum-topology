/-
Bending a straight strand in a coordinate cube.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.StripTangle
import Canon.Lemmas.Skein.CompactBall
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Bending a straight strand in a coordinate cube

A strip of the standard cube that is flat near the ends thickens to a map of space that carries the
axis to the core of the strip and is the identity near the ends.  In a coordinate cube it gives a
map that bends a strand there; away from the cube it is the identity.

## Main definitions

* `Homfly.SmallCircle.thick S`: the thickened strip.
* `Homfly.SmallCircle.bend ψ S`: the thickened strip in the coordinate cube `ψ`.

## Main results

* `Homfly.SmallCircle.contDiffAt_bend`: families of strips bend a strand smoothly.
-/

noncomputable section

namespace Homfly.SmallCircle

open Set Skein FurtherTheory.CrossingCurl
open scoped ContDiff Topology Manifold

/-- The strip is flat near the ends of the cube. -/
def IsFlat (S : ℝ × ℝ → E3) : Prop :=
  ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]

/-- The thickened strip: the axis goes to the core, the second coordinate runs across the strip and
the third one along its normal. -/
def thick (S : ℝ × ℝ → E3) (q : E3) : E3 :=
  S (q 0, 0) + q 1 • (4 : ℝ) • acrossVel S (q 0) + q 2 • coreField S (q 0)

/-- The axis goes to the core. -/
theorem thick_axis (S : ℝ × ℝ → E3) (t : ℝ) : thick S !₂[t, 0, 0] = S (t, 0) := by
  simp [thick]

/-- Where a strip is flat the direction across it is that of the second coordinate. -/
theorem acrossVel_flat {S : ℝ × ℝ → E3} (h : IsFlat S) {t : ℝ} (ht : 2 < |t|) :
    acrossVel S t = !₂[0, 1 / 4, 0] := by
  have hev : S =ᶠ[𝓝 (t, 0)] fun q : ℝ × ℝ => !₂[q.1, q.2 / 4, 0] := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds
      (x := (t, (0 : ℝ))) ht] with q hq using h q.1 q.2 (le_of_lt hq)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : E3)) (t, 0) := by
    rw [differentiableAt_euclidean]
    intro k
    fin_cases k <;> simp
    all_goals fun_prop
  ext k
  rw [acrossVel, hev.fderiv_eq, Skein.Curl.fderiv_apply_coord hd]
  fin_cases k
  · simp [fderiv_fst]
  · simp [div_eq_mul_inv, fderiv_mul_const, fderiv_snd]
  · simp

/-- Near the ends the thickened strip is the identity. -/
theorem thick_of_flat {S : ℝ × ℝ → E3} (h : IsFlat S) {q : E3} (hq : 2 < |q 0|) :
    thick S q = q := by
  rw [thick, h _ _ hq.le, acrossVel_flat h hq, (core_flat h hq).2]
  ext k
  fin_cases k <;> simp [vertical]

/-- The direction across a smooth family of strips is smooth. -/
theorem contDiff_acrossVel {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => acrossVel (S p.1) p.2 := by
  have hg : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × ℝ => ((q.1.1, q.2) : ℝ × ℝ × ℝ) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h : ContDiff ℝ ∞ (Function.uncurry fun p : ℝ × ℝ => S p.1) :=
    ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => S p.1 p.2) hS hg
  have h' : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2, 0) : ℝ × ℝ) := contDiff_snd.prodMk contDiff_const
  exact (h.fderiv h' le_rfl).clm_apply contDiff_const

/-- A smooth family of strips thickens smoothly. -/
theorem contDiff_thick {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => thick (S p.1) p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 2 := by fun_prop
  have hg : ContDiff ℝ ∞ fun p : ℝ × E3 => ((p.1, p.2 0, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (h0.prodMk contDiff_const)
  have hg' : ContDiff ℝ ∞ fun p : ℝ × E3 => ((p.1, p.2 0) : ℝ × ℝ) := contDiff_fst.prodMk h0
  have hc : ContDiff ℝ ∞ fun p : ℝ × E3 => S p.1 (p.2 0, 0) :=
    ContDiff.comp (g := fun p : ℝ × ℝ × ℝ => S p.1 p.2) hS hg
  have hf := (contDiff_coreField_uncurry (S := S) hS).comp hg'
  simp only [Function.comp_def] at hf
  have ha : ContDiff ℝ ∞ fun p : ℝ × E3 => acrossVel (S p.1) (p.2 0) :=
    ContDiff.comp (g := fun p : ℝ × ℝ => acrossVel (S p.1) p.2)
      (contDiff_acrossVel (S := S) hS) hg'
  simp only [thick]
  exact (hc.add (h1.smul (ha.const_smul (4 : ℝ)))).add (h2.smul hf)

/-- A smooth strip thickens to a smooth map. -/
theorem contDiff_thick_const {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (thick S) := by
  have hS' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun q : E3 => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
  have h := (contDiff_thick (S := fun _ => S) hS').comp hg
  simp only [Function.comp_def] at h
  exact h

/-- The differential of the thickened strip along the axis. -/
theorem fderiv_thick {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (t : ℝ) (w : E3) :
    fderiv ℝ (thick S) !₂[t, 0, 0] w =
      w 0 • coreVel S t + w 1 • (4 : ℝ) • acrossVel S t + w 2 • coreField S t := by
  have hT := ((contDiff_thick_const hS).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (!₂[t, 0, 0] + (0 : ℝ) • w : E3))
  have h1 : HasDerivAt (fun ε : ℝ => (!₂[t, 0, 0] : E3) + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (!₂[t, 0, 0] : E3)
  have h2 := hT.comp_hasDerivAt (0 : ℝ) h1
  have ha : HasDerivAt (fun ε : ℝ => t + ε * w 0) (w 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add t
  have hb : HasDerivAt (fun ε : ℝ => ε * w 1) (w 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 1)
  have hc : HasDerivAt (fun ε : ℝ => ε * w 2) (w 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 2)
  have hS' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.comp contDiff_snd
  have hacr : ContDiff ℝ ∞ (acrossVel S) := by
    have h := (contDiff_acrossVel (S := fun _ => S) hS').comp
      (contDiff_const (c := (0 : ℝ)).prodMk (contDiff_id (E := ℝ)))
    simp only [Function.comp_def] at h
    exact h
  have hA := ((hacr.differentiable (by simp)).differentiableAt (x := t + 0 * w 0)).hasDerivAt.scomp
    (0 : ℝ) ha
  have hB := (((contDiff_coreField hS).differentiable (by simp)).differentiableAt
    (x := t + 0 * w 0)).hasDerivAt.scomp (0 : ℝ) ha
  have hC := (hasDerivAt_core hS (t + 0 * w 0)).scomp (0 : ℝ) ha
  have h3 := (hC.add (hb.smul (hA.const_smul (4 : ℝ)))).add (hc.smul hB)
  have e : (thick S ∘ fun ε : ℝ => (!₂[t, 0, 0] : E3) + ε • w) = fun ε : ℝ => S (t + ε * w 0, 0) +
      (ε * w 1) • (4 : ℝ) • acrossVel S (t + ε * w 0) + (ε * w 2) • coreField S (t + ε * w 0) := by
    funext ε
    simp [thick]
  rw [e] at h2
  have h4 := h2.unique h3
  simpa only [zero_smul, add_zero, zero_mul, zero_add, Pi.smul_apply, Function.comp_apply] using h4

/-! ### Bending in a coordinate cube -/

open Classical in
/-- The thickened strip in the coordinate cube `ψ`, the identity away from the cube. -/
def bend (ψ : E3 → E3) (S : ℝ × ℝ → E3) (p : E3) : E3 :=
  if p ∈ ψ '' standardBall then ψ (thick S (Function.invFun ψ p)) else p

variable {ψ : E3 → E3}

/-- The value of the bending map in terms of the coordinates. -/
theorem bend_apply (hψ : Function.Injective ψ) (S : ℝ × ℝ → E3) {q : E3}
    (hq : q ∈ standardBall) : bend ψ S (ψ q) = ψ (thick S q) := by
  rw [bend, if_pos (mem_image_of_mem _ hq), Function.leftInverse_invFun hψ]

/-- The bending map is the identity away from the cube. -/
theorem bend_of_notMem (S : ℝ × ℝ → E3) {p : E3} (hp : p ∉ ψ '' standardBall) :
    bend ψ S p = p :=
  if_neg hp

/-- The image of the cube is closed. -/
theorem isClosed_image_standardBall (hc : Continuous ψ) : IsClosed (ψ '' standardBall) :=
  (isCompact_standardBall.image hc).isClosed

/-- Near a point away from the cube all bending maps are the identity. -/
theorem eventually_bend_off (hc : Continuous ψ) {p : E3} (hp : p ∉ ψ '' standardBall) :
    ∀ᶠ p' in 𝓝 p, ∀ S, bend ψ S p' = p' := by
  filter_upwards [(isClosed_image_standardBall hc).isOpen_compl.mem_nhds hp] with p' hp' S
  exact bend_of_notMem S hp'

/-- Near the axis the bending maps are the thickened strips. -/
theorem eventually_bend_on (hψ : Function.Injective ψ) (t : ℝ) :
    ∀ᶠ q in 𝓝 (!₂[t, 0, 0] : E3), ∀ S, IsFlat S → bend ψ S (ψ q) = ψ (thick S q) := by
  have h0 : ContinuousAt (fun q : E3 => |q 0|) !₂[t, 0, 0] := by fun_prop
  have h1 : ContinuousAt (fun q : E3 => |q 1|) !₂[t, 0, 0] := by fun_prop
  have h2 : ContinuousAt (fun q : E3 => |q 2|) !₂[t, 0, 0] := by fun_prop
  have h1' : ∀ᶠ q in 𝓝 (!₂[t, 0, 0] : E3), |q 1| < 3 := h1.eventually (gt_mem_nhds (by simp))
  have h2' : ∀ᶠ q in 𝓝 (!₂[t, 0, 0] : E3), |q 2| < 3 := h2.eventually (gt_mem_nhds (by simp))
  rcases lt_or_ge |t| 3 with h | h
  · have h0' : ∀ᶠ q in 𝓝 (!₂[t, 0, 0] : E3), |q 0| < 3 :=
      h0.eventually (gt_mem_nhds (by simpa using h))
    filter_upwards [h0', h1', h2'] with q a b c S _
    refine bend_apply hψ S fun k => ?_
    fin_cases k
    exacts [a.le, b.le, c.le]
  · have h0' : ∀ᶠ q in 𝓝 (!₂[t, 0, 0] : E3), 2 < |q 0| :=
      h0.eventually (lt_mem_nhds (by simp; linarith))
    filter_upwards [h0'] with q a S hS
    by_cases hq : q ∈ standardBall
    · exact bend_apply hψ S hq
    · rw [bend_of_notMem S fun hm => hq (hψ.mem_set_image.1 hm), thick_of_flat hS a]

/-! ### Smoothness -/

section Smooth

variable (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ) (hinj : Function.Injective ψ)
include hψ hinj

/-- The coordinates depend smoothly on the point. -/
theorem contDiffAt_invFun (q : E3) : ContDiffAt ℝ ∞ (Function.invFun ψ) (ψ q) := by
  have hf := isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1 q
  refine contMDiffAt_iff_contDiffAt.1 (hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_)
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  have h2 : ψ (hf.localInverse y) = y := hf.localInverse_right_inv hy
  calc Function.invFun ψ y = Function.invFun ψ (ψ (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := Function.leftInverse_invFun hinj _

/-- Near the image of the axis a bending map is given by the thickened strip and the
coordinates. -/
theorem eventually_bend_eq (t : ℝ) : ∀ᶠ p in 𝓝 (ψ !₂[t, 0, 0]), ∀ S, IsFlat S →
    bend ψ S p = ψ (thick S (Function.invFun ψ p)) := by
  have hc := (contDiffAt_invFun hψ hinj !₂[t, 0, 0]).continuousAt
  have hr : range ψ ∈ 𝓝 (ψ !₂[t, 0, 0]) :=
    (isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1).isOpenMap.isOpen_range.mem_nhds (mem_range_self _)
  have he := eventually_bend_on hinj t
  rw [← Function.leftInverse_invFun hinj !₂[t, 0, 0]] at he
  filter_upwards [hc.eventually he, hr] with p hp hp' S hS
  rw [← hp S hS, Function.invFun_eq hp']

/-- A smooth family of strips bends a strand smoothly. -/
theorem contDiffAt_bend {S : ℝ → ℝ × ℝ → E3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) (hf : ∀ u, IsFlat (S u)) (u t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E3 => bend ψ (S p.1) p.2) (u, ψ !₂[t, 0, 0]) := by
  have hi : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => (p.1, Function.invFun ψ p.2)) (u, ψ !₂[t, 0, 0]) :=
    contDiffAt_fst.prodMk (ContDiffAt.comp (f := fun p : ℝ × E3 => p.2) (u, ψ !₂[t, 0, 0])
      (contDiffAt_invFun hψ hinj !₂[t, 0, 0]) contDiffAt_snd)
  have h1 := ((contDiff_thick hS).contDiffAt).comp (u, ψ !₂[t, 0, 0]) hi
  have h2 := (hψ.1.contDiff.contDiffAt).comp (u, ψ !₂[t, 0, 0]) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (eventually_bend_eq hψ hinj t)] with p hp
    using hp _ (hf _)

/-- A bending map is differentiable on the image of the axis. -/
theorem differentiableAt_bend {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (hf : IsFlat S) (t : ℝ) :
    DifferentiableAt ℝ (bend ψ S) (ψ !₂[t, 0, 0]) := by
  have h := contDiffAt_bend hψ hinj (S := fun _ => S) (hS.comp contDiff_snd) (fun _ => hf) 0 t
  have h' : ContDiffAt ℝ ∞ (fun p : E3 => ((0 : ℝ), p)) (ψ !₂[t, 0, 0]) :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h.comp (ψ !₂[t, 0, 0]) h').differentiableAt (by simp)

/-- The differential of a bending map on the image of the axis. -/
theorem fderiv_bend {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (hf : IsFlat S) (t : ℝ) (w : E3) :
    fderiv ℝ (bend ψ S) (ψ !₂[t, 0, 0]) (fderiv ℝ ψ !₂[t, 0, 0] w) =
      fderiv ℝ ψ (S (t, 0)) (fderiv ℝ (thick S) !₂[t, 0, 0] w) := by
  have hψd : Differentiable ℝ ψ := hψ.1.contDiff.differentiable (by simp)
  have h1 := (differentiableAt_bend hψ hinj hS hf t).hasFDerivAt.comp !₂[t, 0, 0]
    (hψd _).hasFDerivAt
  have h2 := (hψd (thick S !₂[t, 0, 0])).hasFDerivAt.comp !₂[t, 0, 0]
    ((contDiff_thick_const hS).differentiable (by simp) _).hasFDerivAt
  have he : bend ψ S ∘ ψ =ᶠ[𝓝 !₂[t, 0, 0]] ψ ∘ thick S := by
    filter_upwards [eventually_bend_on hinj t] with q hq using hq S hf
  have h3 := congrArg (fun A : E3 →L[ℝ] E3 => A w) (h1.unique (h2.congr_of_eventuallyEq he))
  rw [thick_axis] at h3
  exact h3

end Smooth

end Homfly.SmallCircle
