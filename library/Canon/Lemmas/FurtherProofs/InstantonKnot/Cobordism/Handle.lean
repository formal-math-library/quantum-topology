/-
The two ends of a two-handle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The two ends of a two-handle

The handle is the product of two planes.  Off each of the two axes it is the line times a solid
torus.  The two solid tori are glued by a turn of order three of the torus, as in a triangle of
surgeries, and the two times are equal far from the cores.

## Main definitions

* `FurtherProofs.InstantonKnot.turn`: a punctured solid torus as a punctured solid torus about
  the next core.
* `FurtherProofs.InstantonKnot.lag`: the difference of the times.
* `FurtherProofs.InstantonKnot.incoming`, `FurtherProofs.InstantonKnot.outgoing`: the two ends.

## Main results

* `FurtherProofs.InstantonKnot.turn_turn_turn`: the order of the turn.
* `FurtherProofs.InstantonKnot.turn_incoming`, `FurtherProofs.InstantonKnot.incoming_fst`: the
  passage from one end to the other.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function which is zero near `0` and the logarithm beyond `1`. -/
def bend (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1) * Real.log r

theorem bend_of_le {r : ℝ} (hr : r ≤ 1 / 2) : bend r = 0 := by
  rw [bend, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem bend_of_one_le {r : ℝ} (hr : 1 ≤ r) : bend r = Real.log r := by
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem neg_log_two_le_bend (r : ℝ) : -Real.log 2 ≤ bend r := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt r (1 / 2) with h | h
  · rw [bend_of_le h]
    linarith
  · have h3 : -Real.log 2 ≤ Real.log r := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    have h0 := Real.smoothTransition.nonneg (2 * r - 1)
    have h1 := Real.smoothTransition.le_one (2 * r - 1)
    rw [bend]
    nlinarith

theorem bend_nonpos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : bend r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (Real.log_nonpos hr hr')

theorem contDiff_bend : ContDiff ℝ ∞ fun w : ℂ => bend ‖w‖ := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_half_pos] with v hv
    exact bend_of_le (by simpa using (mem_ball_zero_iff.1 hv).le)
  · have h : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
    exact (Real.smoothTransition.contDiffAt.comp w ((contDiffAt_const.mul h).sub
      contDiffAt_const)).mul (h.log (norm_ne_zero_iff.2 hw))

/-- The difference of the times at the two ends of a handle. -/
def lag (r : ℝ) : ℝ := bend r - Real.log r

theorem lag_of_one_le {r : ℝ} (hr : 1 ≤ r) : lag r = 0 := by
  rw [lag, bend_of_one_le hr, sub_self]

theorem lag_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lag r := by
  rcases le_total 1 r with h | h
  · rw [lag_of_one_le h]
  · have h1 := Real.log_nonpos hr h
    have h2 := Real.smoothTransition.le_one (2 * r - 1)
    rw [lag, bend]
    nlinarith

/-- A punctured solid torus as a punctured solid torus about the next core. -/
def turn (q : Circle × ℂ) : Circle × ℂ := ((direction q.2)⁻¹, q.1 * conj q.2)

theorem norm_turn (q : Circle × ℂ) : ‖(turn q).2‖ = ‖q.2‖ := by
  simp [turn, Circle.norm_coe]

theorem turn_real_mul {r : ℝ} (hr : 0 < r) (a b : Circle) :
    turn (a, r * b) = (b⁻¹, (r : ℂ) * (a * b⁻¹ : Circle)) := by
  refine Prod.ext (by rw [turn, direction_real_mul hr]) ?_
  show (a : ℂ) * conj ((r : ℂ) * b) = r * (a * b⁻¹ : Circle)
  rw [map_mul, Complex.conj_ofReal, Circle.coe_mul, Circle.coe_inv_eq_conj]
  ring

/-- **The turn has order three.** -/
theorem turn_turn_turn {q : Circle × ℂ} (hq : q.2 ≠ 0) : turn (turn (turn q)) = q := by
  obtain ⟨a, w⟩ := q
  have h := norm_pos_iff.2 hq
  conv_lhs => rw [← norm_mul_direction w]
  rw [turn_real_mul h, turn_real_mul h, turn_real_mul h]
  refine Prod.ext (by simp) ?_
  conv_rhs => rw [← norm_mul_direction w]
  simp

theorem injOn_turn : InjOn turn {q | q.2 ≠ 0} := fun q hq q' hq' h => by
  rw [← turn_turn_turn hq, h, turn_turn_turn hq']

theorem turn_snd_ne_zero_iff {q : Circle × ℂ} : (turn q).2 ≠ 0 ↔ q.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_turn, norm_ne_zero_iff]

/-- The solid torus with its parallels turned once about the core. -/
def spin : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (Circle × ℂ) ∞ where
  toFun q := (q.1, (q.1 : ℂ) * q.2)
  invFun q := (q.1, conj (q.1 : ℂ) * q.2)
  left_inv q := Prod.ext rfl (by simp [← mul_assoc, Complex.conj_mul', Circle.norm_coe])
  right_inv q := Prod.ext rfl (by simp [← mul_assoc, Complex.mul_conj', Circle.norm_coe])
  contMDiff_toFun := by
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => p.1 * p.2 := contDiff_mul.contMDiff
    exact contMDiff_fst.prodMk
      (h.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd))
  contMDiff_invFun := by
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => conj p.1 * p.2 :=
      ((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd).contMDiff
    exact contMDiff_fst.prodMk
      (h.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd))

theorem spin_symm_turn (q : Circle × ℂ) :
    spin.symm (turn q) = ((direction q.2)⁻¹, (‖q.2‖ : ℂ) * q.1) := by
  refine Prod.ext rfl ?_
  show conj (((direction q.2)⁻¹ : Circle) : ℂ) * (q.1 * conj q.2) = (‖q.2‖ : ℂ) * q.1
  have h : conj q.2 = ‖q.2‖ * conj (direction q.2 : ℂ) := by
    conv_lhs => rw [← norm_mul_direction q.2, map_mul, Complex.conj_ofReal]
  have h' : (direction q.2 : ℂ) * conj (direction q.2 : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
  rw [Circle.coe_inv_eq_conj, Complex.conj_conj, h]
  linear_combination (q.1 : ℂ) * ‖q.2‖ * h'

/-- The passage from a solid torus glued in with turned parallels to the next but one. -/
def cross : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (Circle × ℂ) ∞ where
  toFun q := (q.1⁻¹, (q.1 : ℂ) * conj q.2)
  invFun q := (q.1⁻¹, conj ((q.1 : ℂ) * q.2))
  left_inv q := Prod.ext (inv_inv _) (by simp)
  right_inv q := Prod.ext (inv_inv _) (by simp)
  contMDiff_toFun := by
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => p.1 * conj p.2 :=
      (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)).contMDiff
    exact ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk
      (h.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd))
  contMDiff_invFun := by
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => conj (p.1 * p.2) :=
      (Complex.conjCLE.contDiff.comp (contDiff_fst.mul contDiff_snd)).contMDiff
    exact ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk
      (h.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd))

theorem cross_turn {q : Circle × ℂ} (hq : q.2 ≠ 0) : cross (turn q) = turn (turn (spin q)) := by
  obtain ⟨a, w⟩ := q
  have h := norm_pos_iff.2 hq
  set c := direction w
  have h1 : (a, w) = (a, (‖w‖ : ℂ) * c) := Prod.ext rfl (norm_mul_direction w).symm
  have h2 : spin (a, (‖w‖ : ℂ) * c) = (a, (‖w‖ : ℂ) * (a * c : Circle)) :=
    Prod.ext rfl (by rw [Circle.coe_mul]; exact mul_left_comm _ _ _)
  rw [h1, h2, turn_real_mul h, turn_real_mul h, turn_real_mul h]
  refine Prod.ext (congrArg (·⁻¹) (by simp) : (c⁻¹)⁻¹ = (a * (a * c)⁻¹)⁻¹) ?_
  show ((c⁻¹ : Circle) : ℂ) * conj ((‖w‖ : ℂ) * (a * c⁻¹ : Circle)) = _
  rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, mul_left_comm, ← Circle.coe_mul]
  simp

variable {d : ℝ} (hd : 0 < d)

private theorem mul_conj_mul_conj (a : Circle) (w : ℂ) :
    (a : ℂ) * conj ((a : ℂ) * conj w) = w := by
  rw [map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj, Circle.normSq_coe,
    Complex.ofReal_one, one_mul]

private theorem contMDiff_mul_conj : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun q : ℝ × (Circle × ℂ) => (q.2.1, (q.2.1 : ℂ) * conj q.2.2) := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × ℂ => p.1 * conj p.2 :=
    (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)).contMDiff
  exact (contMDiff_fst.comp contMDiff_snd).prodMk (h1.comp
    ((contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      (contMDiff_snd.comp contMDiff_snd)))

include hd in
/-- The line times a solid torus, with the time turned round and scaled. -/
def tilt : Diffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    (ℝ × (Circle × ℂ)) (ℝ × (Circle × ℂ)) ∞ where
  toFun q := (d * (bend ‖q.2.2‖ - q.1), (q.2.1, q.2.1 * conj q.2.2))
  invFun q := (bend ‖q.2.2‖ - d⁻¹ * q.1, (q.2.1, q.2.1 * conj q.2.2))
  left_inv q := Prod.ext (by simp [hd.ne', Circle.norm_coe])
    (Prod.ext rfl (mul_conj_mul_conj q.2.1 q.2.2))
  right_inv q := Prod.ext (by simp [hd.ne', Circle.norm_coe])
    (Prod.ext rfl (mul_conj_mul_conj q.2.1 q.2.2))
  contMDiff_toFun := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => d * (bend ‖x.2‖ - x.1) :=
      contDiff_const.mul ((contDiff_bend.comp contDiff_snd).sub contDiff_fst)
    exact (h1.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk contMDiff_mul_conj
  contMDiff_invFun := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => bend ‖x.2‖ - d⁻¹ * x.1 :=
      (contDiff_bend.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
    exact (h1.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk contMDiff_mul_conj

/-- The handle off the plane `u = 0`: the line times a solid torus, along which it is attached. -/
def incoming : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (ℂ × ℂ)
    (ℝ × (Circle × ℂ)) ∞ :=
  ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.toPartialDiffeomorph.trans polar).trans
    (tilt hd).toPartialDiffeomorph

theorem incoming_source : (incoming hd).source = {p | p.2 ≠ 0} :=
  Set.ext fun _ => ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial⟩⟩

theorem incoming_target : (incoming hd).target = univ :=
  eq_univ_of_forall fun _ => ⟨trivial, trivial, trivial⟩

theorem incoming_symm (x : ℝ × (Circle × ℂ)) : ((incoming hd).symm x).2 ≠ 0 ∧
    incoming hd ((incoming hd).symm x) = x := by
  have h : x ∈ (incoming hd).target := incoming_target hd ▸ mem_univ x
  exact ⟨(incoming_source hd ▸ (incoming hd).map_target h :), (incoming hd).right_inv h⟩

theorem incoming_apply (p : ℂ × ℂ) : incoming hd p =
    (d * (bend ‖p.2 * p.1‖ - Real.log ‖p.2‖), (direction p.2, direction p.2 * conj (p.2 * p.1))) :=
  rfl

/-- Near the plane `u = 0` the incoming time is large. -/
theorem le_incoming_fst (p : ℂ × ℂ) :
    d * (-Real.log 2 - Real.log ‖p.2‖) ≤ (incoming hd p).1 :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right (neg_log_two_le_bend _) _) hd.le

theorem norm_incoming (p : ℂ × ℂ) : ‖(incoming hd p).2.2‖ = ‖p.2 * p.1‖ := by
  rw [incoming_apply]
  simp [Circle.norm_coe]

/-- At large times the solid torus is near the plane `u = 0`. -/
theorem norm_le_of_le_incoming_fst {p : ℂ × ℂ} {c : ℝ} (hp : p.2 ≠ 0)
    (hp' : ‖(incoming hd p).2.2‖ ≤ 1) (hc : c ≤ (incoming hd p).1) :
    ‖p.2‖ ≤ Real.exp (-(c / d)) := by
  rw [norm_incoming] at hp'
  have h1 : c / d ≤ bend ‖p.2 * p.1‖ - Real.log ‖p.2‖ := (div_le_iff₀' hd).2 hc
  have h2 := bend_nonpos (norm_nonneg _) hp'
  exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hp)).1 (by linarith)

/-- The line times a solid torus, with the time scaled. -/
def stretch : Diffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    (ℝ × (Circle × ℂ)) (ℝ × (Circle × ℂ)) ∞ where
  toFun q := (d * q.1, q.2)
  invFun q := (d⁻¹ * q.1, q.2)
  left_inv q := Prod.ext (by simp [hd.ne']) rfl
  right_inv q := Prod.ext (by simp [hd.ne']) rfl
  contMDiff_toFun := ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd
  contMDiff_invFun := ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd

/-- The handle off the plane `z = 0`: the line times a solid torus, the new end. -/
def outgoing : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (ℂ × ℂ)
    (ℝ × (Circle × ℂ)) ∞ :=
  polar.trans (stretch hd).toPartialDiffeomorph

theorem outgoing_source : (outgoing hd).source = {p | p.1 ≠ 0} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem outgoing_target : (outgoing hd).target = univ :=
  eq_univ_of_forall fun _ => ⟨trivial, trivial⟩

theorem outgoing_symm (x : ℝ × (Circle × ℂ)) : ((outgoing hd).symm x).1 ≠ 0 ∧
    outgoing hd ((outgoing hd).symm x) = x := by
  have h : x ∈ (outgoing hd).target := outgoing_target hd ▸ mem_univ x
  exact ⟨(outgoing_source hd ▸ (outgoing hd).map_target h :), (outgoing hd).right_inv h⟩

theorem outgoing_apply (p : ℂ × ℂ) : outgoing hd p =
    (d * Real.log ‖p.1‖, (direction p.1, p.1 * p.2)) := rfl

/-- **The passage from one end of the handle to the other, on the tori.** -/
theorem turn_incoming {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    turn (incoming hd p).2 = (outgoing hd p).2 := by
  have h3 : (direction p.2 : ℂ) * conj (p.2 * p.1) =
      ((‖p.1‖ * ‖p.2‖ : ℝ) : ℂ) * ((direction p.1)⁻¹ : Circle) := by
    have h (z : ℂ) : conj z = ‖z‖ * ((direction z)⁻¹ : Circle) := by
      conv_lhs => rw [← norm_mul_direction z, map_mul, Complex.conj_ofReal,
        ← Circle.coe_inv_eq_conj]
    rw [map_mul, h, h, Circle.coe_inv, Complex.ofReal_mul]
    field_simp [Circle.coe_ne_zero]
  rw [incoming_apply, outgoing_apply]
  show turn (direction p.2, (direction p.2 : ℂ) * conj (p.2 * p.1)) = (direction p.1, p.1 * p.2)
  rw [h3, turn_real_mul (mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)), inv_inv]
  refine Prod.ext rfl ?_
  conv_rhs => rw [← norm_mul_direction p.1, ← norm_mul_direction p.2]
  push_cast
  ring

/-- **The passage from one end of the handle to the other, in time.** -/
theorem incoming_fst {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    (incoming hd p).1 = (outgoing hd p).1 + d * lag ‖(outgoing hd p).2.2‖ := by
  rw [incoming_apply, outgoing_apply, lag]
  simp only [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2)]
  rw [mul_comm ‖p.2‖]
  ring

/-- **The same passage for a given point of the new end.** -/
theorem incoming_outgoing_symm (t : ℝ) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    ((outgoing hd).symm (t, turn q)).2 ≠ 0 ∧
      incoming hd ((outgoing hd).symm (t, turn q)) = (t + d * lag ‖q.2‖, q) := by
  obtain ⟨h2, h1⟩ := outgoing_symm hd (t, turn q)
  set p := (outgoing hd).symm (t, turn q)
  have h3 : p.2 ≠ 0 := fun h => turn_snd_ne_zero_iff.2 hq (by
    rw [← congrArg (fun x => x.2.2) h1, outgoing_apply, h, mul_zero])
  have h4 := turn_incoming hd h2 h3
  rw [h1] at h4
  refine ⟨h3, Prod.ext ?_ (injOn_turn ?_ hq h4)⟩
  · rw [incoming_fst hd h2 h3, h1, norm_turn]
  · exact turn_snd_ne_zero_iff.1 (h4 ▸ turn_snd_ne_zero_iff.2 hq)

end FurtherProofs.InstantonKnot
