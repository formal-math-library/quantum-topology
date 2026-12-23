/-
A motion of the disc that exchanges the arcs of two nested born annuli.
-/
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Exchanging nested arcs

The arcs of the annuli born from `k` and from `addPair k i` copies are nested in the upper half
disc.  In polar coordinates, angle counted in half turns, both are graphs over `[0, 1]`.  They are
exchanged by first shortening both towards the middle and moving them apart in the angle, then
changing their levels, and then undoing the first step.  The levels are kept inside the band
between the arcs, so the motion stays off the old strands, and the velocities at the middles keep
a negative real part.  Isotopy extension for germs makes it a supported family of the disc.

## Main definitions and results

* `Lasagna.oldPlaces k i`: the places of the old strands of a component.
* `Lasagna.bornArc_ne_point`, `Lasagna.bornArc_ne_outer`: the arcs.
* `Lasagna.exists_arcExchange`: the motion.
-/

open scoped ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The point of modulus `R` at `t` half turns. -/
private def polar (R t : ℝ) : ℂ := (R : ℂ) * Complex.exp ((Real.pi * t : ℝ) * Complex.I)

/-- The half turns of a point, read off the plane slit along the lower imaginary axis. -/
private def upperTime (z : ℂ) : ℝ := 1 / 2 + (-Complex.I * z).arg / Real.pi

/-- The plane slit along the lower imaginary axis. -/
private def slitDown : Set ℂ := (fun z => -Complex.I * z) ⁻¹' Complex.slitPlane

private theorem isOpen_slitDown : IsOpen slitDown :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)

private theorem polar_spec {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    polar R t ∈ slitDown ∧ upperTime (polar R t) = t ∧ ‖polar R t‖ = R := by
  have e : -Complex.I * polar R t =
      (R : ℂ) * Complex.exp ((Real.pi * (t - 1 / 2) : ℝ) * Complex.I) := by
    have h : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    calc -Complex.I * polar R t =
          (R : ℂ) * (Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
            Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I))) := by rw [h, polar]; ring
      _ = _ := by rw [← Complex.exp_add]; push_cast; ring_nf
  have harg : (-Complex.I * polar R t).arg = Real.pi * (t - 1 / 2) := by
    rw [e, Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [slitDown, mem_preimage, Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [harg] at h
      nlinarith [ht.2, Real.pi_pos]
    · have := congrArg norm h
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real] at this
      simp [hR.ne'] at this
  · rw [upperTime, harg, mul_div_cancel_left₀ _ Real.pi_pos.ne', add_sub_cancel]
  · rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg hR.le]

private theorem polar_upperTime (z : ℂ) : polar ‖z‖ (upperTime z) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * z)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
  have hπ : Real.pi * upperTime z = Real.pi / 2 + (-Complex.I * z).arg := by
    rw [upperTime, mul_add, mul_div_cancel₀ _ Real.pi_pos.ne']
    ring
  rw [polar, hπ]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
    show (‖z‖ : ℂ) * (Complex.I * Complex.exp ((-Complex.I * z).arg * Complex.I)) =
      Complex.I * ((‖z‖ : ℂ) * Complex.exp ((-Complex.I * z).arg * Complex.I)) by ring, h,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private theorem ne_zero_of_mem_slitDown {z : ℂ} (hz : z ∈ slitDown) : z ≠ 0 := fun h =>
  Complex.slitPlane_ne_zero hz (by simp [h])

private theorem contDiffAt_upperTime {z : ℂ} (hz : z ∈ slitDown) :
    ContDiffAt ℝ ∞ upperTime z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.imCLM (Complex.log (-Complex.I * w))) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z
        (contDiff_const.mul contDiff_id).contDiffAt)
  refine ((contDiffAt_const (c := (1 / 2 : ℝ))).add (h.div_const Real.pi)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  simp only [upperTime, Complex.imCLM_apply, Complex.log_im]

private theorem contDiff_polar : ContDiff ℝ ∞ fun q : ℝ × ℝ => polar q.1 q.2 :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp

/-- The angle squeezed by `l` about the quarter turn and turned by `d`, with the modulus moved by
`κ`. -/
private def turn (d l : ℝ) (κ : ℝ → ℝ) (z : ℂ) : ℂ :=
  polar (‖z‖ + κ (upperTime z)) (1 / 2 + d + l * (upperTime z - 1 / 2))

private theorem turn_turn {d l : ℝ} (hl : l ≠ 0) {κ : ℝ → ℝ} {z : ℂ}
    (hR : 0 < ‖z‖ + κ (upperTime z))
    (ht : 1 / 2 + d + l * (upperTime z - 1 / 2) ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    turn (-d / l) (1 / l) (fun t => -κ (1 / 2 + (t - 1 / 2 - d) / l)) (turn d l κ z) = z := by
  obtain ⟨-, h1, h2⟩ := polar_spec hR ht
  conv_rhs => rw [← polar_upperTime z]
  unfold turn
  rw [h1, h2]
  dsimp only
  rw [show 1 / 2 + d + l * (upperTime z - 1 / 2) - 1 / 2 - d = l * (upperTime z - 1 / 2) by ring,
    mul_div_cancel_left₀ _ hl, add_sub_cancel, add_neg_cancel_right]
  congr 1
  field_simp
  ring

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The modulus of the arc of the inner annulus at `t` half turns. -/
private def innerLevel (t : ℝ) : ℝ := (1 - t) * copyRadius (k.1 i) + t * copyRadius (k.2 i)

/-- The moduli between the two arcs: `0` the inner one, `1` the outer one. -/
private def level (c t : ℝ) : ℝ :=
  (1 - c) * innerLevel k i t + c * innerLevel (addPair k i) i t

private theorem bornArc_eq_polar (t : ℝ) : bornArc k i t = polar (innerLevel k i t) t := rfl

private theorem level_zero (t : ℝ) : level k i 0 t = innerLevel k i t := by simp [level]

private theorem level_one (t : ℝ) : level k i 1 t = innerLevel (addPair k i) i t := by
  simp [level]

private theorem copyRadius_mem (j : ℕ) : copyRadius j ∈ Ico (1 / 2 : ℝ) 1 := by
  constructor <;> unfold copyRadius
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · rw [div_lt_one (by positivity)]
    linarith

private theorem copyRadius_strictMono : StrictMono copyRadius := fun a b h => by
  have h' : (a : ℝ) < b := by exact_mod_cast h
  unfold copyRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem addPair_self : (addPair k i).1 i = k.1 i + 1 ∧ (addPair k i).2 i = k.2 i + 1 := by
  constructor <;> simp [addPair]

private theorem innerLevel_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    innerLevel k i t < innerLevel (addPair k i) i t := by
  have h1 := copyRadius_strictMono (Nat.lt_succ_self (k.1 i))
  have h2 := copyRadius_strictMono (Nat.lt_succ_self (k.2 i))
  rw [innerLevel, innerLevel, (addPair_self k i).1, (addPair_self k i).2]
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simpa using h1
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by linarith [ht.2]))
      (mul_lt_mul_of_pos_left h2 h0)

private theorem innerLevel_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    innerLevel k i t ∈ Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨a1, a2⟩ := copyRadius_mem (k.1 i)
  obtain ⟨b1, b2⟩ := copyRadius_mem (k.2 i)
  exact (convex_Ico (1 / 2 : ℝ) 1) ⟨a1, a2⟩ ⟨b1, b2⟩ (by linarith [ht.2]) ht.1 (by ring)

private theorem level_mem {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    level k i c t ∈ Ico (1 / 2 : ℝ) 1 ∧ innerLevel k i t ≤ level k i c t := by
  refine ⟨(convex_Ico (1 / 2 : ℝ) 1) (innerLevel_mem k i ht) (innerLevel_mem _ i ht)
    (by linarith [hc.2]) hc.1 (by ring), ?_⟩
  have := mul_nonneg hc.1 (sub_nonneg.2 (innerLevel_lt k i ht).le)
  rw [level]
  linarith

private theorem level_injective {c c' t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : level k i c t = level k i c' t) : c = c' := by
  have h' : (c - c') * (innerLevel (addPair k i) i t - innerLevel k i t) = 0 := by
    rw [level, level] at h
    linarith
  rcases mul_eq_zero.1 h' with e | e
  · linarith
  · linarith [innerLevel_lt k i ht]

private theorem abs_deriv_level_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ l, HasDerivAt (level k i c) l t ∧ |l| ≤ 1 / 2 := by
  have hd : ∀ j : (Fin m → ℕ) × (Fin m → ℕ), HasDerivAt (innerLevel j i)
      (copyRadius (j.2 i) - copyRadius (j.1 i)) t := fun j => by
    have h := (((hasDerivAt_id t).const_sub 1).mul_const (copyRadius (j.1 i))).add
      ((hasDerivAt_id t).mul_const (copyRadius (j.2 i)))
    exact h.congr_deriv (by ring)
  have hb : ∀ j : (Fin m → ℕ) × (Fin m → ℕ),
      copyRadius (j.2 i) - copyRadius (j.1 i) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun j => by
    constructor <;> linarith [(copyRadius_mem (j.1 i)).1, (copyRadius_mem (j.1 i)).2,
      (copyRadius_mem (j.2 i)).1, (copyRadius_mem (j.2 i)).2]
  exact ⟨_, ((hd k).const_mul (1 - c)).add ((hd (addPair k i)).const_mul c),
    abs_le.2 ((convex_Icc _ _) (hb k) (hb (addPair k i)) (by linarith [hc.2]) hc.1 (by ring))⟩

/-- A bump of the time: `1` over the middle third, `0` at both ends. -/
private def bump (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s) * Real.smoothTransition (3 - 3 * s)

/-- The change of the levels, over the middle third of the time. -/
private def change (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1)

/-- The turn of the arc of level `e`. -/
private def moveAngle (e s : ℝ) : ℝ := (1 - 2 * e) * (bump s / 8)

/-- The factor by which both arcs are shortened. -/
private def squeeze (s : ℝ) : ℝ := 1 - 7 / 8 * bump s

/-- The level at the time `s` of the arc that starts at level `e`. -/
private def levelAt (e s : ℝ) : ℝ := e + (1 - 2 * e) * change s

/-- The half turns at the time `s` of the point `t` of the arc that starts at level `e`. -/
private def moveTime (e s t : ℝ) : ℝ := 1 / 2 + moveAngle e s + squeeze s * (t - 1 / 2)

/-- The motion near the arc of level `e`. -/
private def move (e s : ℝ) (z : ℂ) : ℂ :=
  turn (moveAngle e s) (squeeze s)
    (fun t => level k i (levelAt e s) (moveTime e s t) - level k i e t) z

private theorem bump_mem (s : ℝ) : bump s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem squeeze_pos (s : ℝ) : 0 < squeeze s := by
  rw [squeeze]
  linarith [(bump_mem s).2]

private theorem levelAt_mem {e : ℝ} (he : e = 0 ∨ e = 1) (s : ℝ) :
    levelAt e s ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ change s := Real.smoothTransition.nonneg _
  have h1 : change s ≤ 1 := Real.smoothTransition.le_one _
  rcases he with rfl | rfl <;> rw [levelAt] <;> constructor <;> linarith

private theorem moveTime_mem {e : ℝ} (he : e = 0 ∨ e = 1) (s : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : moveTime e s t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := bump_mem s
  rcases he with rfl | rfl <;> simp only [moveTime, moveAngle, squeeze] <;>
    constructor <;> nlinarith [ht.1, ht.2, mul_nonneg h0 ht.1,
      mul_nonneg h0 (sub_nonneg.2 ht.2)]

private theorem contDiff_times (e : ℝ) : ContDiff ℝ ∞ (moveAngle e) ∧ ContDiff ℝ ∞ squeeze ∧
    ContDiff ℝ ∞ (levelAt e) := by
  have hb : ContDiff ℝ ∞ bump :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  exact ⟨contDiff_const.mul (hb.div_const _), contDiff_const.sub (contDiff_const.mul hb),
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))⟩

private theorem contDiffAt_move (e : ℝ) {z : ℂ} (hz : z ∈ slitDown) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => move k i e q.1 q.2) (s, z) := by
  obtain ⟨h1, h2, h3⟩ := contDiff_times e
  have hin : ∀ j : (Fin m → ℕ) × (Fin m → ℕ), ContDiff ℝ ∞ (innerLevel j i) := fun j =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hlev : ContDiff ℝ ∞ fun q : ℝ × ℝ => level k i q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul ((hin k).comp contDiff_snd)).add
      (contDiff_fst.mul ((hin (addPair k i)).comp contDiff_snd))
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => upperTime q.2) (s, z) :=
    ContDiffAt.comp (g := upperTime) (s, z) (contDiffAt_upperTime hz) contDiffAt_snd
  have hT : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => moveTime e q.1 (upperTime q.2)) (s, z) :=
    (contDiffAt_const.add (h1.contDiffAt.comp (s, z) contDiffAt_fst)).add
      ((h2.contDiffAt.comp (s, z) contDiffAt_fst).mul (ht.sub contDiffAt_const))
  exact contDiff_polar.contDiffAt.comp (s, z)
    ((((contDiffAt_norm ℝ (ne_zero_of_mem_slitDown hz)).comp (s, z) contDiffAt_snd).add
      ((hlev.contDiffAt.comp (s, z) ((h3.contDiffAt.comp (s, z) contDiffAt_fst).prodMk hT)).sub
        (hlev.contDiffAt.comp (s, z) (contDiffAt_const.prodMk ht)))).prodMk hT)

/-- The motion on the arc: the level and the half turns. -/
private theorem move_level {e : ℝ} (he : e = 0 ∨ e = 1) (s : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    move k i e s (polar (level k i e t) t) =
      polar (level k i (levelAt e s) (moveTime e s t)) (moveTime e s t) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  obtain ⟨-, h1, h2⟩ := polar_spec (R := level k i e t) (t := t)
    (by linarith [(level_mem k i he' ht).1.1]) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [move, turn, h1, h2, moveTime]
  congr 1
  ring

private theorem bijective_fderiv_move {e : ℝ} (he : e = 0 ∨ e = 1) (s : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Bijective (fderiv ℝ (move k i e s) (polar (level k i e t) t)) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  set z := polar (level k i e t) t
  obtain ⟨hz, hzt, hzn⟩ := polar_spec (R := level k i e t) (t := t)
    (by linarith [(level_mem k i he' ht).1.1]) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set κ : ℝ → ℝ := fun t => level k i (levelAt e s) (moveTime e s t) - level k i e t
  have hsl := squeeze_pos s
  have hT := moveTime_mem he s ht
  set J : ℂ → ℂ := turn (-moveAngle e s / squeeze s) (1 / squeeze s)
    fun t => -κ (1 / 2 + (t - 1 / 2 - moveAngle e s) / squeeze s)
  obtain ⟨hz', hz't, hz'n⟩ := polar_spec (R := level k i (levelAt e s) (moveTime e s t))
    (t := moveTime e s t) (by linarith [(level_mem k i (levelAt_mem he s) hT).1.1])
    ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have hm : DifferentiableAt ℝ (move k i e s) z :=
    (ContDiffAt.comp (g := fun q : ℝ × ℂ => move k i e q.1 q.2) z (contDiffAt_move k i e hz s)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hκ : ContDiff ℝ ∞ κ := by
    unfold κ level innerLevel moveTime
    fun_prop
  have hJ : DifferentiableAt ℝ J (move k i e s z) := by
    rw [move_level k i he s ht]
    have hu := contDiffAt_upperTime hz'
    refine (contDiff_polar.contDiffAt.comp _ (((contDiffAt_norm ℝ
      (ne_zero_of_mem_slitDown hz')).add ?_).prodMk
      (contDiffAt_const.add (contDiffAt_const.mul (hu.sub contDiffAt_const))))).differentiableAt
      (by simp)
    exact (hκ.contDiffAt.comp _ (contDiffAt_const.add
      (((hu.sub contDiffAt_const).sub contDiffAt_const).div_const _))).neg
  have hev : J ∘ move k i e s =ᶠ[𝓝 z] id := by
    have hu := (contDiffAt_upperTime hz).continuousAt
    have h1 : ∀ᶠ y in 𝓝 z, 0 < ‖y‖ + κ (upperTime y) := by
      refine (continuous_norm.continuousAt.add
        (hκ.continuous.continuousAt.comp hu)).eventually_mem (Ioi_mem_nhds ?_)
      show 0 < ‖z‖ + κ (upperTime z)
      simp only [z, κ, hzt, hzn, add_sub_cancel]
      linarith [(level_mem k i (levelAt_mem he s) hT).1.1]
    have h2 : ∀ᶠ y in 𝓝 z, 1 / 2 + moveAngle e s + squeeze s * (upperTime y - 1 / 2) ∈
        Ioo (-(1 / 2) : ℝ) (3 / 2) := by
      refine (continuousAt_const.add (continuousAt_const.mul
        (hu.sub continuousAt_const))).eventually_mem (isOpen_Ioo.mem_nhds ?_)
      show 1 / 2 + moveAngle e s + squeeze s * (upperTime (polar (level k i e t) t) - 1 / 2) ∈ _
      rw [hzt, ← moveTime]
      exact ⟨by linarith [hT.1], by linarith [hT.2]⟩
    filter_upwards [h1, h2] with y hy hy'
    exact turn_turn hsl.ne' hy hy'
  have key := (hJ.hasFDerivAt.comp z hm.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hid := key.unique (hasFDerivAt_id z)
  have hinj : Function.Injective (fderiv ℝ (move k i e s) z : ℂ →ₗ[ℝ] ℂ) := fun u v huv => by
    have hu := DFunLike.congr_fun hid u
    have hv := DFunLike.congr_fun hid v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id] at hu hv
    rw [← hu, ← hv]
    exact congrArg _ huv
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The real part of the velocity in the middle stays negative. -/
private theorem deriv_middle_re {e : ℝ} (he : e = 0 ∨ e = 1) (s : ℝ) :
    (fderiv ℝ (move k i e s) (polar (level k i e (1 / 2)) (1 / 2))
      (deriv (fun t => polar (level k i e t) t) (1 / 2))).re < 0 := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hz, -, -⟩ := polar_spec (R := level k i e (1 / 2)) (t := 1 / 2)
    (by linarith [(level_mem k i he' hh).1.1]) ⟨by norm_num, by norm_num⟩
  have harc : DifferentiableAt ℝ (fun t => polar (level k i e t) t) (1 / 2) := by
    obtain ⟨l, hl, -⟩ := abs_deriv_level_le k i he' (1 / 2 : ℝ)
    exact ((contDiff_polar.differentiable (by simp)) (level k i e (1 / 2), 1 / 2)).comp
      (1 / 2 : ℝ) (f := fun t => (level k i e t, t))
      (hl.differentiableAt.prodMk differentiableAt_id)
  have hm : DifferentiableAt ℝ (move k i e s) (polar (level k i e (1 / 2)) (1 / 2)) :=
    (ContDiffAt.comp (g := fun q : ℝ × ℂ => move k i e q.1 q.2) _ (contDiffAt_move k i e hz s)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hcomp := hm.hasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) harc.hasDerivAt rfl
  set c := levelAt e s
  obtain ⟨l, hl, hl'⟩ := abs_deriv_level_le k i (levelAt_mem he s) (moveTime e s (1 / 2))
  have hT : HasDerivAt (moveTime e s) (squeeze s) (1 / 2) := by
    have h := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul (squeeze s)).const_add
      (1 / 2 + moveAngle e s)
    rw [mul_one] at h
    exact h
  have hre : HasDerivAt
      (fun t => level k i c (moveTime e s t) * Real.cos (Real.pi * moveTime e s t))
      (squeeze s * (l * Real.cos (Real.pi * moveTime e s (1 / 2)) -
        level k i c (moveTime e s (1 / 2)) *
          (Real.pi * Real.sin (Real.pi * moveTime e s (1 / 2))))) (1 / 2) :=
    ((hl.comp (1 / 2 : ℝ) hT).mul ((hT.const_mul Real.pi).cos)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hev : (fun t => (move k i e s (polar (level k i e t) t)).re) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t => level k i c (moveTime e s t) * Real.cos (Real.pi * moveTime e s t) := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    rw [move_level k i he s ht]
    simp [polar, c, Complex.exp_re]
  have huniq := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hcomp).unique
    (hre.congr_of_eventuallyEq hev)
  rw [Complex.reCLM_apply] at huniq
  rw [huniq]
  refine mul_neg_of_pos_of_neg (squeeze_pos s) ?_
  set T := moveTime e s (1 / 2) with hTdef
  obtain ⟨hb0, hb1⟩ := bump_mem s
  have hd : |T - 1 / 2| ≤ 1 / 8 := by
    rcases he with rfl | rfl <;> simp only [hTdef, moveTime, moveAngle] <;> rw [abs_le] <;>
      constructor <;> linarith
  have hsin : 7 / 8 ≤ Real.sin (Real.pi * T) := by
    rw [show Real.pi * T = Real.pi * (T - 1 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    have h1 : |Real.pi * (T - 1 / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_le_four, abs_nonneg (T - 1 / 2)]
    nlinarith [sq_abs (Real.pi * (T - 1 / 2)), abs_nonneg (Real.pi * (T - 1 / 2))]
  have hlev := (level_mem k i (levelAt_mem he s) (moveTime_mem he s hh)).1.1
  have hcos := abs_le.1 (Real.abs_cos_le_one (Real.pi * T))
  have h2 : l * Real.cos (Real.pi * T) ≤ 1 / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hl'
  have h3 : 3 / 2 ≤ level k i c T * Real.pi :=
    le_trans (by norm_num) (mul_le_mul hlev Real.pi_gt_three.le (by norm_num) (by linarith))
  have h4 : 1 < level k i c T * (Real.pi * Real.sin (Real.pi * T)) := by
    rw [← mul_assoc]
    nlinarith
  linarith

/-- The places of the strands of the component `i`. -/
def oldPlaces : Set ℂ := (fun a : Strand k => a.point) '' {a | a.1 = i}

private theorem polar_notMem_oldPlaces {R t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hR : innerLevel k i t ≤ R) : polar R t ∉ oldPlaces k i := by
  have ht' : t ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, h1, h2⟩ := polar_spec (lt_of_lt_of_le (by linarith [(innerLevel_mem k i ht).1]) hR)
    ht'
  rintro ⟨⟨j, x | x⟩, (rfl : j = i), e⟩ <;>
    simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] at e
  · obtain ⟨-, g1, g2⟩ := polar_spec (Strand.copyRadius_pos x) (t := 0) ⟨by norm_num, by norm_num⟩
    have e' : polar (copyRadius x) 0 = polar R t := by rw [← e]; simp [polar]
    obtain rfl : 0 = t := g1.symm.trans ((congrArg upperTime e').trans h1)
    have hx : copyRadius x = R := g2.symm.trans ((congrArg norm e').trans h2)
    rw [innerLevel] at hR
    linarith [copyRadius_strictMono x.2]
  · obtain ⟨-, g1, g2⟩ := polar_spec (Strand.copyRadius_pos x) (t := 1) ⟨by norm_num, by norm_num⟩
    have e' : polar (copyRadius x) 1 = polar R t := by
      rw [← e]; simp [polar, Complex.exp_pi_mul_I]
    obtain rfl : 1 = t := g1.symm.trans ((congrArg upperTime e').trans h1)
    have hx : copyRadius x = R := g2.symm.trans ((congrArg norm e').trans h2)
    rw [innerLevel] at hR
    linarith [copyRadius_strictMono x.2]

/-- The arcs keep off the old strands. -/
theorem bornArc_ne_point {a : Strand k} (ha : a.1 = i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bornArc k i t ≠ a.point ∧ bornArc (addPair k i) i t ≠ a.point := by
  refine ⟨fun e => polar_notMem_oldPlaces k i ht le_rfl ⟨a, ha, ?_⟩,
    fun e => polar_notMem_oldPlaces k i ht (innerLevel_lt k i ht).le ⟨a, ha, ?_⟩⟩ <;>
    exact e.symm

/-- The arcs are disjoint. -/
theorem bornArc_ne_outer {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    bornArc k i s ≠ bornArc (addPair k i) i t := by
  intro e
  obtain ⟨-, h1, h2⟩ := polar_spec
    (show 0 < innerLevel k i s by linarith [(innerLevel_mem k i hs).1])
    (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨-, g1, g2⟩ := polar_spec (show 0 < innerLevel (addPair k i) i t by
    linarith [(innerLevel_mem (addPair k i) i ht).1]) (t := t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [bornArc_eq_polar, bornArc_eq_polar] at e
  obtain rfl : s = t := h1.symm.trans ((congrArg upperTime e).trans g1)
  exact (innerLevel_lt k i hs).ne (h2.symm.trans ((congrArg norm e).trans g2))

/-- The arcs stay disjoint while they move. -/
private theorem move_injective {e e' : ℝ} (he : e = 0 ∨ e = 1) (he' : e' = 0 ∨ e' = 1) (s : ℝ)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : move k i e s (polar (level k i e t) t) = move k i e' s (polar (level k i e' t') t')) :
    e = e' ∧ t = t' := by
  rw [move_level k i he s ht, move_level k i he' s ht'] at h
  have hT := moveTime_mem he s ht
  have hT' := moveTime_mem he' s ht'
  obtain ⟨-, h1, h2⟩ := polar_spec (R := level k i (levelAt e s) (moveTime e s t))
    (t := moveTime e s t) (by linarith [(level_mem k i (levelAt_mem he s) hT).1.1])
    ⟨by linarith [hT.1], by linarith [hT.2]⟩
  obtain ⟨-, g1, g2⟩ := polar_spec (R := level k i (levelAt e' s) (moveTime e' s t'))
    (t := moveTime e' s t') (by linarith [(level_mem k i (levelAt_mem he' s) hT').1.1])
    ⟨by linarith [hT'.1], by linarith [hT'.2]⟩
  have eT : moveTime e s t = moveTime e' s t' := h1.symm.trans ((congrArg upperTime h).trans g1)
  have eR : level k i (levelAt e s) (moveTime e s t) =
      level k i (levelAt e' s) (moveTime e' s t') :=
    h2.symm.trans ((congrArg norm h).trans g2)
  rw [← eT] at eR
  have ec := level_injective k i hT eR
  by_cases hee : e = e'
  · subst hee
    refine ⟨rfl, ?_⟩
    simp only [moveTime, add_right_inj] at eT
    linarith [mul_left_cancel₀ (squeeze_pos s).ne' eT]
  exfalso
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
    first | exact hee rfl | skip
  all_goals
    simp only [levelAt, moveTime, moveAngle] at ec eT
    rcases lt_or_ge s (1 / 3) with hs | hs
    · rw [change, Real.smoothTransition.zero_of_nonpos (by linarith)] at ec
      norm_num at ec
    rcases lt_or_ge (2 / 3) s with hs' | hs'
    · rw [change, Real.smoothTransition.one_of_one_le (by linarith)] at ec
      norm_num at ec
    have hb : bump s = 1 := by
      rw [bump, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    simp only [squeeze, hb] at eT
    linarith [ht.1, ht.2, ht'.1, ht'.2]

/-- **The exchange of the arcs.**  A supported family of the open disc off the old strands ends
carrying each arc to the other, parameter by parameter, and at all its stages the velocities in
the middles have a real part. -/
theorem exists_arcExchange :
    ∃ G : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily (ball 0 1 \ oldPlaces k i) G ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G 1 (bornArc k i t) = bornArc (addPair k i) i t ∧
        G 1 (bornArc (addPair k i) i t) = bornArc k i t) ∧
      ∀ τ, (fderiv ℝ (G τ) (bornArc k i (1 / 2)) (deriv (bornArc k i) (1 / 2))).re ≠ 0 ∧
        (fderiv ℝ (G τ) (bornArc (addPair k i) i (1 / 2))
          (deriv (bornArc (addPair k i) i) (1 / 2))).re ≠ 0 := by
  classical
  let arc : ℝ → ℝ → ℂ := fun e t => polar (level k i e t) t
  have harc0 : arc 0 = bornArc k i := funext fun t => by simp [arc, level_zero, bornArc_eq_polar]
  have harc1 : arc 1 = bornArc (addPair k i) i :=
    funext fun t => by simp [arc, level_one, bornArc_eq_polar]
  let K : Set ℂ := arc 0 '' Icc 0 1 ∪ arc 1 '' Icc 0 1
  have hKc : IsCompact K := by
    simp only [K, harc0, harc1]
    exact (isCompact_Icc.image (contDiff_bornArc _ _).continuous).union
      (isCompact_Icc.image (contDiff_bornArc _ _).continuous)
  let mid : ℂ → ℝ := fun z => ‖z‖ - level k i (1 / 2) (upperTime z)
  have hmid : ∀ z ∈ slitDown, ContinuousAt mid z := fun z hz => by
    have h : Continuous (level k i (1 / 2)) := by
      unfold level innerLevel
      fun_prop
    exact continuous_norm.continuousAt.sub
      (h.continuousAt.comp (contDiffAt_upperTime hz).continuousAt)
  let W : Set ℂ := slitDown ∩ mid ⁻¹' {0}ᶜ
  have hWo : IsOpen W := (continuousOn_of_forall_continuousAt hmid).isOpen_inter_preimage
    isOpen_slitDown isOpen_compl_singleton
  let f : ℝ → ℂ → ℂ := fun s z => if mid z < 0 then move k i 0 s z else move k i 1 s z
  -- the arcs lie on their sides
  have hside : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      arc e t ∈ W ∧ ((mid (arc e t) < 0) ↔ e = 0) := by
    intro e he t ht
    have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    obtain ⟨hz, h1, h2⟩ := polar_spec (R := level k i e t) (t := t)
      (by linarith [(level_mem k i he' ht).1.1]) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm : mid (arc e t) =
        (e - 1 / 2) * (innerLevel (addPair k i) i t - innerLevel k i t) := by
      simp only [mid, arc]
      rw [h1, h2]
      simp only [level]
      ring
    have hpos := sub_pos.2 (innerLevel_lt k i ht)
    show (arc e t ∈ slitDown ∧ ¬mid (arc e t) = 0) ∧ _
    rw [hm]
    rcases he with rfl | rfl
    · exact ⟨⟨hz, by simp [hpos.ne']⟩, iff_of_true (by linarith) rfl⟩
    · exact ⟨⟨hz, by norm_num [hpos.ne']⟩, iff_of_false (by linarith) one_ne_zero⟩
  have hKW : K ⊆ W := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [(hside 0 (.inl rfl) t ht).1, (hside 1 (.inr rfl) t ht).1]
  have hfe : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      f s (arc e t) = move k i e s (arc e t) ∧
        fderiv ℝ (f s) (arc e t) = fderiv ℝ (move k i e s) (arc e t) := by
    intro e he t ht s
    obtain ⟨hW, hlt⟩ := hside e he t ht
    have hev : f s =ᶠ[𝓝 (arc e t)] move k i e s := by
      rcases he with rfl | rfl
      · filter_upwards [(hmid _ hW.1).eventually_mem (Iio_mem_nhds (hlt.2 rfl))] with z hz
        exact if_pos hz
      · have h : 0 < mid (arc 1 t) := lt_of_le_of_ne
          (not_lt.1 fun h => one_ne_zero (hlt.1 h)) (Ne.symm hW.2)
        filter_upwards [(hmid _ hW.1).eventually_mem (Ioi_mem_nhds h)] with z hz
        exact if_neg (not_lt.2 (le_of_lt hz))
    exact ⟨hev.self_of_nhds, hev.fderiv_eq⟩
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ W) := by
    rintro ⟨s, z⟩ ⟨-, hz, hz0⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have hc : ContinuousAt (fun q : ℝ × ℂ => mid q.2) (s, z) :=
      ContinuousAt.comp (g := mid) (hmid z hz) continuousAt_snd
    rcases lt_or_gt_of_ne (show mid z ≠ 0 from hz0) with h | h
    · refine (contDiffAt_move k i 0 hz s).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually_mem (Iio_mem_nhds h)] with q hq
      exact if_pos hq
    · refine (contDiffAt_move k i 1 hz s).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually_mem (Ioi_mem_nhds h)] with q hq
      exact if_neg (not_lt.2 (le_of_lt hq))
  have hf0 : ∀ z ∈ W, f 0 z = z := fun z _ => by
    have hz : ∀ e, move k i e 0 z = z := fun e => by
      have hb : bump 0 = 0 := by simp [bump, Real.smoothTransition.zero_of_nonpos]
      have hl : levelAt e 0 = e := by
        simp [levelAt, change, Real.smoothTransition.zero_of_nonpos]
      simp [move, turn, moveTime, moveAngle, squeeze, hb, hl, polar_upperTime]
    simp only [f, hz, ite_self]
  have hO : IsOpen (ball (0 : ℂ) 1 \ oldPlaces k i) :=
    isOpen_ball.sdiff ((Set.toFinite _).image _).isClosed
  have hmem : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      move k i e s (arc e t) ∈ ball (0 : ℂ) 1 \ oldPlaces k i := by
    intro e he t ht s
    rw [move_level k i he s ht]
    have hT := moveTime_mem he s ht
    obtain ⟨h1, h2⟩ := level_mem k i (levelAt_mem he s) hT
    refine ⟨?_, polar_notMem_oldPlaces k i hT h2⟩
    rw [mem_ball_zero_iff, (polar_spec (R := level k i (levelAt e s) (moveTime e s t))
      (by linarith [h1.1]) ⟨by linarith [hT.1], by linarith [hT.2]⟩).2.2]
    exact h1.2
  have hK : ∀ y ∈ K, ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ ∃ t ∈ Icc (0 : ℝ) 1, y = arc e t := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [⟨0, .inl rfl, t, ht, rfl⟩, ⟨1, .inr rfl, t, ht, rfl⟩]
  obtain ⟨G, τ, hG, -, -, -, hτ1, -, hgerm⟩ := Manifold.exists_supportedFamily_extending hKc hWo
    hKW hf hf0 hO (V := ∅) isOpen_empty (fun _ _ h => h.1.elim)
    (fun s _ y hy y' hy' h => by
      obtain ⟨e, he, t, ht, rfl⟩ := hK y hy
      obtain ⟨e', he', t', ht', rfl⟩ := hK y' hy'
      rw [(hfe e he t ht s).1, (hfe e' he' t' ht' s).1] at h
      obtain ⟨rfl, rfl⟩ := move_injective k i he he' s ht ht' h
      rfl)
    (fun s _ y hy => by
      obtain ⟨e, he, t, ht, rfl⟩ := hK y hy
      rw [(hfe e he t ht s).2]
      exact bijective_fderiv_move k i he s ht)
    (fun s _ y hy => by
      obtain ⟨e, he, t, ht, rfl⟩ := hK y hy
      exact .inl (by rw [(hfe e he t ht s).1]; exact hmem e he t ht s))
  have hat : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ y in 𝓝 (arc e t), ∀ u, G u y = f (τ u) y := fun e he t ht =>
    hgerm.filter_mono (nhds_le_nhdsSet (by
      rcases he with rfl | rfl
      exacts [.inl ⟨t, ht, rfl⟩, .inr ⟨t, ht, rfl⟩]))
  have hswap : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, G 1 (arc e t) = arc (1 - e) t := by
    intro e he t ht
    rw [(hat e he t ht).self_of_nhds 1, hτ1, (hfe e he t ht 1).1, move_level k i he 1 ht]
    have hb : bump 1 = 0 := by
      rw [bump, Real.smoothTransition.zero_of_nonpos (x := 3 - 3 * 1) (by norm_num), mul_zero]
    have hc : change 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [arc, levelAt, moveTime, moveAngle, squeeze, hb, hc]
    ring_nf
  have hre : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ u,
      (fderiv ℝ (G u) (arc e (1 / 2)) (deriv (arc e) (1 / 2))).re ≠ 0 := by
    intro e he u
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hev : G u =ᶠ[𝓝 (arc e (1 / 2))] f (τ u) := (hat e he _ hh).mono fun y hy => hy u
    rw [hev.fderiv_eq, (hfe e he _ hh (τ u)).2]
    exact (deriv_middle_re k i he (τ u)).ne
  refine ⟨G, hG, fun t ht => ⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩⟩
  · rw [← harc0, ← harc1, hswap 0 (.inl rfl) t ht, sub_zero]
  · rw [← harc0, ← harc1, hswap 1 (.inr rfl) t ht, sub_self]
  · rw [← harc0]
    exact hre 0 (.inl rfl) u
  · rw [← harc1]
    exact hre 1 (.inr rfl) u

end Lasagna

end
