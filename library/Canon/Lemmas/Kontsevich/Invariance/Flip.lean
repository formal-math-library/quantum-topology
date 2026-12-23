/-
The half-turn of a knot about the vertical axis, with the orientation reversed.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Kontsevich.MorseLinks
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The half-turn involution on knots

Turning a knot by a half-turn about the vertical axis and reading it backwards keeps the height
function up to the change of parameter `s ↦ π - s`, so it keeps Morse knots, births and deaths,
and it exchanges the strands that go up with the strands that go down. The hump and the round
unknot are fixed by it.

## Main definitions

* `Kontsevich.Invariance.flip`: the knot turned by a half-turn about the vertical axis, with the
  parameter `s` replaced by `π - s`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The curve of the knot `K` read backwards from `π` and turned by a half-turn about the
vertical axis. -/
def flipCurve (K : Knot3) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(K 0 (Real.pi - s) 0), -(K 0 (Real.pi - s) 1), K 0 (Real.pi - s) 2]

/-- The turned curve of a knot is smooth. -/
theorem contDiff_flipCurve (K : Knot3) : ContDiff ℝ ∞ (flipCurve K) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => K 0 (Real.pi - s) :=
    (K.contDiff 0).comp (contDiff_const.sub contDiff_id)
  rw [contDiff_euclidean] at h ⊢
  intro i
  fin_cases i
  · exact (h 0).neg
  · exact (h 1).neg
  · exact h 2

/-- The turned curve of a knot has the period `2π`. -/
theorem periodic_flipCurve (K : Knot3) : Function.Periodic (flipCurve K) (2 * Real.pi) := by
  intro s
  have h : K 0 (Real.pi - (s + 2 * Real.pi)) = K 0 (Real.pi - s) := by
    rw [show Real.pi - (s + 2 * Real.pi) = Real.pi - s - 2 * Real.pi by ring]
    exact (K.periodic 0).sub_eq _
  simp only [flipCurve, h]

/-- The velocity of the turned curve at `t`: the velocity of the knot at `π - t` with the
sign of the vertical coordinate changed. -/
theorem hasDerivAt_flipCurve (K : Knot3) (t : ℝ) :
    HasDerivAt (flipCurve K)
      (!₂[deriv (K 0) (Real.pi - t) 0, deriv (K 0) (Real.pi - t) 1,
        -(deriv (K 0) (Real.pi - t) 2)] : EuclideanSpace ℝ (Fin 3)) t := by
  have hK : HasDerivAt (K 0) (deriv (K 0) (Real.pi - t)) (Real.pi - t) :=
    ((K.contDiff 0).differentiable (by simp)).differentiableAt.hasDerivAt
  have hin : HasDerivAt (fun s : ℝ => Real.pi - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub Real.pi
  have hc : HasDerivAt (fun s : ℝ => K 0 (Real.pi - s))
      ((-1 : ℝ) • deriv (K 0) (Real.pi - t)) t := hK.scomp t hin
  rw [Knot.hasDerivAt_euclidean_iff] at hc ⊢
  intro i
  fin_cases i
  · have h : HasDerivAt (fun s => -(K 0 (Real.pi - s)).ofLp 0)
        (-(((-1 : ℝ) • deriv (K 0) (Real.pi - t)).ofLp 0)) t := (hc 0).fun_neg
    have e : -(((-1 : ℝ) • deriv (K 0) (Real.pi - t)).ofLp 0) =
        (deriv (K 0) (Real.pi - t)).ofLp 0 := by simp
    rw [e] at h
    exact h
  · have h : HasDerivAt (fun s => -(K 0 (Real.pi - s)).ofLp 1)
        (-(((-1 : ℝ) • deriv (K 0) (Real.pi - t)).ofLp 1)) t := (hc 1).fun_neg
    have e : -(((-1 : ℝ) • deriv (K 0) (Real.pi - t)).ofLp 1) =
        (deriv (K 0) (Real.pi - t)).ofLp 1 := by simp
    rw [e] at h
    exact h
  · have h := hc 2
    have e : (((-1 : ℝ) • deriv (K 0) (Real.pi - t)).ofLp 2) =
        -((deriv (K 0) (Real.pi - t)).ofLp 2) := by simp
    rw [e] at h
    exact h

/-- The velocity of the turned curve does not vanish. -/
theorem deriv_flipCurve_ne_zero (K : Knot3) (t : ℝ) : deriv (flipCurve K) t ≠ 0 := by
  rw [(hasDerivAt_flipCurve K t).deriv]
  intro h
  apply K.deriv_ne_zero 0 (Real.pi - t)
  have h0 : deriv (K 0) (Real.pi - t) 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : deriv (K 0) (Real.pi - t) 1 = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : -(deriv (K 0) (Real.pi - t) 2) = 0 := congrFun (congrArg WithLp.ofLp h) 2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact neg_eq_zero.mp h2

/-- The turned curve takes a value once in a period. -/
theorem flipCurve_injective (K : Knot3) {s t : ℝ} (h : flipCurve K s = flipCurve K t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : -(K 0 (Real.pi - s) 0) = -(K 0 (Real.pi - t) 0) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -(K 0 (Real.pi - s) 1) = -(K 0 (Real.pi - t) 1) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : K 0 (Real.pi - s) 2 = K 0 (Real.pi - t) 2 := congrFun (congrArg WithLp.ofLp h) 2
  have hK : K 0 (Real.pi - s) = K 0 (Real.pi - t) := by
    ext i
    fin_cases i
    · exact neg_injective h0
    · exact neg_injective h1
    · exact h2
  obtain ⟨k, hk⟩ := (K.injective hK).2
  refine ⟨-k, ?_⟩
  push_cast
  linarith

/-- The involution `ι`: the knot turned by a half-turn about the vertical axis, with the
parameter `s` replaced by `π - s`. It exchanges ascending and descending strands. -/
def flip (K : Knot3) : Knot3 :=
  Knot.Link.ofContDiff (fun _ => flipCurve K) (fun _ => contDiff_flipCurve K)
    (fun _ => periodic_flipCurve K) (fun _ => deriv_flipCurve_ne_zero K)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, flipCurve_injective K h⟩)

/-- The height of the turned knot at `s` is the height of the knot at `π - s`. -/
theorem height_flip_eq (K : Knot3) :
    (flip K).height 0 = fun s => K.height 0 (Real.pi - s) := rfl

/-- The derivative of a function read backwards from `c`. -/
theorem deriv_comp_const_sub_eq (f : ℝ → ℝ) (c : ℝ) :
    deriv (fun s => f (c - s)) = fun s => -deriv f (c - s) :=
  funext fun s => deriv_comp_const_sub f c s

/-- The derivative of the opposite of a function read backwards from `c`. -/
theorem deriv_neg_comp_const_sub_eq (f : ℝ → ℝ) (c : ℝ) :
    deriv (fun s => -f (c - s)) = fun s => deriv f (c - s) := by
  funext s
  have h : deriv (fun s => -f (c - s)) s = -deriv (fun s => f (c - s)) s := deriv.fun_neg
  rw [h, deriv_comp_const_sub, neg_neg]

/-- The derivative of the height of the turned knot at `s` is the opposite of the derivative of
the height of the knot at `π - s`. -/
theorem deriv_height_flip (K : Knot3) :
    deriv ((flip K).height 0) = fun s => -deriv (K.height 0) (Real.pi - s) := by
  rw [height_flip_eq, deriv_comp_const_sub_eq]

/-- The second derivative of the height of the turned knot at `s` is the second derivative of
the height of the knot at `π - s`. -/
theorem deriv_deriv_height_flip (K : Knot3) :
    deriv (deriv ((flip K).height 0)) = fun s => deriv (deriv (K.height 0)) (Real.pi - s) := by
  rw [deriv_height_flip, deriv_neg_comp_const_sub_eq]

/-- The second iterated derivative of the height of the turned knot at `s` is that of the
height of the knot at `π - s`. -/
theorem iteratedDeriv_two_height_flip (K : Knot3) :
    iteratedDeriv 2 ((flip K).height 0) =
      fun s => iteratedDeriv 2 (K.height 0) (Real.pi - s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_height_flip, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- The third iterated derivative of the height of the turned knot at `s` is the opposite of
that of the height of the knot at `π - s`. -/
theorem iteratedDeriv_three_height_flip (K : Knot3) :
    iteratedDeriv 3 ((flip K).height 0) =
      fun s => -iteratedDeriv 3 (K.height 0) (Real.pi - s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_height_flip, deriv_comp_const_sub_eq,
    iteratedDeriv_succ (n := 2)]

/-- The hump is fixed by the half-turn. -/
theorem flip_hump : flip hump = hump := by
  apply Knot.Link.ext
  intro i s
  change flipCurve hump s = humpCurve s
  have h : hump 0 (Real.pi - s) = humpCurve (Real.pi - s) := rfl
  unfold flipCurve
  rw [h]
  ext j
  fin_cases j
  · change -(Real.cos (Real.pi - s)) = Real.cos s
    rw [Real.cos_pi_sub, neg_neg]
  · change -(0 : ℝ) = 0
    exact neg_zero
  · change humpHeight (Real.pi - s) = humpHeight s
    unfold humpHeight
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    ring

/-- The round unknot is fixed by the half-turn. -/
theorem flip_roundUnknot : flip roundUnknot = roundUnknot := by
  apply Knot.Link.ext
  intro i s
  change flipCurve roundUnknot s = roundCurve s
  have h : roundUnknot 0 (Real.pi - s) = roundCurve (Real.pi - s) := rfl
  unfold flipCurve
  rw [h]
  ext j
  fin_cases j
  · change -(Real.cos (Real.pi - s)) = Real.cos s
    rw [Real.cos_pi_sub, neg_neg]
  · change -(0 : ℝ) = 0
    exact neg_zero
  · change Real.sin (Real.pi - s) = Real.sin s
    exact Real.sin_pi_sub s

/-- The half-turns of the knots of a smooth family form a smooth family. -/
theorem isSmoothFamily_flip {F : ℝ → Knot3} (hF : IsSmoothFamily F) :
    IsSmoothFamily fun u => flip (F u) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 0 (Real.pi - p.2) :=
    hF.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  unfold IsSmoothFamily
  change ContDiff ℝ ∞ fun p : ℝ × ℝ => flipCurve (F p.1) p.2
  rw [contDiff_euclidean] at h ⊢
  intro i
  fin_cases i
  · exact (h 0).neg
  · exact (h 1).neg
  · exact h 2

/-- The turned knot is a Morse knot exactly when the knot is one. -/
theorem isMorse_flip {K : Knot3} : (flip K).IsMorse ↔ K.IsMorse := by
  constructor
  · intro h i t ht
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h' := h 0 (Real.pi - t)
    rw [deriv_deriv_height_flip, deriv_height_flip] at h'
    simp only [sub_sub_cancel] at h'
    exact h' (neg_eq_zero.mpr ht)
  · intro h i t ht
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [deriv_height_flip] at ht
    rw [deriv_deriv_height_flip]
    exact h 0 (Real.pi - t) (neg_eq_zero.mp ht)

/-- The critical values of the turned knot are distinct exactly when those of the knot are. -/
theorem hasDistinctCriticalValues_flip {K : Knot3} :
    HasDistinctCriticalValues (flip K) ↔ HasDistinctCriticalValues K := by
  constructor
  · intro h s s' hs hs' hv
    have h' := h (Real.pi - s) (Real.pi - s')
    rw [deriv_height_flip, height_flip_eq] at h'
    simp only [sub_sub_cancel] at h'
    obtain ⟨k, hk⟩ := h' (neg_eq_zero.mpr hs) (neg_eq_zero.mpr hs') hv
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · intro h s s' hs hs' hv
    rw [deriv_height_flip] at hs hs'
    obtain ⟨k, hk⟩ := h (Real.pi - s) (Real.pi - s') (neg_eq_zero.mp hs) (neg_eq_zero.mp hs') hv
    refine ⟨-k, ?_⟩
    push_cast
    linarith

/-- A birth or death of a family at the time `e` and the parameter `s₀` is a birth or death of
the family of the turned knots at the parameter `π - s₀`, with the same sign; the third
derivative of the height at the point changes its sign. -/
theorem isBirthDeathAt_flip {F : ℝ → Knot3} {e s₀ : ℝ} (h : IsBirthDeathAt F e s₀) :
    IsBirthDeathAt (fun u => flip (F u)) e (Real.pi - s₀) ∧
      birthSign (fun u => flip (F u)) e (Real.pi - s₀) = birthSign F e s₀ ∧
      iteratedDeriv 3 ((flip (F e)).height 0) (Real.pi - s₀) =
        -iteratedDeriv 3 ((F e).height 0) s₀ := by
  have hspeed : deriv (fun u => deriv ((flip (F u)).height 0) (Real.pi - s₀)) e =
      -deriv (fun u => deriv ((F u).height 0) s₀) e := by
    have : (fun u => deriv ((flip (F u)).height 0) (Real.pi - s₀)) =
        fun u => -deriv ((F u).height 0) s₀ := by
      funext u
      rw [deriv_height_flip]
      simp only [sub_sub_cancel]
    rw [this]
    exact deriv.fun_neg
  have hcubic : iteratedDeriv 3 ((flip (F e)).height 0) (Real.pi - s₀) =
      -iteratedDeriv 3 ((F e).height 0) s₀ := by
    rw [iteratedDeriv_three_height_flip]
    simp only [sub_sub_cancel]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hcubic⟩
  · rw [deriv_height_flip]
    simp only [sub_sub_cancel]
    exact neg_eq_zero.mpr h.crit
  · rw [iteratedDeriv_two_height_flip]
    simp only [sub_sub_cancel]
    exact h.flat
  · rw [hcubic]
    exact neg_ne_zero.mpr h.cubic
  · rw [hspeed]
    exact neg_ne_zero.mpr h.speed
  · intro s hs hs2
    rw [deriv_height_flip] at hs
    rw [iteratedDeriv_two_height_flip] at hs2
    obtain ⟨k, hk⟩ := h.unique (Real.pi - s) (neg_eq_zero.mp hs) hs2
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · intro s hs hv
    rw [deriv_height_flip] at hs
    rw [height_flip_eq] at hv
    simp only [sub_sub_cancel] at hv
    obtain ⟨k, hk⟩ := h.level (Real.pi - s) (neg_eq_zero.mp hs) hv
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · unfold birthSign
    rw [hspeed, hcubic, neg_mul_neg]

end Invariance

end Kontsevich

end
