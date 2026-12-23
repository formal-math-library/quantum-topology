/-
A family of knots over curves that lose a kink.
-/
import Canon.Knot.Standard
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.KinkKnot
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A kink that shrinks away

The knots `(sin t, cos t * gain s (sin t), cos t)` lie for `s = 0` over the figure-eight and for
`s = 1` over an oval.  The crossing wanders to the left tip and disappears there at `s = 8/9`, and
nothing moves where `sin t ≥ 1/2`.

* `FoamCat.KinkFamily.knot s`: the knot.
* `FoamCat.KinkFamily.plane`: its diagram for `s ≠ 8/9`.
-/

open Real Set
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.KinkFamily

/-- The factor that fades out the change on the right. -/
def fade (x : ℝ) : ℝ := smoothTransition (1 - 2 * x)

/-- The vertical gain at the time `s`. -/
def gain (s x : ℝ) : ℝ := x + s * fade x * (1 / 4 - 7 / 8 * x)

theorem fade_of_nonpos {x : ℝ} (h : x ≤ 0) : fade x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem gain_zero (x : ℝ) : gain 0 x = x := by simp [gain]

theorem gain_of_ge (s : ℝ) {x : ℝ} (h : 1 / 2 ≤ x) : gain s x = x := by
  simp [gain, fade, smoothTransition.zero_of_nonpos (show 1 - 2 * x ≤ 0 by linarith)]

theorem gain_of_nonpos (s : ℝ) {x : ℝ} (h : x ≤ 0) : gain s x = (1 - 7 / 8 * s) * x + s / 4 := by
  rw [gain, fade_of_nonpos h]
  ring

theorem gain_mem_segment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, gain s x = (1 - c) * x + c * (x / 8 + 1 / 4) :=
  ⟨s * fade x, ⟨mul_nonneg hs.1 (smoothTransition.nonneg _),
    mul_le_one₀ hs.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩, by
      rw [gain]; ring⟩

theorem gain_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ} (h : 0 < x) : 0 < gain s x := by
  obtain ⟨c, hc, e⟩ := gain_mem_segment hs x
  rw [e]
  rcases hc.2.eq_or_lt with rfl | hlt
  · linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg hc.1 (by linarith))

theorem contDiff_gain : ContDiff ℝ ∞ fun p : ℝ × ℝ => gain p.1 p.2 := by
  unfold gain fade
  exact contDiff_snd.add ((contDiff_fst.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_snd)))).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_snd)))

theorem contDiff_gain_apply (s : ℝ) : ContDiff ℝ ∞ (gain s) :=
  contDiff_gain.comp (contDiff_const.prodMk contDiff_id)

/-- The curve at the time `s`. -/
def curve (s t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[sin t, cos t * gain s (sin t), cos t]

theorem contDiff_curve : ContDiff ℝ ∞ fun p : ℝ × ℝ => curve p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2
    exact contDiff_sin.comp contDiff_snd
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 * gain p.1 (sin p.2)
    have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, sin p.2) :=
      contDiff_fst.prodMk (contDiff_sin.comp contDiff_snd)
    exact (contDiff_cos.comp contDiff_snd).mul (contDiff_gain.comp hp)
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2
    exact contDiff_cos.comp contDiff_snd

theorem contDiff_curve_apply (s : ℝ) : ContDiff ℝ ∞ (curve s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_sin
  · exact contDiff_cos.mul ((contDiff_gain_apply s).comp contDiff_sin)
  · exact contDiff_cos

theorem periodic_curve (s : ℝ) : Function.Periodic (curve s) (2 * π) := fun t => by
  simp [curve, sin_add_two_pi, cos_add_two_pi]

theorem hasDerivAt_curve (s t : ℝ) : HasDerivAt (curve s)
    (!₂[cos t, -sin t * gain s (sin t) + cos t * (deriv (gain s) (sin t) * cos t), -sin t] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_sin t
  · exact (hasDerivAt_cos t).mul
      (((contDiff_gain_apply s).differentiable (by simp) _).hasDerivAt.comp t (hasDerivAt_sin t))
  · exact hasDerivAt_cos t

/-- The knot at the time `s`. -/
def knot (s : ℝ) : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve s) (fun _ => contDiff_curve_apply s)
    (fun _ => periodic_curve s)
    (fun _ t => by
      rw [(hasDerivAt_curve s t).deriv]
      intro h
      have h0 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
      have h2 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 2
      nlinarith [sin_sq_add_cos_sq t])
    fun i j u v h => ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
      (congrFun (congrArg WithLp.ofLp h) 2) (congrFun (congrArg WithLp.ofLp h) 0)⟩

theorem knot_apply (s : ℝ) (i : Fin 1) (t : ℝ) : knot s i t = curve s t := rfl

/-- Nothing moves on the right. -/
theorem curve_of_ge (s : ℝ) {t : ℝ} (h : 1 / 2 ≤ sin t) : curve s t = curve 0 t := by
  simp [curve, gain_of_ge _ h]

/-- The projection of the curve. -/
def shadow (s t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[sin t, cos t * gain s (sin t)]

theorem vertProj_curve (s t : ℝ) : Diagram.vertProj (curve s t) = shadow s t := by
  ext i
  fin_cases i <;> rfl

theorem hasDerivAt_shadow (s t : ℝ) : HasDerivAt (shadow s)
    (!₂[cos t, -sin t * gain s (sin t) + cos t * (deriv (gain s) (sin t) * cos t)] :
      EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_sin t
  · exact (hasDerivAt_cos t).mul
      (((contDiff_gain_apply s).differentiable (by simp) _).hasDerivAt.comp t (hasDerivAt_sin t))

/-- Away from `s = 8/9` the gain has no root at the tips. -/
theorem gain_tip_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ 8 / 9) {x : ℝ}
    (hx : x = 1 ∨ x = -1) : gain s x ≠ 0 := by
  rcases hx with rfl | rfl
  · exact (gain_pos hs one_pos).ne'
  · rw [gain_of_nonpos s (by norm_num)]
    intro h
    exact hne (by linarith)

/-- At a root the gain has positive slope. -/
theorem deriv_gain_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : ℝ} (h : gain s x = 0) :
    0 < deriv (gain s) x := by
  have hx : x ≤ 0 := not_lt.1 fun h' => (gain_pos hs h').ne' h
  rcases hx.eq_or_lt with rfl | hx
  · have hs0 : s = 0 := by
      rw [gain_of_nonpos s le_rfl] at h
      linarith
    subst hs0
    rw [show gain 0 = id from funext gain_zero, deriv_id]
    exact one_pos
  · have he : gain s =ᶠ[nhds x] fun y => (1 - 7 / 8 * s) * y + s / 4 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy =>
        gain_of_nonpos s (le_of_lt hy)
    rw [he.deriv_eq, deriv_add_const, deriv_const_mul _ differentiableAt_id]
    simp
    linarith [hs.2]

theorem shadow_double {s u v : ℝ} (h : shadow s u = shadow s v)
    (hne : ¬ ∃ m : ℤ, u - v = m * (2 * π)) :
    cos v = -cos u ∧ cos u ≠ 0 ∧ gain s (sin u) = 0 ∧ sin u = sin v := by
  have h0 : sin u = sin v := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : cos u * gain s (sin u) = cos v * gain s (sin v) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hc : cos u ≠ cos v := fun e => hne (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e h0)
  have hsq : (cos v - cos u) * (cos v + cos u) = 0 := by
    have e : sin u ^ 2 = sin v ^ 2 := by rw [h0]
    nlinarith [sin_sq_add_cos_sq u, sin_sq_add_cos_sq v]
  have hv : cos v = -cos u :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hsq).resolve_left (sub_ne_zero.2 hc.symm))
  refine ⟨hv, fun e => hc (by rw [hv, e, neg_zero]), ?_, h0⟩
  rw [← h0, hv] at h1
  have : cos u * gain s (sin u) = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left fun e => hc (by rw [hv, e, neg_zero])

/-- The diagram of the knot at a time other than `8/9`. -/
def plane {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ 8 / 9) : Diagram.PlaneDiagram 1 where
  toFun _ := shadow s
  contDiff' _ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_sin
    · exact contDiff_cos.mul ((contDiff_gain_apply s).comp contDiff_sin)
  periodic' _ t := by simp [shadow, sin_add_two_pi, cos_add_two_pi]
  deriv_ne_zero' _ t := by
    rw [(hasDerivAt_shadow s t).deriv]
    intro h
    have h0 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : -sin t * gain s (sin t) + cos t * (deriv (gain s) (sin t) * cos t) = 0 :=
      congrFun (congrArg WithLp.ofLp h) 1
    have hsq : sin t = 1 ∨ sin t = -1 := sq_eq_one_iff.1 (by nlinarith [sin_sq_add_cos_sq t])
    refine gain_tip_ne_zero hs hne hsq ?_
    rw [h0] at h1
    rcases hsq with e | e <;> rw [e] at h1 ⊢ <;> linarith
  transversal' i j u v h hsame := by
    obtain ⟨hv, hu, hg, he⟩ :=
      shadow_double h fun hm => hsame ⟨Subsingleton.elim i j, hm⟩
    refine Diagram.linearIndependent_of_planeDet_ne_zero ?_
    rw [(hasDerivAt_shadow s u).deriv, (hasDerivAt_shadow s v).deriv, ← he]
    simp [Diagram.planeDet, hg, hv]
    have hd := deriv_gain_pos hs hg
    intro h0
    have : cos u ^ 3 * deriv (gain s) (sin u) = 0 := by linarith
    exact (mul_ne_zero (pow_ne_zero 3 hu) hd.ne') this
  no_triple' i j k u v w h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨hv, -, -, e⟩ := shadow_double h fun hm => h1 ⟨Subsingleton.elim i j, hm⟩
    obtain ⟨hw, -, -, e'⟩ := shadow_double h' fun hm => h2 ⟨Subsingleton.elim j k, hm⟩
    exact h3 ⟨Subsingleton.elim i k,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hw, hv, neg_neg]) (e.trans e')⟩
  IsOver _ t := gain s (sin t) = 0 ∧ 0 < cos t
  isOver_periodic' _ t := by rw [sin_add_two_pi, cos_add_two_pi]
  isOver_crossing' i t h := by
    refine ⟨i, π - t, ?_, ?_⟩
    · ext j
      fin_cases j
      · simp [shadow, sin_pi_sub]
      · simp [shadow, sin_pi_sub, h.1]
    · rintro ⟨-, m, hm⟩
      have hc : cos t = cos (π - t) := by
        rw [show t = π - t + (m : ℝ) * (2 * π) by linarith, cos_add_int_mul_two_pi]
        congr 1
        linarith
      rw [cos_pi_sub] at hc
      linarith [h.2]
  isOver_xor' i j u v h hsame := by
    obtain ⟨hv, hu, hg, he⟩ :=
      shadow_double h fun hm => hsame ⟨Subsingleton.elim i j, hm⟩
    refine ⟨fun ⟨_, hp⟩ ⟨_, hq⟩ => by linarith, fun hn => ⟨hg, ?_⟩⟩
    rcases lt_or_gt_of_ne hu with hp | hp
    · exact absurd ⟨he ▸ hg, by linarith⟩ hn
    · exact hp

theorem plane_isProjectionOf {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ 8 / 9) :
    (plane hs hne).IsProjectionOf (knot s) := by
  refine ⟨fun _ t => (vertProj_curve s t).symm, fun i j u v h hsame => ?_⟩
  obtain ⟨hv, -, hg, -⟩ := shadow_double h fun hm => hsame ⟨Subsingleton.elim i j, hm⟩
  show gain s (sin u) = 0 ∧ 0 < cos u ↔ cos v < cos u
  rw [hv]
  exact ⟨fun h => by linarith [h.2], fun h => ⟨hg, by linarith⟩⟩

/-- The projection of the curve has height at most one half where it moves. -/
theorem abs_height_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : sin t ≤ 1 / 2) :
    |cos t * gain s (sin t)| ≤ 1 / 2 := by
  obtain ⟨c, hc, e⟩ := gain_mem_segment hs (sin t)
  have hx := neg_one_le_sin t
  have h1 : |cos t * sin t| ≤ 1 / 2 := abs_le.2
    ⟨by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t + sin t)],
      by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t - sin t)]⟩
  have h2 : |cos t * (sin t / 8 + 1 / 4)| ≤ 1 / 2 := by
    rw [abs_mul]
    have := abs_cos_le_one t
    have h3 : |sin t / 8 + 1 / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |cos t| * |sin t / 8 + 1 / 4| ≤ 1 * (1 / 2) :=
          mul_le_mul this h3 (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  rw [e, abs_le]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  constructor <;> nlinarith [hc.1, hc.2]

end FoamCat.KinkFamily

end
