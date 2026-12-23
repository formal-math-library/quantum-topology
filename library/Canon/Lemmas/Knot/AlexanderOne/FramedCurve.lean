/-
Framed closed curves of Euclidean space, deformed through framed immersed curves.
-/
import Canon.Braid.BlackboardClosure
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Parity
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A knot with even framing deforms to the round circle with the vertical field

A framed curve is a closed curve of `ℝ³` with nonvanishing velocity and a field nowhere parallel
to it.  A knot with a field of even self-linking number is, by Alexander's theorem for framed
links, a closed braid with the vertical field, and its number `n` of strands is odd by the parity
of the writhe.  Its projection is deformed to the `n`-fold circle.  As `n = 2 m + 1`, the
`n`-fold circle with the vertical field is deformed through framed curves to the round circle:
the linear family between the two circles is lifted by a height proportional to `cos (m t)`, and
in the frame turning `m + 1` times its velocity stays in a fixed plane for each parameter.

## Main definitions

* `Knot.AlexanderOne.IsFramedFamily`: smooth families of framed curves.
* `Knot.AlexanderOne.IsFramedHomotopic`: deformability through framed curves.

## Main results

* `Knot.AlexanderOne.exists_odd_isFramedHomotopic_circleCurve`: a knot of even self-linking
  number deforms to a multiple circle of odd degree with the vertical field.
* `Knot.AlexanderOne.isFramedHomotopic_circle_of_selfLinking_even`: it deforms to the round
  circle with the vertical field.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Real Function

noncomputable section

namespace Knot.AlexanderOne

/-- A smooth family of framed closed curves: curves with period `2π` and fields along them which
are nowhere parallel to the velocity. -/
structure IsFramedFamily (Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curves depend smoothly on both parameters. -/
  contDiff_curve : ContDiff ℝ ∞ (uncurry Γ)
  /-- The fields depend smoothly on both parameters. -/
  contDiff_field : ContDiff ℝ ∞ (uncurry W)
  /-- The curves are closed. -/
  periodic_curve : ∀ s, Periodic (Γ s) (2 * π)
  /-- The fields are periodic. -/
  periodic_field : ∀ s, Periodic (W s) (2 * π)
  /-- The fields are nowhere parallel to the velocities. -/
  cross_ne_zero : ∀ s t, cross (deriv (Γ s) t) (W s t) ≠ 0

/-- Two framed curves are joined by a smooth family of framed curves, constant near the ends. -/
def IsFramedHomotopic (c w c' w' : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ Γ W, IsFramedFamily Γ W ∧ (∀ s ≤ 0, Γ s = c ∧ W s = w) ∧ ∀ s, 1 ≤ s → Γ s = c' ∧ W s = w'

variable {c w c' w' c'' w'' : ℝ → EuclideanSpace ℝ (Fin 3)}
  {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A smooth family on the unit interval joins its two ends. -/
theorem isFramedHomotopic_of_family (hΓ : ContDiff ℝ ∞ (uncurry Γ))
    (hW : ContDiff ℝ ∞ (uncurry W)) (hpΓ : ∀ s, Periodic (Γ s) (2 * π))
    (hpW : ∀ s, Periodic (W s) (2 * π))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, cross (deriv (Γ s) t) (W s t) ≠ 0)
    (h0 : Γ 0 = c ∧ W 0 = w) (h1 : Γ 1 = c' ∧ W 1 = w') : IsFramedHomotopic c w c' w' := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (smoothTransition p.1, p.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun s => Γ (smoothTransition s), fun s => W (smoothTransition s),
    ⟨hΓ.comp hφ, hW.comp hφ, fun s => hpΓ _, fun s => hpW _, fun s t => h _
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ t⟩, fun s hs => ?_, fun s hs => ?_⟩
  · simpa [smoothTransition.zero_of_nonpos hs] using h0
  · simpa [smoothTransition.one_of_one_le hs] using h1

/-- Deformability is symmetric. -/
theorem IsFramedHomotopic.symm (h : IsFramedHomotopic c w c' w') :
    IsFramedHomotopic c' w' c w := by
  obtain ⟨Γ, W, hF, h0, h1⟩ := h
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact ⟨fun s => Γ (1 - s), fun s => W (1 - s), ⟨hF.1.comp hφ, hF.2.comp hφ,
    fun s => hF.3 _, fun s => hF.4 _, fun s t => hF.5 _ t⟩,
    fun s hs => h1 _ (by linarith), fun s hs => h0 _ (by linarith)⟩

/-- Deformability is transitive. -/
theorem IsFramedHomotopic.trans (h : IsFramedHomotopic c w c' w')
    (h' : IsFramedHomotopic c' w' c'' w'') : IsFramedHomotopic c w c'' w'' := by
  obtain ⟨Γ, W, hF, h0, h1⟩ := h
  obtain ⟨Γ', W', hF', h0', h1'⟩ := h'
  have hc : ContDiff ℝ ∞ c' := by
    have := hF'.1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    convert this using 1
    exact funext fun t => (congrFun (h0' 0 le_rfl).1 t).symm
  have hw : ContDiff ℝ ∞ w' := by
    have := hF'.2.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    convert this using 1
    exact funext fun t => (congrFun (h0' 0 le_rfl).2 t).symm
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1, p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1 - 1, p.2) :=
    ((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd
  set A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => Γ (2 * s) t + Γ' (2 * s - 1) t - c' t with hA
  set B : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => W (2 * s) t + W' (2 * s - 1) t - w' t with hB
  have hlo : ∀ s, 2 * s ≤ 1 → A s = Γ (2 * s) ∧ B s = W (2 * s) := fun s hs => by
    obtain ⟨e1, e2⟩ := h0' (2 * s - 1) (by linarith)
    constructor <;> funext t <;> simp [hA, hB, e1, e2]
  have hhi : ∀ s, 1 ≤ 2 * s → A s = Γ' (2 * s - 1) ∧ B s = W' (2 * s - 1) := fun s hs => by
    obtain ⟨e1, e2⟩ := h1 (2 * s) (by linarith)
    constructor <;> funext t <;> simp [hA, hB, e1, e2]
  refine ⟨A, B, ⟨((hF.1.comp hφ).add (hF'.1.comp hψ)).sub (hc.comp contDiff_snd),
    ((hF.2.comp hφ).add (hF'.2.comp hψ)).sub (hw.comp contDiff_snd), fun s => ?_, fun s => ?_,
    fun s t => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [(hlo s hs).1]; exact hF.3 _
    · rw [(hhi s hs).1]; exact hF'.3 _
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [(hlo s hs).2]; exact hF.4 _
    · rw [(hhi s hs).2]; exact hF'.4 _
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [(hlo s hs).1, (hlo s hs).2]; exact hF.5 _ t
    · rw [(hhi s hs).1, (hhi s hs).2]; exact hF'.5 _ t
  · rw [(hlo s (by linarith)).1, (hlo s (by linarith)).2]; exact h0 _ (by linarith)
  · rw [(hhi s (by linarith)).1, (hhi s (by linarith)).2]; exact h1' _ (by linarith)

/-- The cross product of vectors of which the second is no multiple of the first is not zero. -/
theorem cross_ne_zero_of_forall_ne_smul {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : ∀ a : ℝ, y ≠ a • x) : cross x y ≠ 0 := fun h0 => by
  have e := cross_cross_self x y
  rw [h0] at e
  have e' : ⟪x, x⟫_ℝ • y = ⟪x, y⟫_ℝ • x := by
    have hz : cross x (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; fin_cases i <;> simp [cross]
    rw [hz] at e
    exact (sub_eq_zero.1 e.symm).symm
  refine h (⟪x, y⟫_ℝ / ⟪x, x⟫_ℝ) ?_
  rw [div_eq_inv_mul, mul_smul, ← e', smul_smul, inv_mul_cancel₀ (inner_self_ne_zero.2 hx),
    one_smul]

/-- Orthogonal nonzero vectors have nonzero cross product. -/
theorem cross_ne_zero_of_inner_eq_zero {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ⟪x, y⟫_ℝ = 0) : cross x y ≠ 0 := fun h0 => by
  have e := inner_cross_cross x y
  rw [h0, h, inner_zero_left] at e
  simp at e
  exact e.elim hx hy

/-- Isotopic framed knots deform into one another through framed curves. -/
theorem isFramedHomotopic_of_isotopicB {K L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB L) :
    IsFramedHomotopic (K.toFun 0) (K.framing 0) (L.toFun 0) (L.framing 0) := by
  obtain ⟨G, hG, hGf, h0, h1⟩ := h
  exact isFramedHomotopic_of_family (Γ := fun s t => (G s).toFun 0 t)
    (W := fun s t => (G s).framing 0 t) (hG 0) (hGf 0) (fun s => (G s).toLink.periodic 0)
    (fun s => (G s).periodic_framing 0)
    (fun s _ t => cross_ne_zero_of_forall_ne_smul ((G s).toLink.deriv_ne_zero 0 t)
      fun a => (G s).not_tangent 0 t a)
    ⟨by rw [← h0], by rw [← h0]⟩ ⟨by rw [← h1], by rw [← h1]⟩

/-- The vertical unit vector. -/
def vert : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The horizontal circle of radius one run `n` times. -/
def circleCurve (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (n * t), sin (n * t), 0]

/-- A smooth curve given by its coordinates. -/
theorem contDiff_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [by simpa using hf, by simpa using hg, by simpa using hh]

/-- The velocity of a curve given by its coordinates. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', h'] t := by
  have : HasDerivAt (fun p => ![f p, g p, h p]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    this

/-- `2π` is a period of the sine and cosine of an integral multiple. -/
theorem cos_sin_mul_add_two_pi (n : ℕ) (t : ℝ) :
    cos (n * (t + 2 * π)) = cos (n * t) ∧ sin (n * (t + 2 * π)) = sin (n * t) := by
  constructor <;> rw [mul_add] <;> simp [cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The velocity of a multiple circle. -/
theorem hasDerivAt_circleCurve (n : ℕ) (t : ℝ) :
    HasDerivAt (circleCurve n) !₂[-sin (n * t) * n, cos (n * t) * n, 0] t := by
  have hl : HasDerivAt (fun u : ℝ => (n : ℝ) * u) n t := by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  exact hasDerivAt_vec hl.cos hl.sin (hasDerivAt_const t (0 : ℝ))

/-- The vertical field is nowhere parallel to a multiple circle. -/
theorem cross_deriv_circleCurve_ne_zero {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    cross (deriv (circleCurve n) t) (a • vert) ≠ 0 := by
  rw [(hasDerivAt_circleCurve n t).deriv]
  intro h0
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  simp [cross, vert, ha, hn.ne'] at e0 e1
  nlinarith [sin_sq_add_cos_sq ((n : ℝ) * t)]

/-- A curve winding `p` times around the axis with the vertical field deforms to the `p`-fold
circle. -/
theorem isFramedHomotopic_circleCurve {p : ℕ} (hp : 0 < p) {r z : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z) (hrp : Periodic r (2 * π))
    (hzp : Periodic z (2 * π)) (hpos : ∀ t, 0 < r t)
    (hc : ∀ t, c t = !₂[r t * cos (p * t), r t * sin (p * t), z t]) :
    IsFramedHomotopic c (fun _ => vert) (circleCurve p) fun _ => vert := by
  refine isFramedHomotopic_of_family
    (Γ := fun s t => !₂[((1 - s) * r t + s) * cos (p * t), ((1 - s) * r t + s) * sin (p * t),
      (1 - s) * z t]) (W := fun _ _ => vert) ?_ contDiff_const (fun s t => ?_) (fun _ _ => rfl)
    ?_ ⟨funext fun t => ?_, rfl⟩ ⟨funext fun t => ?_, rfl⟩
  · refine contDiff_vec ?_ ?_ ((contDiff_const.sub contDiff_fst).mul (hz.comp contDiff_snd)) <;>
      refine (((contDiff_const.sub contDiff_fst).mul (hr.comp contDiff_snd)).add
        contDiff_fst).mul ?_
    exacts [contDiff_cos.comp (contDiff_const.mul contDiff_snd),
      contDiff_sin.comp (contDiff_const.mul contDiff_snd)]
  · obtain ⟨e1, e2⟩ := cos_sin_mul_add_two_pi p t
    show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = !₂[_, _, _]
    rw [hrp t, hzp t, e1, e2]
  · intro s hs t h0
    have hR : 0 < (1 - s) * r t + s := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hpos t
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (hpos t).le]
    obtain ⟨r', hr'⟩ : ∃ r', HasDerivAt r r' t :=
      ⟨_, (hr.differentiable (by norm_num) t).hasDerivAt⟩
    obtain ⟨z', hz'⟩ : ∃ z', HasDerivAt z z' t :=
      ⟨_, (hz.differentiable (by norm_num) t).hasDerivAt⟩
    have hR' : HasDerivAt (fun u => (1 - s) * r u + s) ((1 - s) * r') t :=
      (hr'.const_mul (1 - s)).add_const s
    have hl : HasDerivAt (fun u : ℝ => (p : ℝ) * u) p t := by
      simpa using (hasDerivAt_id t).const_mul (p : ℝ)
    have hd := hasDerivAt_vec (hR'.mul hl.cos) (hR'.mul hl.sin) (hz'.const_mul (1 - s))
    erw [hd.deriv] at h0
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
    simp [cross, vert] at e0 e1
    have f : ((1 - s) * r t + s) * p = 0 := by
      linear_combination cos ((p : ℝ) * t) * e0 + sin ((p : ℝ) * t) * e1 -
        ((1 - s) * r t + s) * p * sin_sq_add_cos_sq ((p : ℝ) * t)
    exact (mul_pos hR (show (0 : ℝ) < p by exact_mod_cast hp)).ne' f
  · simp [hc]
  · simp [circleCurve]

/-- A positive multiple of the vertical field deforms to the vertical field. -/
theorem isFramedHomotopic_smul_vert (p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    IsFramedHomotopic (circleCurve p) (fun _ => a • vert) (circleCurve p) fun _ => vert := by
  refine isFramedHomotopic_of_family (Γ := fun _ => circleCurve p)
    (W := fun s _ => ((1 - s) * a + s) • vert) ?_ ?_ (fun _ t => ?_) (fun _ _ => rfl)
    (fun s hs t => ?_) ⟨rfl, by simp⟩ ⟨rfl, by simp⟩
  · exact contDiff_vec (contDiff_cos.comp (contDiff_const.mul contDiff_snd))
      (contDiff_sin.comp (contDiff_const.mul contDiff_snd)) contDiff_const
  · exact (((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).smul
      contDiff_const
  · obtain ⟨e1, e2⟩ := cos_sin_mul_add_two_pi p t
    simp [circleCurve, e1, e2]
  · refine cross_deriv_circleCurve_ne_zero hp (ne_of_gt ?_) t
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) ha.le]

/-- The vertical field along the round circle deforms to its opposite. -/
theorem isFramedHomotopic_neg_vert :
    IsFramedHomotopic (circleCurve 1) (fun _ => -vert) (circleCurve 1) fun _ => vert := by
  refine isFramedHomotopic_of_family (Γ := fun _ => circleCurve 1)
    (W := fun s t => !₂[cos t * sin (π * s), sin t * sin (π * s), -cos (π * s)]) ?_ ?_
    (fun _ t => ?_) (fun s t => ?_) (fun s _ t => ?_) ⟨rfl, ?_⟩ ⟨rfl, ?_⟩
  · exact contDiff_vec (contDiff_cos.comp (contDiff_const.mul contDiff_snd))
      (contDiff_sin.comp (contDiff_const.mul contDiff_snd)) contDiff_const
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => π * p.1 := contDiff_const.mul contDiff_fst
    exact contDiff_vec ((contDiff_cos.comp contDiff_snd).mul (contDiff_sin.comp hs))
      ((contDiff_sin.comp contDiff_snd).mul (contDiff_sin.comp hs))
      (contDiff_cos.comp hs).neg
  · simp [circleCurve]
  · simp
  · rw [(hasDerivAt_circleCurve 1 t).deriv]
    refine cross_ne_zero_of_inner_eq_zero (fun h => ?_) (fun h => ?_) ?_
    · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at e0 e1
      nlinarith [sin_sq_add_cos_sq t]
    · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp at e0 e1 e2
      have e3 : sin (π * s) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (π * s)]
      rcases e0 with e0 | e0
      · rcases e1 with e1 | e1
        · nlinarith [sin_sq_add_cos_sq t]
        · simp [e1] at e3
      · simp [e0] at e3
    · rw [inner_eq_three]
      simp
      ring
  · funext t
    ext i
    fin_cases i <;> simp [vert]
  · funext t
    ext i
    fin_cases i <;> simp [vert]

/-- **The lifted linear family.**  The `(2 m + 1)`-fold circle with the vertical field deforms to
the round circle with the vertical field. -/
theorem isFramedHomotopic_circle_odd (m : ℕ) :
    IsFramedHomotopic (circleCurve (2 * m + 1)) (fun _ => vert) (circleCurve 1) fun _ => vert := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact isFramedHomotopic_of_family (Γ := fun _ => circleCurve 1) (W := fun _ _ => vert)
      (contDiff_vec (contDiff_cos.comp (contDiff_const.mul contDiff_snd))
        (contDiff_sin.comp (contDiff_const.mul contDiff_snd)) contDiff_const)
      contDiff_const (fun _ t => by simp [circleCurve]) (fun _ _ => rfl)
      (fun _ _ t => by simpa using cross_deriv_circleCurve_ne_zero one_pos one_ne_zero t)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  set n : ℕ := 2 * m + 1 with hn
  set b : ℝ → ℝ := fun s => s * (1 - s) with hb
  set B : ℝ → ℝ := fun s => (1 - s) * n - s with hB
  refine ((isFramedHomotopic_smul_vert n (by omega)
    (show (0 : ℝ) < n by positivity)).symm).trans (IsFramedHomotopic.trans ?_
      isFramedHomotopic_neg_vert)
  refine isFramedHomotopic_of_family
    (Γ := fun s t => !₂[(1 - s) * cos (n * t) + s * cos t, (1 - s) * sin (n * t) + s * sin t,
      -(b s * cos (m * t))])
    (W := fun s t => !₂[b s * m * cos ((m + 1 : ℕ) * t), b s * m * sin ((m + 1 : ℕ) * t), B s])
    ?_ ?_ (fun s t => ?_) (fun s t => ?_) (fun s hs t => ?_) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · simp only [hb]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
    have h2 : ∀ k : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => k * p.2 := fun k =>
      contDiff_const.mul contDiff_snd
    exact contDiff_vec
      ((h1.mul (contDiff_cos.comp (h2 _))).add
        (contDiff_fst.mul (contDiff_cos.comp contDiff_snd)))
      ((h1.mul (contDiff_sin.comp (h2 _))).add
        (contDiff_fst.mul (contDiff_sin.comp contDiff_snd)))
      ((contDiff_fst.mul h1).mul (contDiff_cos.comp (h2 _))).neg
  · simp only [hb, hB]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (1 - p.1) * m :=
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul contDiff_const
    exact contDiff_vec (h1.mul (contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
      (h1.mul (contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).sub contDiff_fst)
  · obtain ⟨e1, e2⟩ := cos_sin_mul_add_two_pi n t
    simp only [e1, e2, cos_add_two_pi, sin_add_two_pi, (cos_sin_mul_add_two_pi m t).1]
  · obtain ⟨e1, e2⟩ := cos_sin_mul_add_two_pi (m + 1) t
    simp only [e1, e2]
  · have hl : ∀ k : ℝ, HasDerivAt (fun u : ℝ => k * u) k t := fun k => by
      simpa using (hasDerivAt_id t).const_mul k
    have hd := hasDerivAt_vec
      (((hl n).cos.const_mul (1 - s)).add ((hasDerivAt_cos t).const_mul s))
      (((hl n).sin.const_mul (1 - s)).add ((hasDerivAt_sin t).const_mul s))
      ((hl m).cos.const_mul (b s)).neg
    erw [hd.deriv]
    set k : ℝ := ((m + 1 : ℕ) : ℝ) * t with hk
    have hnt : (n : ℝ) * t = k + (m : ℝ) * t := by rw [hk, hn]; push_cast; ring
    have ht : t = k - (m : ℝ) * t := by rw [hk]; push_cast; ring
    have cn : cos ((n : ℝ) * t) = cos k * cos (m * t) - sin k * sin (m * t) := by
      rw [hnt, cos_add]
    have sn : sin ((n : ℝ) * t) = sin k * cos (m * t) + cos k * sin (m * t) := by
      rw [hnt, sin_add]
    have c1 : cos t = cos k * cos (m * t) + sin k * sin (m * t) := by
      conv_lhs => rw [ht, cos_sub]
    have s1 : sin t = sin k * cos (m * t) - cos k * sin (m * t) := by
      conv_lhs => rw [ht, sin_sub]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by positivity
    have hA : 0 < (1 - s) * n + s := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hn'
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hn'.le]
    have hbB : b s = 0 → B s ≠ 0 := fun h => by
      rcases mul_eq_zero.1 h with h | h
      · simp [hB, h, hn'.ne']
      · simp [hB, show s = 1 by linarith]
    have hk1 := sin_sq_add_cos_sq k
    have hm1 := sin_sq_add_cos_sq ((m : ℝ) * t)
    refine cross_ne_zero_of_inner_eq_zero (fun h => ?_) (fun h => ?_) ?_
    · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e0 e1 e2
      rw [sn, s1] at e0
      rw [cn, c1] at e1
      have f1 : ((1 - s) * n + s) * cos (m * t) = 0 := by
        linear_combination (-sin k) * e0 + cos k * e1 - ((1 - s) * n + s) * cos (m * t) * hk1
      have f2 : B s * sin (m * t) = 0 := by
        simp only [hB]
        linear_combination (-cos k) * e0 - sin k * e1 -
          ((1 - s) * n - s) * sin (m * t) * hk1
      have f3 : b s * m * sin (m * t) = 0 := by linear_combination e2
      have hc0 : cos ((m : ℝ) * t) = 0 := (mul_eq_zero.1 f1).resolve_left hA.ne'
      have hs0 : sin ((m : ℝ) * t) ≠ 0 := fun h' => by rw [hc0, h'] at hm1; norm_num at hm1
      exact hbB ((mul_eq_zero.1 ((mul_eq_zero.1 f3).resolve_right hs0)).resolve_right hm'.ne')
        ((mul_eq_zero.1 f2).resolve_right hs0)
    · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e0 e1 e2
      have f : b s * m = 0 := by
        linear_combination cos k * e0 + sin k * e1 - b s * m * hk1
      exact hbB ((mul_eq_zero.1 f).resolve_right hm'.ne') e2
    · rw [inner_eq_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [sn, s1, cn, c1]
      simp only [hB]
      linear_combination (-(b s * m * sin ((m : ℝ) * t) * ((1 - s) * n - s))) * hk1
  · funext t; simp [circleCurve, hb]
  · funext t
    ext i
    fin_cases i <;> simp [hb, hB, vert]
  · funext t; simp [circleCurve, hb]
  · funext t
    ext i
    fin_cases i <;> simp [hb, hB, vert]

/-- **A knot with even framing is a closed braid on an odd number of strands with the vertical
field.**  It deforms through framed curves to an odd multiple circle with the vertical field. -/
theorem exists_odd_isFramedHomotopic_circleCurve (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    {z : ℤ} (hK : K.IsSelfLinkingNumber z) (hz2 : Even z) :
    ∃ n : ℕ, Odd n ∧
      IsFramedHomotopic (K.toFun 0) (K.framing 0) (circleCurve n) fun _ => vert := by
  -- the knot is braided about the axis, and the twists of its field become kinks
  obtain ⟨L₁, h01, hbr⟩ := K.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := K.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨N, w, C₀, hC₀, hcb, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  set C := Braid.upright C₀ hC₀
  have hb : C.IsBlackboard := Braid.isBlackboard_upright C₀ hC₀
  have hiso : C.IsotopicB K := (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))).symm
  have hβ : Braid.IsBlackboardClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) K :=
    ⟨w, C, rfl, hcb, hb, hiso⟩
  have hodd : Odd N := by
    have hcard : Fintype.card (Braid.closureDiagram w).Component = 1 :=
      Diagram.PD.IsDiagramOfSphere.card_component hcb.isDiagramOf.toSphere
    -- the writhe of the word is the one entry of the linking matrix, so it is even
    have hwr : Even (Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum N (Braid.BraidGroup.mk N (FreeGroup.mk w)))) := by
      rw [← Braid.writhe_closureOrientation, ← Braid.sum_sum_linking_eq_writhe]
      refine Finset.even_sum _ fun a _ => Finset.even_sum _ fun b _ => ?_
      have : Subsingleton (Braid.closureDiagram w).Component :=
        Fintype.card_le_one_iff_subsingleton.1 hcard.le
      rw [Subsingleton.elim b a]
      rcases Braid.linkingMatrix_closureDiagram_self_eq (z := z) hβ (fun i => by
        rw [Subsingleton.elim i 0, FramedLink.component_zero]; exact hK) a with h | h
      · change (Braid.closureDiagram w).linking (Braid.closureOrientation w) a a = 0 at h
        exact h ▸ Even.zero
      · change (Braid.closureDiagram w).linking (Braid.closureOrientation w) a a = z at h
        exact h ▸ hz2
    rw [Braid.BraidGroup.toAdd_exponentSum_mk] at hwr
    have h2 : w.length = (w.countP fun x => x.2 = true) + (w.countP fun x => x.2 = false) := by
      rw [List.length_eq_countP_add_countP (fun x : Fin (N - 1) × Bool => x.2 = true) (l := w)]
      congr 1
      refine List.countP_congr fun x _ => ?_
      simp
    have h3 := Braid.even_numCycles_toPerm_add w
    rw [Diagram.PD.card_component, Braid.numComponents_closureDiagram] at hcard
    rw [hcard] at h3
    rw [Int.even_iff] at hwr
    rw [Nat.even_iff] at h3
    rw [Nat.odd_iff]
    omega
  obtain ⟨f, hf⟩ := hcb
  set p := minimalPeriod (Braid.strandPerm w) (f 0) with hp
  have hper : IsPeriodicPt (Braid.strandPerm w) (orderOf
      (Braid.strandPerm w)) (f 0) := by
    show (⇑(Braid.strandPerm w))^[_] (f 0) = f 0
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hp0 : 0 < p := hper.minimalPeriod_pos (orderOf_pos _)
  -- the single cycle contains every slot
  have hpN : p = N := by
    have hbij : Bijective fun i : Fin p => (⇑(Braid.strandPerm w))^[i] (f 0) := by
      refine ⟨fun i j h => Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2 h), fun k => ?_⟩
      obtain ⟨c, hc, -⟩ := hf.1 k
      rw [Subsingleton.elim c 0] at hc
      obtain ⟨i, -, hi⟩ := hc.exists_pow_eq'
      refine ⟨⟨i % p, Nat.mod_lt _ hp0⟩, ?_⟩
      show (⇑(Braid.strandPerm w))^[i % p] (f 0) = k
      rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
      exact hi
    simpa using Fintype.card_of_bijective hbij
  set P : ℝ → ℝ × ℝ := fun t => Braid.ClosedBraid.strandPos w (f 0) (p * t) with hP
  have hC : ∀ t, C.toFun 0 t = !₂[(P t).1 * cos (p * t), (P t).1 * sin (p * t), (P t).2] :=
    fun t => hf.2 0 t
  have hr : (fun t => (P t).1) =
      fun t => C.toFun 0 t 0 * cos (p * t) + C.toFun 0 t 1 * sin (p * t) := by
    funext t
    rw [hC]
    simp
    linear_combination -(P t).1 * sin_sq_add_cos_sq ((p : ℝ) * t)
  have hz : (fun t => (P t).2) = fun t => C.toFun 0 t 2 := by funext t; rw [hC]; simp
  have hCd := contDiff_euclidean.1 (C.toLink.contDiff 0)
  refine ⟨p, hpN ▸ hodd, (isFramedHomotopic_of_isotopicB hiso.symm).trans ?_⟩
  have hbv : C.framing 0 = fun _ => vert := funext fun t => by
    rw [hb 0 t]
    ext i
    fin_cases i <;> simp [vert]
  rw [hbv]
  refine isFramedHomotopic_circleCurve hp0 (r := fun t => (P t).1) (z := fun t => (P t).2)
    ?_ ?_ (fun t => ?_) (fun t => ?_) (fun t => Braid.IsClosedBraidFrom.strandPos_fst_pos w _ _) hC
  · rw [hr]
    exact ((hCd 0).mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      ((hCd 1).mul (contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · rw [hz]; exact hCd 2
  · show (P (t + 2 * π)).1 = (P t).1
    rw [congrFun hr (t + 2 * π), congrFun hr t]
    obtain ⟨e1, e2⟩ := cos_sin_mul_add_two_pi p t
    rw [C.toLink.periodic 0 t, e1, e2]
  · show (P (t + 2 * π)).2 = (P t).2
    rw [congrFun hz (t + 2 * π), congrFun hz t, C.toLink.periodic 0 t]

/-- **A knot with even framing deforms to the round circle with the vertical field.**  Framed
immersed curves only see the parity of the framing. -/
theorem isFramedHomotopic_circle_of_selfLinking_even
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {z : ℤ} (hK : K.IsSelfLinkingNumber z)
    (hz2 : Even z) :
    IsFramedHomotopic (circleCurve 1) (fun _ => vert) (K.toFun 0) (K.framing 0) := by
  obtain ⟨n, ⟨m, rfl⟩, h⟩ := exists_odd_isFramedHomotopic_circleCurve K hK hz2
  exact (h.trans (isFramedHomotopic_circle_odd m)).symm

end Knot.AlexanderOne
