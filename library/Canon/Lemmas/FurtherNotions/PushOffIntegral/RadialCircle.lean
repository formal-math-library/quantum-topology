/-
The round unknot with its radial framing: the limit of `Z(K, K_ε)` is not the framed Kontsevich
integral.
-/
import Canon.Kontsevich.Framed
import Canon.Kontsevich.PreliminaryFramed
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.FurtherNotions.PushOffIntegral.MeasurableDiagram

/-!
# The round unknot with its radial framing

The copies of the round circle in a vertical plane along its radial framing are the concentric
circles.  At every height all pairs of a point of the circle and a point of the copy have the same
weight, so the coefficient of a diagram with two chords in `Z(K, K_ε)` is the integral of a real
function, with the number of the pairings of this diagram as a factor.  For two crossing chords this
number is zero at heights of different signs, and it is positive at heights close to each other.

## Main definitions

* `Kontsevich.PushOff.radialRound`: the framed knot.
* `Kontsevich.PushOff.levelForm`: the weight of the pairs of a level.
* `Kontsevich.PushOff.pairingCount`: the number of the pairings with a given diagram.

## Main results

* `Kontsevich.PushOff.isRegularLevel_radialRound_iff`, `Kontsevich.PushOff.isPair_radialRound_iff`:
  the regular levels and their pairs.
* `Kontsevich.PushOff.finsum_pairings`: the sum over the pairings with a given diagram.
* `Kontsevich.PushOff.pairingCount_eq_zero`, `Kontsevich.PushOff.one_le_pairingCount`: the numbers
  of the crossing pairings.
-/

open scoped Manifold ContDiff
open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich.PushOff

/-! ### The framed knot and its copies -/

/-- The radius of the round circle is nowhere tangent to it. -/
theorem roundCurve_not_tangent (s c : ℝ) : roundCurve s ≠ c • deriv roundCurve s := by
  rw [(hasDerivAt_roundCurve s).deriv]
  intro h
  have e0 : Real.cos s = c * -Real.sin s := congrFun (congrArg WithLp.ofLp h) 0
  have e2 : Real.sin s = c * Real.cos s := congrFun (congrArg WithLp.ofLp h) 2
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : Real.sin s ^ 2 + Real.cos s ^ 2 = 0 := by
    calc Real.sin s ^ 2 + Real.cos s ^ 2
        = Real.sin s * (c * Real.cos s) + Real.cos s * (c * -Real.sin s) := by
          rw [← e0, ← e2]; ring
      _ = 0 := by ring
  linarith

/-- The round unknot `s ↦ (cos s, 0, sin s)` with its radial framing: the vector of the framing at
a point is the radius of the circle at this point. -/
def radialRound : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.withFraming roundUnknot (fun _ => roundCurve) (fun _ => contDiff_roundCurve)
    (fun _ => periodic_roundCurve) fun _ s c => roundCurve_not_tangent s c

/-- The points of the round circle have norm one. -/
theorem norm_roundCurve (s : ℝ) : ‖roundCurve s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, roundCurve_apply_zero, roundCurve_apply_one,
    roundCurve_apply_two]
  linarith [Real.sin_sq_add_cos_sq s]

/-- The copy of the framed knot at the distance `ε` is the concentric circle of radius `1 + ε`. -/
theorem copy_radialRound (ε : ℝ) :
    preliminaryFramedIntegral.copy radialRound ε = fun s => (1 + ε) • roundCurve s := by
  funext s
  show roundCurve s + (ε / ‖roundCurve s‖) • roundCurve s = (1 + ε) • roundCurve s
  rw [norm_roundCurve, div_one, add_smul, one_smul]

/-- The height of the circle. -/
theorem height_radialRound :
    preliminaryFramedIntegral.height (radialRound.toFun 0) = Real.sin := rfl

/-- The height of the copy. -/
theorem height_copy_radialRound (ε : ℝ) :
    preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy radialRound ε) =
      fun s => (1 + ε) * Real.sin s := by
  rw [copy_radialRound]
  rfl

/-- The complex coordinate of the circle. -/
theorem planar_radialRound :
    preliminaryFramedIntegral.planar (radialRound.toFun 0) = fun s => ((Real.cos s : ℝ) : ℂ) := by
  funext s
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    rfl

/-- The complex coordinate of the copy. -/
theorem planar_copy_radialRound (ε : ℝ) :
    preliminaryFramedIntegral.planar (preliminaryFramedIntegral.copy radialRound ε) =
      fun s => (((1 + ε) * Real.cos s : ℝ) : ℂ) := by
  rw [copy_radialRound]
  funext s
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    show (1 + ε) * (0 : ℝ) = 0
    rw [mul_zero]

/-- The regular levels of the circle and its copy are the heights strictly between the least and
the greatest height of the copy, other than the two critical heights of the circle. -/
theorem isRegularLevel_radialRound_iff {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel radialRound ε t ↔ |t| < 1 + ε ∧ |t| ≠ 1 := by
  have h0 : (0 : ℝ) < 1 + ε := by linarith
  have hd : ∀ s, deriv (fun s => (1 + ε) * Real.sin s) s = (1 + ε) * Real.cos s := fun s =>
    ((Real.hasDerivAt_sin s).const_mul _).deriv
  unfold preliminaryFramedIntegral.IsRegularLevel
  rw [height_copy_radialRound, height_radialRound]
  simp only [hd, Real.deriv_sin, abs_lt]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, ⟨s', hs'⟩⟩, hreg⟩
    refine ⟨⟨?_, ?_⟩, fun h1 => ?_⟩
    · rcases hs with h | h
      · linarith [Real.neg_one_le_sin s]
      · nlinarith [Real.neg_one_le_sin s]
    · rcases hs' with h | h
      · linarith [Real.sin_le_one s']
      · nlinarith [Real.sin_le_one s']
    · rcases (abs_eq one_pos.le).1 h1 with rfl | rfl
      · exact (hreg (Real.pi / 2)).1 Real.sin_pi_div_two Real.cos_pi_div_two
      · refine (hreg (-(Real.pi / 2))).1 (by rw [Real.sin_neg, Real.sin_pi_div_two]) ?_
        rw [Real.cos_neg, Real.cos_pi_div_two]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨⟨-(Real.pi / 2), Or.inr ?_⟩, ⟨Real.pi / 2, Or.inr ?_⟩⟩, fun s => ⟨fun hs hc => ?_,
      fun hs hc => ?_⟩⟩
    · rw [Real.sin_neg, Real.sin_pi_div_two]
      linarith
    · rw [Real.sin_pi_div_two]
      linarith
    · have h4 := Real.sin_sq_add_cos_sq s
      rw [hs, hc] at h4
      refine h3 ((sq_eq_sq₀ (abs_nonneg t) zero_le_one).1 ?_)
      rw [sq_abs]
      linarith
    · have hc' : Real.cos s = 0 := (mul_eq_zero.1 hc).resolve_left h0.ne'
      have h4 := Real.sin_sq_add_cos_sq s
      rw [hc'] at h4
      have h5 : t ^ 2 = (1 + ε) ^ 2 := by
        rw [← hs]
        nlinarith
      nlinarith

/-! ### The pairs of a level and their forms -/

/-- The weight of every pair of the level `t`: the coefficient of `dt` in `d log (z - z')`, with the
sign of the two points. -/
def levelForm (ε t : ℝ) : ℝ := t / (√(1 - t ^ 2) * √((1 + ε) ^ 2 - t ^ 2))

/-- A complex fraction with the two signs of its real terms. -/
theorem sign_mul_form {x y t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    (if x < 0 then (-1 : ℂ) else 1) * (if y < 0 then (-1 : ℂ) else 1) *
      (((-t / x : ℝ) - (-t / y : ℝ) : ℂ) / ((x : ℂ) - y)) = ((t / (|x| * |y|) : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hxy' : (x : ℂ) - y ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hxy)
  have h1 : ((-t / x : ℝ) - (-t / y : ℝ) : ℂ) / ((x : ℂ) - y) = t / (x * y) := by
    push_cast
    field_simp
    ring
  rw [h1]
  rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
  · rw [if_pos hx0, if_pos hy0, abs_of_neg hx0, abs_of_neg hy0]
    push_cast
    ring
  · rw [if_pos hx0, if_neg hy0.le.not_gt, abs_of_neg hx0, abs_of_pos hy0]
    push_cast
    field_simp
  · rw [if_neg hx0.le.not_gt, if_pos hy0, abs_of_pos hx0, abs_of_neg hy0]
    push_cast
    field_simp
  · rw [if_neg hx0.le.not_gt, if_neg hy0.le.not_gt, abs_of_pos hx0, abs_of_pos hy0]
    push_cast
    ring

/-- All pairs of a level have the same weight: the two signs and the form `d log (z - z')` of a
point of the circle and a point of the copy give `levelForm`, whichever points are chosen. -/
theorem weight_radialRound {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) {q : ℝ × ℝ}
    (hq : preliminaryFramedIntegral.IsPair radialRound ε t q) :
    preliminaryFramedIntegral.sign (radialRound.toFun 0) q.1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) q.2 *
      preliminaryFramedIntegral.pairForm radialRound ε q = (levelForm ε t : ℂ) := by
  obtain ⟨-, -, h1, h2⟩ := hq
  rw [height_radialRound] at h1
  rw [height_copy_radialRound] at h2
  have h0 : (0 : ℝ) < 1 + ε := by linarith
  have ht2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 ht
  have hd : ∀ s, deriv (fun s => (1 + ε) * Real.sin s) s = (1 + ε) * Real.cos s := fun s =>
    ((Real.hasDerivAt_sin s).const_mul _).deriv
  have hcK : ∀ s, deriv (fun s => ((Real.cos s : ℝ) : ℂ)) s = ((-Real.sin s : ℝ) : ℂ) := fun s =>
    ((Real.hasDerivAt_cos s).ofReal_comp).deriv
  have hcE : ∀ s, deriv (fun s => (((1 + ε) * Real.cos s : ℝ) : ℂ)) s =
      (((1 + ε) * -Real.sin s : ℝ) : ℂ) := fun s =>
    (((Real.hasDerivAt_cos s).const_mul _).ofReal_comp).deriv
  have e1 : Real.cos q.1 ^ 2 = 1 - t ^ 2 := by
    have := Real.sin_sq_add_cos_sq q.1
    rw [h1] at this
    linarith
  have e2 : ((1 + ε) * Real.cos q.2) ^ 2 = (1 + ε) ^ 2 - t ^ 2 := by
    have := Real.sin_sq_add_cos_sq q.2
    rw [← h2]
    nlinarith
  have hx : Real.cos q.1 ≠ 0 := by
    intro h
    rw [h] at e1
    linarith
  have hy : (1 + ε) * Real.cos q.2 ≠ 0 := by
    intro h
    rw [h] at e2
    nlinarith
  have hxy : Real.cos q.1 ≠ (1 + ε) * Real.cos q.2 := by
    intro h
    rw [← h, e1] at e2
    nlinarith
  have key := sign_mul_form (t := t) hx hy hxy
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, e1, e2] at key
  unfold levelForm
  rw [← key]
  unfold preliminaryFramedIntegral.sign preliminaryFramedIntegral.pairForm
    preliminaryFramedIntegral.slope
  rw [height_radialRound, height_copy_radialRound, planar_radialRound, planar_copy_radialRound]
  simp only [hd, hcK, hcE, Real.deriv_sin]
  congr 2
  · rw [← Complex.ofReal_div, ← Complex.ofReal_div, h1, mul_neg, show (1 + ε) * Real.sin q.2 = t
      from h2]

/-- The two points of a level of the circle: the rising point for `true`, the falling point for
`false`. -/
def foot (b : Bool) (t : ℝ) : ℝ := bif b then upFoot t else downFoot t

/-- The four pairs of the level `t`: a point of the circle and a point of its copy. -/
def levelPair (ε t : ℝ) (b : Bool × Bool) : ℝ × ℝ := (foot b.1 t, foot b.2 (t / (1 + ε)))

/-- The height of a copy at a parameter. -/
theorem abs_div_lt {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) : |t / (1 + ε)| < 1 := by
  have h0 : (0 : ℝ) < 1 + ε := by linarith
  rw [abs_div, abs_of_pos h0, div_lt_one h0]
  linarith

/-- The pairs of a level below one in absolute value are the four pairs `levelPair`. -/
theorem isPair_radialRound_iff {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) (q : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair radialRound ε t q ↔ ∃ b, q = levelPair ε t b := by
  have h0 : (0 : ℝ) < 1 + ε := by linarith
  have hiff : ∀ s, (1 + ε) * Real.sin s = t ↔ Real.sin s = t / (1 + ε) := fun s => by
    rw [eq_div_iff h0.ne', mul_comm]
  have hfoot : ∀ u : ℝ, |u| < 1 → ∀ b, (0 ≤ foot b u ∧ foot b u < 2 * Real.pi) ∧
      Real.sin (foot b u) = u := by
    intro u hu b
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    cases b
    · exact ⟨⟨(downFoot_pos h2).le, downFoot_lt_two_pi h1⟩, sin_downFoot h1.le h2.le⟩
    · exact ⟨⟨upFoot_nonneg h1, upFoot_lt_two_pi h2⟩, sin_upFoot h1.le h2.le⟩
  have hex : ∀ s u : ℝ, 0 ≤ s → s < 2 * Real.pi → Real.sin s = u → ∃ b, s = foot b u := by
    intro s u h1 h2 h3
    rcases eq_upFoot_or_eq_downFoot h1 h2 h3 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  unfold preliminaryFramedIntegral.IsPair
  rw [height_radialRound, height_copy_radialRound]
  simp only [hiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    obtain ⟨b, hb⟩ := hex _ _ h1 h2 h5
    obtain ⟨b', hb'⟩ := hex _ _ h3 h4 h6
    exact ⟨(b, b'), Prod.ext hb hb'⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨h1, h2⟩ := hfoot t ht b.1
    obtain ⟨h3, h4⟩ := hfoot _ (abs_div_lt hε ht) b.2
    exact ⟨h1, h3, h2, h4⟩

/-- The four pairs of a level are different. -/
theorem levelPair_injective {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) :
    Function.Injective (levelPair ε t) := by
  have hfoot : ∀ u : ℝ, |u| < 1 → ∀ b b', foot b u = foot b' u → b = b' := by
    intro u hu b b' h
    have h1 := upFoot_ne_downFoot (abs_lt.1 hu).1 (abs_lt.1 hu).2
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm h1
    · exact absurd h h1
    · rfl
  intro b b' h
  exact Prod.ext (hfoot _ ht _ _ (Prod.mk.inj h).1)
    (hfoot _ (abs_div_lt hε ht) _ _ (Prod.mk.inj h).2)

/-! ### The coefficient of a diagram with two chords -/

open Classical in
/-- The number of pairings at the two heights `τ` with the diagram `D`. -/
def pairingCount (ε : ℝ) (D : OnCircles 1) (τ : Fin 2 → ℝ) : ℝ :=
  ∑ b : Fin 2 → Bool × Bool,
    if preliminaryFramedIntegral.diagram (fun j => levelPair ε (τ j) (b j)) = D then 1 else 0

/-- The sum over the pairings with the diagram `D` at two heights. -/
theorem finsum_pairings {ε : ℝ} (hε : 0 < ε) (D : OnCircles 1) {τ : Fin 2 → ℝ}
    (hτ : ∀ j, |τ j| < 1) :
    (∑ᶠ P ∈ {P : Fin 2 → ℝ × ℝ |
          (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
            preliminaryFramedIntegral.diagram P = D},
        ∏ j, (preliminaryFramedIntegral.sign (radialRound.toFun 0) (P j).1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) (P j).2 *
          preliminaryFramedIntegral.pairForm radialRound ε (P j))) =
      ((pairingCount ε D τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) : ℝ) : ℂ) := by
  classical
  set f : (Fin 2 → Bool × Bool) → Fin 2 → ℝ × ℝ := fun b j => levelPair ε (τ j) (b j) with hf
  have hinj : Function.Injective f := fun b b' h =>
    funext fun j => levelPair_injective hε (hτ j) (congrFun h j)
  set B : Finset (Fin 2 → Bool × Bool) :=
    Finset.univ.filter fun b => preliminaryFramedIntegral.diagram (f b) = D with hB
  have hset : {P : Fin 2 → ℝ × ℝ |
      (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
        preliminaryFramedIntegral.diagram P = D} = f '' (B : Set (Fin 2 → Bool × Bool)) := by
    ext P
    simp only [isPair_radialRound_iff hε (hτ _), Set.mem_ofPred_eq, Set.mem_image, hB,
      Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      choose b hb using h1
      have hfb : f b = P := funext fun j => (hb j).symm
      exact ⟨b, by rw [hfb]; exact h2, hfb⟩
    · rintro ⟨b, h1, rfl⟩
      exact ⟨fun j => ⟨b j, rfl⟩, h1⟩
  rw [hset, finsum_mem_image (hinj.injOn), finsum_mem_coe_finset]
  have hterm : ∀ b ∈ B, ∏ j, (preliminaryFramedIntegral.sign (radialRound.toFun 0) (f b j).1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) (f b j).2 *
      preliminaryFramedIntegral.pairForm radialRound ε (f b j)) =
        ((levelForm ε (τ 0) * levelForm ε (τ 1) : ℝ) : ℂ) := by
    intro b _
    rw [Fin.prod_univ_two, weight_radialRound hε (hτ 0)
      ((isPair_radialRound_iff hε (hτ 0) _).2 ⟨b 0, rfl⟩), weight_radialRound hε (hτ 1)
      ((isPair_radialRound_iff hε (hτ 1) _).2 ⟨b 1, rfl⟩), Complex.ofReal_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, pairingCount]
  simp only [Finset.sum_boole]
  push_cast
  rfl

/-! ### Crossing chords -/

/-- The diagram with two crossing chords. -/
def cross : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The sine of a point of a level. -/
theorem sin_foot {t : ℝ} (ht : |t| < 1) (b : Bool) : Real.sin (foot b t) = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  cases b
  · exact sin_downFoot h1.le h2.le
  · exact sin_upFoot h1.le h2.le

/-- The points of a positive level are in the first half of the circle. -/
theorem foot_lt_pi {t : ℝ} (h0 : 0 < t) (b : Bool) : foot b t < Real.pi := by
  have h2 : 0 < Real.arcsin t := Real.arcsin_pos.2 h0
  have h3 := Real.arcsin_le_pi_div_two t
  cases b
  · show downFoot t < _
    unfold downFoot
    linarith
  · show upFoot t < _
    unfold upFoot
    rw [if_pos h0.le]
    linarith [Real.pi_pos]

/-- The points of a negative level are in the second half of the circle. -/
theorem pi_lt_foot {t : ℝ} (h0 : t < 0) (b : Bool) : Real.pi < foot b t := by
  have h2 : Real.arcsin t < 0 := Real.arcsin_lt_zero.2 h0
  have h3 := Real.neg_pi_div_two_le_arcsin t
  cases b
  · show _ < downFoot t
    unfold downFoot
    linarith
  · show _ < upFoot t
    unfold upFoot
    rw [if_neg h0.not_ge]
    linarith [Real.pi_pos]

/-- Feet of two chords whose heights, the heights on the copy being divided by its radius, are
four different numbers are different. -/
theorem feet_injective {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : ∀ j, |τ j| < 1)
    (h0 : ∀ j, τ j ≠ 0) (h01 : τ 0 ≠ τ 1) (h2 : τ 0 ≠ τ 1 / (1 + ε)) (h3 : τ 1 ≠ τ 0 / (1 + ε))
    (b : Fin 2 → Bool × Bool) (j : Fin 2) (s : Bool) (j' : Fin 2) (s' : Bool)
    (h : (bif s then (levelPair ε (τ j) (b j)).2 else (levelPair ε (τ j) (b j)).1) =
      bif s' then (levelPair ε (τ j') (b j')).2 else (levelPair ε (τ j') (b j')).1) :
    j = j' ∧ s = s' := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hsin : ∀ j s, Real.sin (bif s then (levelPair ε (τ j) (b j)).2
      else (levelPair ε (τ j) (b j)).1) = bif s then τ j / (1 + ε) else τ j := by
    intro j s
    cases s
    · exact sin_foot (hτ j) _
    · exact sin_foot (abs_div_lt hε (hτ j)) _
  have hs := congrArg Real.sin h
  rw [hsin, hsin] at hs
  have hself : ∀ j, τ j / (1 + ε) ≠ τ j := fun j hj => by
    rw [div_eq_iff h1ε.ne'] at hj
    have : τ j * ε = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h0 j h'
    · exact hε.ne' h'
  have hdiv : τ 0 / (1 + ε) ≠ τ 1 / (1 + ε) := fun hj => h01 (by
    rw [div_left_inj' h1ε.ne'] at hj
    exact hj)
  fin_cases j <;> fin_cases j' <;> cases s <;> cases s' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cond_true, cond_false] at hs
  · exact ⟨rfl, rfl⟩
  · exact absurd hs.symm (hself 0)
  · exact absurd hs (hself 0)
  · exact ⟨rfl, rfl⟩
  · exact absurd hs h01
  · exact absurd hs h2
  · exact absurd hs.symm h3
  · exact absurd hs hdiv
  · exact absurd hs.symm h01
  · exact absurd hs h3
  · exact absurd hs.symm h2
  · exact absurd hs.symm hdiv
  · exact ⟨rfl, rfl⟩
  · exact absurd hs.symm (hself 1)
  · exact absurd hs (hself 1)
  · exact ⟨rfl, rfl⟩

/-- No two chords at a positive and at a negative height cross. -/
theorem pairingCount_eq_zero {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : ∀ j, |τ j| < 1)
    (h0 : 0 < τ 0) (h1 : τ 1 < 0) : pairingCount ε cross τ = 0 := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  refine Finset.sum_eq_zero fun b _ => if_neg fun h => ?_
  have hinj := feet_injective hε hτ (b := b)
    (fun j => by fin_cases j; exacts [h0.ne', h1.ne]) (by linarith)
    ((div_neg_of_neg_of_pos h1 h1ε).trans h0).ne' (h1.trans (div_pos h0 h1ε)).ne
  have hlt : ∀ s, (bif s then (levelPair ε (τ 0) (b 0)).2 else (levelPair ε (τ 0) (b 0)).1) <
      Real.pi := by
    intro s
    cases s
    · exact foot_lt_pi h0 _
    · exact foot_lt_pi (div_pos h0 h1ε) _
  have hgt : ∀ s, Real.pi <
      bif s then (levelPair ε (τ 1) (b 1)).2 else (levelPair ε (τ 1) (b 1)).1 := by
    intro s
    cases s
    · exact pi_lt_foot h1 _
    · exact pi_lt_foot (div_neg_of_neg_of_pos h1 h1ε) _
  unfold preliminaryFramedIntegral.diagram cross at h
  rw [ofEndpoints_two_eq_cross_iff' hinj] at h
  have hmax := max_lt (hlt false) (hlt true)
  have hmin := lt_min (hgt false) (hgt true)
  have hmm := min_le_max (a := bif false then (levelPair ε (τ 0) (b 0)).2
    else (levelPair ε (τ 0) (b 0)).1) (b := bif true then (levelPair ε (τ 0) (b 0)).2
    else (levelPair ε (τ 0) (b 0)).1)
  rcases h with h | h
  · exact absurd (h.2.1.trans hmax) hmin.le.not_gt
  · exact absurd ((h.1.trans_le hmm).trans hmax) hmin.le.not_gt

/-- At two positive heights so close that the lower one, on the circle, lies above the upper one on
the copy, there are chords that cross. -/
theorem one_le_pairingCount {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : ∀ j, |τ j| < 1)
    (h1 : 0 < τ 1) (h01 : τ 1 < τ 0) (h2 : τ 0 / (1 + ε) < τ 1) :
    1 ≤ pairingCount ε cross τ := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have h0 : 0 < τ 0 := h1.trans h01
  have hle : τ 1 / (1 + ε) < τ 0 / (1 + ε) := div_lt_div_of_pos_right h01 h1ε
  have hasin : ∀ {x y : ℝ}, 0 < x → x < y → y < 1 → Real.arcsin x < Real.arcsin y :=
    fun hx hxy hy => Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hxy
  have hup : ∀ {x : ℝ}, 0 < x → upFoot x = Real.arcsin x := fun hx => if_pos hx.le
  set b : Fin 2 → Bool × Bool := fun _ => (true, true) with hb
  have hfeet : ∀ j s, (bif s then (levelPair ε (τ j) (b j)).2 else (levelPair ε (τ j) (b j)).1) =
      bif s then upFoot (τ j / (1 + ε)) else upFoot (τ j) := by
    intro j s
    cases s <;> rfl
  have hcr : preliminaryFramedIntegral.diagram (fun j => levelPair ε (τ j) (b j)) = cross := by
    have hinj := feet_injective hε hτ (b := b)
      (fun j => by fin_cases j; exacts [h0.ne', h1.ne']) h01.ne'
      (by linarith [hle.trans h2]) h2.ne'
    unfold preliminaryFramedIntegral.diagram cross
    rw [ofEndpoints_two_eq_cross_iff' hinj]
    simp only [hfeet, cond_true, cond_false]
    rw [hup h0, hup h1, hup (div_pos h0 h1ε), hup (div_pos h1 h1ε)]
    have e1 := hasin (div_pos h1 h1ε) hle (h2.trans (abs_lt.1 (hτ 1)).2)
    have e2 := hasin (div_pos h0 h1ε) h2 (abs_lt.1 (hτ 1)).2
    have e3 := hasin h1 h01 (abs_lt.1 (hτ 0)).2
    rw [min_eq_right (e2.trans e3).le, min_eq_right (e1.trans e2).le,
      max_eq_left (e2.trans e3).le, max_eq_left (e1.trans e2).le]
    exact Or.inr ⟨e1, e2, e3⟩
  refine le_trans ?_ (Finset.single_le_sum (fun b _ => by split_ifs <;> simp)
    (Finset.mem_univ b))
  rw [if_pos hcr]

end Kontsevich.PushOff
