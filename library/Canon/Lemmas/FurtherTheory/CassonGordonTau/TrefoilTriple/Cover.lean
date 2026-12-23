/-
The half-turn bundle maps onto the triple branched cover of the trefoil.
-/
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Bundle
import Canon.Lemmas.CassonGordon.Trefoil.CoverMap
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The bundle and the triple branched cover

With `p` the point `(2 x₀, x₁)` of the hexagonal torus and `ζ` the time, the triples
`(ζ², b ζ³ ℘′ p, a ζ² ℘ p)` solve `X³ + z² + w³ = 0` and are invariant under the deck
transformations.  Scaled onto the sphere they identify the bundle off the circle over the origin
with the triple cover of the sphere branched along the trefoil, off the branch circle.  Changing
the root between a square and a cube near a point carries the differential over from the double
cover.

## Main definitions

* `FurtherTheory.CassonGordonTau.Triple.Cover`, `FurtherTheory.CassonGordonTau.Triple.core`,
  `FurtherTheory.CassonGordonTau.Triple.coverPoint`.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.exists_coverDiffeomorph`: the identification.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective)
open Knot.CassonGordon
open Knot.CassonGordon.Hex (wp wpd coefZ coefW coefZ_ne_zero coefW_ne_zero weight weight_pos
  unitPoint scale timePoint cutOut)
open Knot.CutOut (mem_rootCover isSubmersiveLevelSet_rootCover)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

/-- The triple cover of the sphere branched along the trefoil. -/
abbrev Cover : Type := cutOut.rootCover 3

/-- The first coordinate of the triple. -/
def tripleZ (q : FlatTorus 3) : ℂ := timePoint q ^ 3 * coefZ * wpd (torusPoint q)

/-- The second coordinate of the triple. -/
def tripleW (q : FlatTorus 3) : ℂ := timePoint q ^ 2 * coefW * wp (torusPoint q)

theorem triple_equation {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    (timePoint q ^ 2) ^ 3 + tripleZ q ^ 2 + tripleW q ^ 3 = 0 := by
  have h := Hex.wpd_sq hq
  rw [tripleZ, tripleW]
  linear_combination (timePoint q ^ 6 * coefZ ^ 2) * h +
    (timePoint q ^ 6 * wp (torusPoint q) ^ 3) * Hex.coefW_pow_three -
      timePoint q ^ 6 * Hex.coefZ_sq

theorem triple_ne_zero {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    tripleZ q ≠ 0 ∨ tripleW q ≠ 0 := by
  by_contra h
  push Not at h
  have := triple_equation hq
  rw [h.1, h.2] at this
  simp [Hex.timePoint_ne_zero] at this

theorem wp_sgn (j : ZMod 2) (p : FlatTorus 2) : wp (sgn j • p) = wp p := by
  rcases zmod_two_cases j with rfl | rfl
  · simp [sgn]
  · rw [show sgn (1 : ZMod 2) = -1 from rfl, neg_one_zsmul, Hex.wp_neg]

theorem wpd_sgn (j : ZMod 2) (p : FlatTorus 2) : wpd (sgn j • p) = sgn j * wpd p := by
  rcases zmod_two_cases j with rfl | rfl
  · simp [sgn]
  · rw [show sgn (1 : ZMod 2) = -1 from rfl, neg_one_zsmul, Hex.wpd_neg]
    simp

theorem sgn_sq (j : ZMod 2) : (sgn j : ℂ) ^ 2 = 1 := by
  rcases zmod_two_cases j with rfl | rfl <;> simp [sgn]

theorem tripleZ_deck (g : Deck) (q : FlatTorus 3) : tripleZ (deck g q) = tripleZ q := by
  rw [tripleZ, tripleZ, torusPoint_deck, timePoint_deck, wpd_sgn]
  linear_combination (timePoint q ^ 3 * coefZ * wpd (torusPoint q) *
    ((sgn g.2 : ℂ) ^ 2 + 1)) * sgn_sq g.2

theorem tripleW_deck (g : Deck) (q : FlatTorus 3) : tripleW (deck g q) = tripleW q := by
  rw [tripleW, tripleW, torusPoint_deck, timePoint_deck, wp_sgn]
  linear_combination (timePoint q ^ 2 * coefW * wp (torusPoint q)) * sgn_sq g.2

theorem timePoint_sq_deck (g : Deck) (q : FlatTorus 3) :
    timePoint (deck g q) ^ 2 = timePoint q ^ 2 := by
  rw [timePoint_deck, mul_pow, sgn_sq, one_mul]

/-- The cube root of the weight. -/
def rootWeight (v : EuclideanSpace ℝ (Fin 4)) : ℝ := weight v ^ (3⁻¹ : ℝ)

theorem rootWeight_pos (v : EuclideanSpace ℝ (Fin 4)) : 0 < rootWeight v :=
  Real.rpow_pos_of_pos (weight_pos v) _

theorem rootWeight_pow_three (v : EuclideanSpace ℝ (Fin 4)) :
    (rootWeight v : ℂ) ^ 3 = (weight v : ℂ) := by
  rw [← Complex.ofReal_pow, rootWeight, ← Real.rpow_natCast, ← Real.rpow_mul (weight_pos v).le]
  norm_num

theorem contDiff_rootWeight : ContDiff ℝ ∞ rootWeight := contDiff_iff_contDiffAt.2 fun v =>
  (Hex.contDiff_weight.contDiffAt).rpow_const_of_ne (weight_pos v).ne'

/-- The root over the point of the sphere. -/
def coverRoot (q : FlatTorus 3) : ℂ :=
  (rootWeight (unitPoint (tripleZ q) (tripleW q)) * scale (tripleZ q) (tripleW q) ^ 2 : ℝ) *
    timePoint q ^ 2

/-- The point of four-space and root of a point of the 3-torus. -/
def coverVal (q : FlatTorus 3) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (unitPoint (tripleZ q) (tripleW q), coverRoot q)

theorem coverVal_mem {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    coverVal q ∈ cutOut.rootCover 3 := by
  refine (cutOut.mem_rootCover 3).2 ⟨Hex.unitPoint_mem (triple_ne_zero hq), ?_⟩
  show coverRoot q ^ 3 = Hex.definingFunction _
  rw [coverRoot, Hex.definingFunction]
  have hs := rootWeight_pow_three (unitPoint (tripleZ q) (tripleW q))
  simp only [Hex.cusped, coverVal, unitPoint, Hex.fstC_point, Hex.sndC_point] at hs ⊢
  push_cast
  linear_combination ((scale (tripleZ q) (tripleW q) : ℂ) ^ 6 * timePoint q ^ 6) * hs +
    ((weight (Hex.point ((scale (tripleZ q) (tripleW q) : ℂ) ^ 3 * tripleZ q)
      ((scale (tripleZ q) (tripleW q) : ℂ) ^ 2 * tripleW q)) : ℂ) *
        (scale (tripleZ q) (tripleW q) : ℂ) ^ 6) * triple_equation hq

theorem coverRoot_ne_zero {q : FlatTorus 3} (hq : torusPoint q ≠ 0) : coverRoot q ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos (rootWeight_pos _)
    (pow_pos (Hex.scale_pos (triple_ne_zero hq)) 2)).ne')
      (pow_ne_zero _ (Hex.timePoint_ne_zero q))

theorem coverVal_deck (g : Deck) (q : FlatTorus 3) : coverVal (deck g q) = coverVal q := by
  simp only [coverVal, coverRoot, tripleZ_deck, tripleW_deck, timePoint_sq_deck]

theorem torusPoint_deck_eq_zero_iff (g : Deck) (q : FlatTorus 3) :
    torusPoint (deck g q) = 0 ↔ torusPoint q = 0 := by
  rw [torusPoint_deck]
  rcases zmod_two_cases g.2 with h | h <;> simp [h, sgn]

/-- The circle of the bundle over the origin. -/
def core : Set Bundle := toBundle '' {q | torusPoint q = 0}

theorem toBundle_mem_core {q : FlatTorus 3} : toBundle q ∈ core ↔ torusPoint q = 0 := by
  refine ⟨fun ⟨q', h', e⟩ => ?_, fun h => ⟨q, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 e
  exact (torusPoint_deck_eq_zero_iff g q).1 h'

theorem isClosed_core : IsClosed core :=
  ((isClosed_singleton.preimage continuous_torusPoint).isCompact.image
    contMDiff_toBundle.continuous).isClosed

/-- The point of the cover, with a point of the branch circle as junk value. -/
def coverLift (q : FlatTorus 3) : Cover :=
  haveI := Classical.propDecidable (torusPoint q = 0)
  if h : torusPoint q = 0 then
    ⟨(Hex.tubeVal (0, 0), 0), (cutOut.mem_rootCover 3).2 ⟨Hex.tubeVal_mem _, by
      show (0 : ℂ) ^ 3 = Hex.definingFunction (Hex.tubeMap (0, 0) : EuclideanSpace ℝ (Fin 4))
      obtain ⟨c, -, -, hc⟩ := Hex.exists_definingFunction_tube 0 0
      rw [hc]; simp⟩⟩
  else ⟨coverVal q, coverVal_mem h⟩

theorem coe_coverLift {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    (coverLift q : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal q := by
  rw [coverLift, dif_neg hq]

/-- The map of the bundle onto the cover. -/
def coverPoint : Bundle → Cover :=
  Quotient.lift coverLift fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    refine Subtype.ext ?_
    by_cases hq : torusPoint q' = 0
    · rw [coverLift, coverLift, dif_pos hq, dif_pos ((torusPoint_deck_eq_zero_iff g q').2 hq)]
    · rw [coe_coverLift hq, coe_coverLift fun h' => hq ((torusPoint_deck_eq_zero_iff g q').1 h'),
        coverVal_deck]

theorem coverPoint_toBundle (q : FlatTorus 3) : coverPoint (toBundle q) = coverLift q := rfl

theorem coverPoint_snd_ne_zero {y : Bundle} (hy : y ∉ core) :
    (coverPoint y : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0 := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  rw [toBundle_mem_core] at hy
  rw [coverPoint_toBundle, coe_coverLift hy]
  exact coverRoot_ne_zero hy

theorem eq_half_of_two_nsmul {a : AddCircle (1 : ℝ)} (h : 2 • a = 0) : ∃ k, a = half k := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff two_pos).1 h
  refine ⟨(m : ZMod 2), ?_⟩
  rw [half, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
  simp

/-- Points with the same time and the same point of the torus below differ by a deck
transformation. -/
theorem exists_deck_of_torusPoint_eq {q q' : FlatTorus 3} (hp : torusPoint q = torusPoint q')
    (ht : timePoint q = timePoint q') : ∃ g, deck g q' = q := by
  have h0 : 2 • q 0 = 2 • q' 0 := congrFun hp 0
  have h1 : q 1 = q' 1 := congrFun hp 1
  have h2 : q 2 = q' 2 := AddCircle.injective_toCircle one_ne_zero (Circle.ext ht)
  obtain ⟨k, hk⟩ := eq_half_of_two_nsmul (a := q 0 - q' 0) (by rw [nsmul_sub, h0, sub_self])
  refine ⟨(k, 0), funext fun i => ?_⟩
  fin_cases i
  · simp [deck, sgn, ← hk]
  · simp [deck, sgn, h1]
  · simp [deck, half_zero, h2]

/-- **The map is injective off the core.** -/
theorem injOn_coverPoint : InjOn coverPoint coreᶜ := by
  intro y hy y' hy' he
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  obtain ⟨q', rfl⟩ := toBundle_surjective y'
  rw [mem_compl_iff, toBundle_mem_core] at hy hy'
  rw [coverPoint_toBundle, coverPoint_toBundle] at he
  have he' := congrArg Subtype.val he
  rw [coe_coverLift hy, coe_coverLift hy'] at he'
  obtain ⟨h1, h2⟩ := Prod.mk.inj he'
  have hz := congrArg Hex.fstC h1
  have hw := congrArg Hex.sndC h1
  simp only [unitPoint, Hex.fstC_point, Hex.sndC_point] at hz hw
  have hroot : coverRoot q = coverRoot q' := h2
  rw [coverRoot, coverRoot, h1] at hroot
  set c := rootWeight (unitPoint (tripleZ q') (tripleW q'))
  have hc : 0 < c := rootWeight_pos _
  set μ := scale (tripleZ q) (tripleW q)
  set μ' := scale (tripleZ q') (tripleW q')
  have hμ : 0 < μ := Hex.scale_pos (triple_ne_zero hy)
  have hμ' : 0 < μ' := Hex.scale_pos (triple_ne_zero hy')
  have hn : c * μ ^ 2 = c * μ' ^ 2 := by
    have h' := congrArg norm hroot
    simpa [Hex.norm_timePoint, abs_of_pos hc, abs_of_pos hμ, abs_of_pos hμ'] using h'
  have hμe : μ = μ' :=
    (pow_left_inj₀ hμ.le hμ'.le (by norm_num)).1 (mul_left_cancel₀ hc.ne' hn)
  rw [← hμe] at hroot hz hw
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  have ht : timePoint q ^ 2 = timePoint q' ^ 2 :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_pos hc (pow_pos hμ 2)).ne') hroot
  -- correct the time by a deck transformation
  obtain ⟨j, hj⟩ : ∃ j : ZMod 2, timePoint q = (sgn j : ℂ) * timePoint q' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h
    · exact ⟨0, by simp [sgn, h]⟩
    · exact ⟨1, by simp [show sgn (1 : ZMod 2) = -1 from rfl, h]⟩
  set q'' := deck (0, j) q'
  have ht' : timePoint q = timePoint q'' := by rw [timePoint_deck]; exact hj
  have hy'' : torusPoint q'' ≠ 0 := fun h => hy' ((torusPoint_deck_eq_zero_iff _ _).1 h)
  have hz' : tripleZ q = tripleZ q'' := by
    rw [tripleZ_deck]
    exact mul_left_cancel₀ (pow_ne_zero 3 hμc) hz
  have hw' : tripleW q = tripleW q'' := by
    rw [tripleW_deck]
    exact mul_left_cancel₀ (pow_ne_zero 2 hμc) hw
  rw [tripleZ, tripleZ, ← ht'] at hz'
  rw [tripleW, tripleW, ← ht'] at hw'
  have hp : torusPoint q = torusPoint q'' := Hex.eq_of_wp_eq hy hy''
    (mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero _ (Hex.timePoint_ne_zero q)) coefW_ne_zero) hw')
    (mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero _ (Hex.timePoint_ne_zero q)) coefZ_ne_zero) hz')
  obtain ⟨g, hg⟩ := exists_deck_of_torusPoint_eq hp ht'
  exact toBundle_eq_iff.2 ⟨g + (0, j), by rw [← deck_deck]; exact hg⟩

/-- **Every point off the branch circle is covered.** -/
theorem exists_coverPoint_eq {x : Cover} (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    ∃ y ∉ core, coverPoint y = x := by
  obtain ⟨hmem, heq⟩ := (cutOut.mem_rootCover 3).1 x.2
  set v := (x : EuclideanSpace ℝ (Fin 4) × ℂ).1
  set y := (x : EuclideanSpace ℝ (Fin 4) × ℂ).2
  set z := Hex.fstC v
  set w := Hex.sndC v
  set c := rootWeight v
  have hc : 0 < c := rootWeight_pos _
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set X := y / (c : ℂ)
  have hX : X ≠ 0 := div_ne_zero hx hcc
  have hX3 : X ^ 3 + z ^ 2 + w ^ 3 = 0 := by
    have h2 : y ^ 3 = (c : ℂ) ^ 3 * -(z ^ 2 + w ^ 3) := by
      rw [rootWeight_pow_three]
      exact heq
    simp only [X, div_pow, h2]
    field_simp
    ring
  -- a square root of `X`
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq X two_pos
  have hl0 : l ≠ 0 := fun h => hX (by rw [← hl, h]; simp)
  have hl6 : z ^ 2 + w ^ 3 + l ^ 6 = 0 := by
    rw [show l ^ 6 = (l ^ 2) ^ 3 by ring, hl]
    linear_combination hX3
  obtain ⟨p, hp0, hpw, hpd⟩ :=
    Hex.exists_of_sq_eq (P := w / (l ^ 2 * coefW)) (Q := z / (l ^ 3 * coefZ)) (by
      have hW := coefW_ne_zero
      have hZ := coefZ_ne_zero
      have h4 : 4 * (w / (l ^ 2 * coefW)) ^ 3 = -(w ^ 3) / (l ^ 6 * coefZ ^ 2) := by
        rw [div_pow, mul_pow, Hex.coefW_pow_three]
        field_simp
      rw [h4, show Hex.periods.g₃ = 1 / coefZ ^ 2 by
        rw [eq_div_iff (pow_ne_zero 2 hZ), mul_comm]; exact Hex.coefZ_sq]
      field_simp
      linear_combination hl6)
  set s : AddCircle (1 : ℝ) := ((Complex.arg l / (2 * π) : ℝ) : AddCircle (1 : ℝ))
  obtain ⟨a, ha⟩ := proj_surjective p
  set q : FlatTorus 3 := ![((a 0 / 2 : ℝ) : AddCircle (1 : ℝ)), ((a 1 : ℝ) : AddCircle (1 : ℝ)), s]
  have hq : torusPoint q = p := by
    subst ha
    funext i
    fin_cases i
    · show 2 • ((a 0 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((a 0 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul]
      congr 1
      simp
      ring
    · rfl
  have hq0 : torusPoint q ≠ 0 := hq ▸ hp0
  have ht : timePoint q = l / (‖l‖ : ℂ) := by
    show (AddCircle.toCircle s : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, eq_div_iff (by simpa using hl0)]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I l]
    rw [mul_comm]
    congr 2
    field_simp
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hnc : (‖l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hzq : z = (‖l‖ : ℂ) ^ 3 * tripleZ q := by
    rw [tripleZ, hq, hpd, ht]
    field_simp [coefZ_ne_zero]
  have hwq : w = (‖l‖ : ℂ) ^ 2 * tripleW q := by
    rw [tripleW, hq, hpw, ht]
    field_simp [coefW_ne_zero]
  have hsc : scale (tripleZ q) (tripleW q) = ‖l‖ := by
    refine Hex.scale_eq hn ?_
    have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hmem
    have h2 := Hex.norm_sq_weighted ‖l‖ (tripleZ q) (tripleW q)
    rw [← hzq, ← hwq, Hex.point_fstC_sndC, h1, one_pow] at h2
    exact h2.symm
  refine ⟨toBundle q, fun h => hq0 (toBundle_mem_core.1 h), Subtype.ext ?_⟩
  rw [coverPoint_toBundle, coe_coverLift hq0]
  have hv : unitPoint (tripleZ q) (tripleW q) = v := by
    rw [unitPoint, hsc, ← hzq, ← hwq, Hex.point_fstC_sndC]
  refine Prod.ext hv ?_
  show coverRoot q = y
  rw [coverRoot, hv, hsc, ht]
  push_cast
  field_simp
  rw [hl]
  simp only [X]
  field_simp
  rfl

/-- A branch of `X ↦ X ^ (a / b)` near the phase `b τ`. -/
def rootBranch (a b : ℕ) (τ : ℝ) (X : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) / (b : ℂ) *
      Complex.log (X * Complex.exp (-(((b * τ : ℝ) : ℂ) * Complex.I))) +
    ((a * τ : ℝ) : ℂ) * Complex.I)

theorem rootBranch_apply (a : ℕ) {b : ℕ} (hb : b ≠ 0) {μ : ℝ} (hμ : 0 < μ) {θ τ : ℝ}
    (h : |(b : ℝ) * (θ - τ)| < π) :
    rootBranch a b τ (((μ ^ b : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ^ b) =
      ((μ ^ a : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ^ a := by
  have he : ∀ n : ℕ, ((μ ^ n : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp ((n : ℂ) * ((Real.log μ : ℂ) + (θ : ℂ) * Complex.I)) := fun n => by
    rw [Complex.exp_nat_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hμ, mul_pow,
      Complex.ofReal_pow]
  rw [rootBranch, he, he, ← Complex.exp_add, Complex.log_exp
    (by simp; linarith [(abs_lt.1 h).1]) (by simp; linarith [(abs_lt.1 h).2])]
  congr 1
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb
  field_simp
  push_cast
  ring

/-- The point with the root in the power `b` sent to the one with the root in the power `a`. -/
def rootChange (cIn cOut : EuclideanSpace ℝ (Fin 4) → ℝ) (a b : ℕ) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4) × ℂ) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (v.1, (cOut v.1 : ℂ) * rootBranch a b τ (v.2 / (cIn v.1 : ℂ)))

theorem rootChange_apply {cIn cOut : EuclideanSpace ℝ (Fin 4) → ℝ} (a : ℕ) {b : ℕ} (hb : b ≠ 0)
    {u : EuclideanSpace ℝ (Fin 4)} (hc : 0 < cIn u) {μ : ℝ} (hμ : 0 < μ) {θ τ : ℝ}
    (h : |(b : ℝ) * (θ - τ)| < π) :
    rootChange cIn cOut a b τ
        (u, ((cIn u * μ ^ b : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ^ b) =
      (u, ((cOut u * μ ^ a : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) ^ a) := by
  refine Prod.ext rfl ?_
  show (cOut u : ℂ) * rootBranch a b τ
    (((cIn u * μ ^ b : ℝ) : ℂ) * _ / (cIn u : ℂ)) = _
  rw [Complex.ofReal_mul, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne'),
    rootBranch_apply a hb hμ h, Complex.ofReal_mul, mul_assoc]

theorem contDiffAt_rootChange {cIn cOut : EuclideanSpace ℝ (Fin 4) → ℝ} (hIn : ContDiff ℝ ∞ cIn)
    (hOut : ContDiff ℝ ∞ cOut) (a b : ℕ) {u : EuclideanSpace ℝ (Fin 4)} (hc : 0 < cIn u) {μ : ℝ}
    (hμ : 0 < μ) (τ : ℝ) :
    ContDiffAt ℝ ∞ (rootChange cIn cOut a b τ)
      (u, ((cIn u * μ ^ b : ℝ) : ℂ) * Complex.exp (((τ : ℝ) : ℂ) * Complex.I) ^ b) := by
  set P : EuclideanSpace ℝ (Fin 4) × ℂ :=
    (u, ((cIn u * μ ^ b : ℝ) : ℂ) * Complex.exp (((τ : ℝ) : ℂ) * Complex.I) ^ b)
  have hq : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) × ℂ =>
      v.2 / (cIn v.1 : ℂ) * Complex.exp (-(((b * τ : ℝ) : ℂ) * Complex.I))) P := by
    simp only [div_eq_mul_inv]
    exact (contDiffAt_snd.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp P
      (hIn.contDiffAt.comp P contDiffAt_fst)).inv (Complex.ofReal_ne_zero.2 hc.ne'))).mul
        contDiffAt_const
  have hlog : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) × ℂ =>
      Complex.log (v.2 / (cIn v.1 : ℂ) * Complex.exp (-(((b * τ : ℝ) : ℂ) * Complex.I)))) P := by
    refine (((analyticAt_clog ?_).contDiffAt).restrict_scalars ℝ).comp P hq
    suffices h : P.2 / (cIn P.1 : ℂ) * Complex.exp (-(((b * τ : ℝ) : ℂ) * Complex.I)) =
        ((μ ^ b : ℝ) : ℂ) by
      rw [h]
      exact Complex.ofReal_mem_slitPlane.2 (pow_pos hμ b)
    simp only [P, Complex.ofReal_mul, mul_assoc,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    simp
  exact contDiffAt_fst.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp P
    (hOut.contDiffAt.comp P contDiffAt_fst)).mul
      (((contDiffAt_const.mul hlog).add contDiffAt_const).cexp))

theorem tripleZ_proj (x : EuclideanSpace ℝ (Fin 3)) :
    tripleZ (proj x) = Hex.tripleZ (proj (reparam x)) := by
  rw [tripleZ, torusPoint_proj]
  rfl

theorem tripleW_proj (x : EuclideanSpace ℝ (Fin 3)) :
    tripleW (proj x) = Hex.tripleW (proj (reparam x)) := by
  rw [tripleW, torusPoint_proj]
  rfl

/-- The square root of the weight. -/
def sqrtWeight (v : EuclideanSpace ℝ (Fin 4)) : ℝ := √(weight v)

theorem contDiff_sqrtWeight : ContDiff ℝ ∞ sqrtWeight :=
  Hex.contDiff_weight.sqrt fun v => (weight_pos v).ne'

theorem coverVal_proj_eq (x : EuclideanSpace ℝ (Fin 3)) :
    coverVal (proj x) =
      (unitPoint (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x))),
        ((rootWeight (unitPoint (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x)))) *
          scale (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x))) ^ 2 : ℝ) : ℂ) *
            Complex.exp (((2 * π * x 2 : ℝ) : ℂ) * Complex.I) ^ 2) := by
  rw [coverVal, coverRoot, tripleZ_proj, tripleW_proj, timePoint_proj, Hex.timePoint_proj,
    reparam_apply_two]

theorem hex_coverVal_eq (x : EuclideanSpace ℝ (Fin 3)) :
    Hex.coverVal (proj (reparam x)) =
      (unitPoint (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x))),
        ((sqrtWeight (unitPoint (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x)))) *
          scale (Hex.tripleZ (proj (reparam x))) (Hex.tripleW (proj (reparam x))) ^ 3 : ℝ) : ℂ) *
            Complex.exp (((2 * π * x 2 : ℝ) : ℂ) * Complex.I) ^ 3) := by
  rw [Hex.coverVal, Hex.coverRoot, Hex.timePoint_proj, reparam_apply_two]
  rfl

/-- A lift of the map to coordinates. -/
def coverChart (x : EuclideanSpace ℝ (Fin 3)) : Cover := coverPoint (toBundle (proj x))

theorem coe_coverChart {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    (coverChart x : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal (proj x) :=
  coe_coverLift hx

theorem continuous_torusPoint_proj :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) => torusPoint (proj x) :=
  continuous_torusPoint.comp Manifold.FlatTorus.continuous_proj

theorem eventually_near {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) (b : ℕ) :
    ∀ᶠ y in 𝓝 x, Hex.torusPoint (proj (reparam y)) ≠ 0 ∧
      |(b : ℝ) * (2 * π * y 2 - 2 * π * x 2)| < π := by
  have hc : ContinuousAt
      (fun y : EuclideanSpace ℝ (Fin 3) => |(b : ℝ) * (2 * π * y 2 - 2 * π * x 2)|) x := by
    fun_prop
  refine Filter.Eventually.and ?_ (hc.tendsto.eventually (gt_mem_nhds (by simpa using Real.pi_pos)))
  filter_upwards [(isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx] with y hy
  rwa [← torusPoint_proj]

theorem contDiffAt_coverVal {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => coverVal (proj y)) x := by
  have hne : Hex.torusPoint (proj (reparam x)) ≠ 0 := by rwa [← torusPoint_proj]
  have hH : ContDiffAt ℝ ∞ (fun y => Hex.coverVal (proj (reparam y))) x :=
    (Hex.contDiffAt_coverVal hne).comp x reparam.contDiff.contDiffAt
  have hG : ContDiffAt ℝ ∞ (rootChange sqrtWeight rootWeight 2 3 (2 * π * x 2))
      (Hex.coverVal (proj (reparam x))) := by
    rw [hex_coverVal_eq]
    exact contDiffAt_rootChange contDiff_sqrtWeight contDiff_rootWeight 2 3
      (Real.sqrt_pos.2 (weight_pos _)) (Hex.scale_pos (Hex.triple_ne_zero hne)) _
  refine (hG.comp x hH).congr_of_eventuallyEq ?_
  filter_upwards [eventually_near hx 3] with y hy
  rw [Function.comp_apply, hex_coverVal_eq, rootChange_apply 2 (by norm_num)
    (Real.sqrt_pos.2 (weight_pos _)) (Hex.scale_pos (Hex.triple_ne_zero hy.1)) hy.2,
    coverVal_proj_eq]

theorem injective_fderiv_coverVal {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusPoint (proj x) ≠ 0) :
    Function.Injective (fderiv ℝ (fun y => coverVal (proj y)) x) := by
  have hne : Hex.torusPoint (proj (reparam x)) ≠ 0 := by rwa [← torusPoint_proj]
  have hG : DifferentiableAt ℝ (rootChange rootWeight sqrtWeight 3 2 (2 * π * x 2))
      (coverVal (proj x)) := by
    rw [coverVal_proj_eq]
    exact (contDiffAt_rootChange contDiff_rootWeight contDiff_sqrtWeight 3 2
      (rootWeight_pos _) (Hex.scale_pos (Hex.triple_ne_zero hne)) _).differentiableAt (by simp)
  have hev : (fun y => Hex.coverVal (proj (reparam y))) =ᶠ[𝓝 x]
      rootChange rootWeight sqrtWeight 3 2 (2 * π * x 2) ∘ fun y => coverVal (proj y) := by
    filter_upwards [eventually_near hx 2] with y hy
    rw [Function.comp_apply, coverVal_proj_eq, rootChange_apply 3 two_ne_zero (rootWeight_pos _)
      (Hex.scale_pos (Hex.triple_ne_zero hy.1)) hy.2, hex_coverVal_eq]
  have h1 := (hG.hasFDerivAt.comp x
    ((contDiffAt_coverVal hx).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev
  have h2 := (((Hex.contDiffAt_coverVal hne).differentiableAt (by simp)).hasFDerivAt).comp x
    (reparam.hasFDerivAt (x := x))
  intro v v' hv
  have h3 := h2.unique h1
  refine reparam.injective (Hex.injective_fderiv_coverVal hne ?_)
  have e : ∀ w, fderiv ℝ (fun y => Hex.coverVal (proj y)) (reparam x) (reparam w) =
      fderiv ℝ (rootChange rootWeight sqrtWeight 3 2 (2 * π * x 2)) (coverVal (proj x))
        (fderiv ℝ (fun y => coverVal (proj y)) x w) := fun w => DFunLike.congr_fun h3 w
  rw [e, e, hv]

theorem contMDiffAt_coverChart {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ coverChart x := by
  have hev : ∀ᶠ y in 𝓝 x, (coverChart y : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal (proj y) := by
    filter_upwards [(isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx] with y hy
    exact coe_coverChart hy
  have h := contDiffAt_coverVal hx
  refine Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val (cutOut.isSubmersiveLevelSet_rootCover 3)
    Knot.CutOut.finrank_rootEq ?_ (h.contMDiffAt.congr_of_eventuallyEq hev)
  exact tendsto_subtype_rng.2 ((h.continuousAt.congr
    (hev.mono fun y hy => hy.symm)).tendsto)

theorem isLocalDiffeomorphAt_coverChart {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusPoint (proj x) ≠ 0) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ coverChart x := by
  have hev : ∀ᶠ y in 𝓝 x, torusPoint (proj y) ≠ 0 :=
    (isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' x) (hev.mono fun y hy => contMDiffAt_coverChart hy) ?_
  have hm := (contMDiffAt_coverChart hx).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x ((cutOut.contMDiff_val 3).mdifferentiableAt (by simp)
    (x := coverChart x)) hm
  have he : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      ((Subtype.val : Cover → _) ∘ coverChart) x = fderiv ℝ (fun y => coverVal (proj y)) x := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (Subtype.val : Cover → _) ∘ coverChart)
      (f := fun y => coverVal (proj y)) (hev.mono fun y hy => coe_coverChart hy),
      mfderiv_eq_fderiv]
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) coverChart x
  have hA : Function.Injective A := fun v v' h => by
    refine injective_fderiv_coverVal hx ?_
    rw [← he, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      (Subtype.val : Cover → _) (coverChart x)) h
  exact ⟨hA, (LinearMap.injective_iff_surjective
    (f := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hA⟩

/-- **The map is a local diffeomorphism off the core.** -/
theorem isLocalDiffeomorphAt_coverPoint {y : Bundle} (hy : y ∉ core) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ coverPoint y := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hj : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (toBundle ∘ proj) x :=
    IsLocalDiffeomorphAt.comp _ _ (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x)
      (isLocalDiffeomorph_toBundle _)
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := toBundle ∘ proj) (ψ := coverPoint) hj
    (isLocalDiffeomorphAt_coverChart fun h => hy (toBundle_mem_core.2 h))

/-- **The identification.** -/
theorem exists_coverDiffeomorph : ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) Bundle Cover ∞,
    Φ.source = coreᶜ ∧ Φ.target = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
      (Φ : Bundle → Cover) = coverPoint := by
  have : Nonempty Bundle := ⟨toBundle 0⟩
  obtain ⟨Φ, hs, ht, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (fun _ hy => isLocalDiffeomorphAt_coverPoint hy) injOn_coverPoint
    isClosed_core.isOpen_compl
  refine ⟨Φ, hs, ht.trans ?_, hΦ⟩
  refine Subset.antisymm (image_subset_iff.2 fun y hy => coverPoint_snd_ne_zero hy) fun x hx => ?_
  obtain ⟨y, hy, e⟩ := exists_coverPoint_eq hx
  exact ⟨y, hy, e⟩

end FurtherTheory.CassonGordonTau.Triple
