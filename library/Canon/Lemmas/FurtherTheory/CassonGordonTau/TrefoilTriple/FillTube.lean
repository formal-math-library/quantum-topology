/-
The tube about the core of the half-turn bundle.
-/
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Tube
import Canon.Lemmas.CassonGordon.Trefoil.FillTube

/-!
# The tube about the core of the half-turn bundle

In the coordinates of `Knot.CassonGordon.Hex` the tube is the one of the double cover.  The
section of the slope at the origin is odd, so half a turn of the time is a deck transformation;
the identification with the triple cover carries the tube to the tube about the branch circle
with the radius squared.

## Main definitions

* `FurtherTheory.CassonGordonTau.Triple.fillPoint`,
  `FurtherTheory.CassonGordonTau.Triple.bundleSlope`.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.coverPoint_fillPoint`: the key identity.
* `FurtherTheory.CassonGordonTau.Triple.isLocalDiffeomorphAt_fillPoint`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff PeriodPair Real ComplexConjugate
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective)
open Knot.CassonGordon
open Knot.CassonGordon.Hex (periods hexLattice ratio sections fillSlope fillSlope_mem slope
  slopeFactor slopeFactor_ne_zero timePoint toComplex innerRadius innerRadius_pos tubeScale
  tubeScale_pos)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

theorem ratio_neg (z : ℂ) : ratio (-z) = -ratio z := by
  rw [ratio, ratio, periods.weierstrassP_neg, periods.derivWeierstrassP_neg, div_neg]

/-- The section at the origin is odd. -/
theorem section_neg {z : ℂ} (hz : z ∈ ball (0 : ℂ) sections.r) :
    sections.φ 0 (-z) = -sections.φ 0 z := by
  have h00 : sections.φ 0 0 = 0 := sections.φ_zero 0
  have hF : AnalyticAt ℂ ratio 0 := Hex.analyticAt_ratio (.inl (zero_mem _))
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 (0 : ℂ), InjOn ratio U := by
    let e := hF.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (Hex.deriv_ratio_ne_zero (.inl (zero_mem _)))
    exact ⟨(e.toOpenPartialHomeomorph _).source, (e.toOpenPartialHomeomorph _).open_source.mem_nhds
      e.mem_toOpenPartialHomeomorph_source, (e.toOpenPartialHomeomorph _).injOn⟩
  have hmem : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) sections.r → -w ∈ ball (0 : ℂ) sections.r := fun {w} hw =>
    by simpa using hw
  have ha : AnalyticOnNhd ℂ (fun w => -sections.φ 0 (-w)) (ball (0 : ℂ) sections.r) := fun w hw =>
    ((sections.analytic_φ 0 _ (hmem hw)).comp analyticAt_id.neg).neg
  have h0 := mem_ball_self sections.r_pos (x := (0 : ℂ))
  have hev : sections.φ 0 =ᶠ[𝓝 0] fun w => -sections.φ 0 (-w) := by
    have h1 : sections.φ 0 ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      (sections.analytic_φ 0 0 h0).continuousAt.preimage_mem_nhds (by rwa [h00])
    have h2 : (fun w => -sections.φ 0 (-w)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      (ha 0 h0).continuousAt.preimage_mem_nhds (by simpa [h00] using hU)
    filter_upwards [h1, h2, isOpen_ball.mem_nhds h0] with w hw1 hw2 hw
    refine hinj hw1 hw2 ?_
    rw [ratio_neg, sections.ratio_φ 0 w hw, sections.ratio_φ 0 _ (hmem hw), neg_neg]
  have h := (sections.analytic_φ 0).eqOn_of_preconnected_of_eventuallyEq ha
    (convex_ball (0 : ℂ) sections.r).isPreconnected h0 hev hz
  rw [h, neg_neg]

theorem rotation_two_pi_half (t : ℝ) :
    Hex.rotation (2 * π * (t + 1 / 2)) = -Hex.rotation (2 * π * t) := by
  rw [Hex.rotation, Hex.rotation,
    show ((2 * π * (t + 1 / 2) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem fillSlope_half (q : ℂ × ℝ) : fillSlope (q.1, q.2 + 1 / 2) = -fillSlope q := by
  rw [fillSlope, fillSlope, rotation_two_pi_half]
  ring

theorem reparam_symm_apply (y : EuclideanSpace ℝ (Fin 3)) :
    reparam.symm y = WithLp.toLp 2 ![(y 0 + y 1) / 2, 2 * y 1 - y 0, y 2] := rfl

/-- The lift of the tube to space. -/
def fillLift (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := reparam.symm (Hex.fillLift q)

theorem reparam_fillLift (q : ℂ × ℝ) : reparam (fillLift q) = Hex.fillLift q :=
  reparam.apply_symm_apply _

theorem torusPoint_fillLift (q : ℂ × ℝ) :
    torusPoint (proj (fillLift q)) = Hex.torusPoint (proj (Hex.fillLift q)) := by
  rw [torusPoint_proj, reparam_fillLift]

theorem timePoint_fillLift (q : ℂ × ℝ) :
    timePoint (proj (fillLift q)) = Hex.rotation (2 * π * q.2) := by
  rw [timePoint_proj, reparam_fillLift, Hex.timePoint_fillLift]

/-- The point of the bundle at a disc coordinate and a time. -/
def fillPoint (q : ℂ × ℝ) : Bundle := toBundle (proj (fillLift q))

/-- Half a turn of time later the lift is moved by the deck. -/
theorem proj_fillLift_half {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    proj (fillLift (q.1, q.2 + 1 / 2)) = deck (0, 1) (proj (fillLift q)) := by
  rw [deck_proj]
  refine congrArg proj ?_
  rw [fillLift, fillLift, reparam_symm_apply, reparam_symm_apply]
  have h : Hex.fillLift (q.1, q.2 + 1 / 2) = WithLp.toLp 2
      ![-(Hex.fillLift q 0), -(Hex.fillLift q 1), q.2 + 1 / 2] := by
    rw [Hex.fillLift, Hex.fillLift, fillSlope_half, section_neg (fillSlope_mem hq), neg_div,
      map_neg]
    rfl
  have h2 : Hex.fillLift q 2 = q.2 := rfl
  rw [h]
  ext i
  fin_cases i <;>
    simp [deckLift, h2, ZMod.val_one, show sgn (1 : ZMod 2) = -1 from rfl] <;> ring

/-- The point has period one half in the time. -/
theorem fillPoint_half {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    fillPoint (q.1, q.2 + 1 / 2) = fillPoint q :=
  toBundle_eq_iff.2 ⟨(0, 1), (proj_fillLift_half hq).symm⟩

theorem fillPoint_add_int {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) (n : ℤ) :
    fillPoint (q.1, q.2 + n / 2) = fillPoint q := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← fillPoint_half (q := (q.1, q.2 + (n : ℤ) / 2)) hq]
    push_cast
    ring_nf
  | pred n ih =>
    rw [← ih, ← fillPoint_half (q := (q.1, q.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) / 2)) hq]
    push_cast
    ring_nf

theorem slope_sgn (j : ZMod 2) (p : FlatTorus 2) : slope (sgn j • p) = (sgn j : ℂ) * slope p := by
  rcases zmod_two_cases j with rfl | rfl
  · simp [sgn]
  · rw [show sgn (1 : ZMod 2) = -1 from rfl, neg_one_zsmul, Hex.slope, Hex.slope, Hex.wp_neg,
      Hex.wpd_neg, div_neg]
    simp

/-- The slope of a point of the bundle against its time. -/
def bundleSlope : Bundle → ℂ × ℂ :=
  Quotient.lift (fun q => (slope (torusPoint q) / timePoint q, timePoint q ^ 2)) fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    refine Prod.ext ?_ (timePoint_sq_deck g q')
    show slope (torusPoint (deck g q')) / _ = _
    rw [torusPoint_deck, timePoint_deck, slope_sgn,
      mul_div_mul_left _ _ (fun h => by simpa [h] using sgn_sq g.2)]

theorem bundleSlope_fillPoint {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    bundleSlope (fillPoint q) = (slopeFactor * conj q.1, Hex.rotation (2 * π * q.2) ^ 2) := by
  show (slope (torusPoint (proj (fillLift q))) / _, _) = _
  rw [torusPoint_fillLift, Hex.slope_torusPoint_fillLift hq, timePoint_fillLift, fillSlope]
  congr 1
  field_simp [Hex.rotation_ne_zero]

/-- The tube is injective up to halves of the time. -/
theorem fillPoint_inj {q q' : ℂ × ℝ} (hq : ‖q.1‖ < 1) (hq' : ‖q'.1‖ < 1)
    (h : fillPoint q = fillPoint q') :
    q.1 = q'.1 ∧ Circle.exp (4 * π * q.2) = Circle.exp (4 * π * q'.2) := by
  have h' := congrArg bundleSlope h
  rw [bundleSlope_fillPoint hq, bundleSlope_fillPoint hq'] at h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  refine ⟨(starRingEnd ℂ).injective (mul_left_cancel₀ slopeFactor_ne_zero h1), Circle.ext ?_⟩
  rw [Hex.rotation, Hex.rotation, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h2
  rw [Circle.coe_exp, Circle.coe_exp]
  refine Eq.trans (congrArg Complex.exp ?_) (h2.trans (congrArg Complex.exp ?_)) <;>
  · push_cast
    ring

theorem fillPoint_mem_core_iff {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) : fillPoint q ∈ core ↔ q.1 = 0 := by
  rw [fillPoint, toBundle_mem_core, torusPoint_fillLift, ← Hex.toBundle_mem_core]
  exact Hex.fillPoint_mem_core_iff hq

/-- Every point of the core is a value at the centre. -/
theorem exists_fillPoint_eq {y : Bundle} (hy : y ∈ core) : ∃ t : ℝ, fillPoint (0, t) = y := by
  obtain ⟨p, rfl⟩ := toBundle_surjective y
  obtain ⟨x, rfl⟩ := proj_surjective p
  rw [toBundle_mem_core] at hy
  have h0 : 2 • (proj x 0) = 0 := congrFun hy 0
  have h1 : proj x 1 = 0 := congrFun hy 1
  obtain ⟨k, hk⟩ := eq_half_of_two_nsmul h0
  refine ⟨x 2, (toBundle_eq_iff.2 ⟨(k, 0), ?_⟩).symm⟩
  have hfill : fillLift (0, x 2) = WithLp.toLp 2 ![0, 0, x 2] := by
    rw [fillLift, reparam_symm_apply]
    ext i
    fin_cases i <;> simp [Hex.fillLift, fillSlope, sections.φ_zero, Hex.fixedLift]
  rw [hfill]
  funext i
  fin_cases i
  · show sgn 0 • (((0 : ℝ) : AddCircle (1 : ℝ))) + half k = proj x 0
    simp [hk]
  · show sgn 0 • (((0 : ℝ) : AddCircle (1 : ℝ))) = proj x 1
    simp [h1]
  · show ((x 2 : ℝ) : AddCircle (1 : ℝ)) + half 0 = _
    rw [half_zero, add_zero]
    rfl

/-- **The key identity.** -/
theorem coverPoint_fillPoint (u : Circle) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (t : ℝ) :
    coverPoint (fillPoint (s • (u : ℂ), t)) =
      liftPoint (u, ((innerRadius * s) ^ 2 : ℝ) * Hex.rotation (2 * π * t) ^ 2) := by
  set ζ := Hex.rotation (2 * π * t)
  set c : ℂ := ((innerRadius * s) ^ 3 : ℝ) * ζ ^ 3
  set c' : ℂ := ((innerRadius * s) ^ 2 : ℝ) * ζ ^ 2
  set z := Hex.fillLift (s • (u : ℂ), t)
  have hn : ‖((s • (u : ℂ), t) : ℂ × ℝ).1‖ < 1 := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le]
    exact h1
  have hκs : 0 < innerRadius * s := mul_pos innerRadius_pos h0
  have hκ1 : innerRadius * s < 1 := by
    nlinarith [Hex.innerRadius_lt_one, innerRadius_pos]
  have hnorm : ∀ k : ℕ, ‖((((innerRadius * s) ^ k : ℝ)) : ℂ) * ζ ^ k‖ ≤ 1 := fun k => by
    rw [norm_mul, norm_pow, Hex.norm_rotation, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hκs.le k)]
    exact pow_le_one₀ hκs.le hκ1.le
  have hc : ‖c‖ < 2 := (hnorm 3).trans_lt one_lt_two
  have hc' : ‖c'‖ < 3 / 2 := (hnorm 2).trans_lt (by norm_num)
  have hne : Hex.torusPoint (proj z) ≠ 0 := fun h => by
    have := (Hex.fillPoint_mem_core_iff hn).1 (Hex.toBundle_mem_core.2 h)
    exact smul_ne_zero h0.ne' (Circle.coe_ne_zero u) this
  have hne' : torusPoint (proj (fillLift (s • (u : ℂ), t))) ≠ 0 := by rwa [torusPoint_fillLift]
  -- the identity in the double cover
  have hkey := congrArg Subtype.val (Hex.coverPoint_fillPoint u h0 h1 t)
  rw [show Hex.fillPoint (s • (u : ℂ), t) = Hex.toBundle (proj z) from rfl,
    Hex.coverPoint_toBundle, Hex.coe_coverLift hne, Hex.coe_liftPoint (q := (u, c)) hc] at hkey
  obtain ⟨hU, hy⟩ := Prod.mk.inj hkey
  have hη : liftEta ((u : ℂ), c') = Hex.liftEta ((u : ℂ), c) := by
    simp only [liftEta, Hex.liftEta, c, c']
    push_cast
    ring
  have hZ : liftZ ((u : ℂ), c') = Hex.liftZ ((u : ℂ), c) := by
    rw [liftZ, hη]; rfl
  have hW : liftW ((u : ℂ), c') = Hex.liftW ((u : ℂ), c) := by
    rw [liftW, hη]; rfl
  have hμt : 0 < Hex.scale (Hex.tripleZ (proj z)) (Hex.tripleW (proj z)) :=
    Hex.scale_pos (Hex.triple_ne_zero hne)
  have hμl : 0 < Hex.scale (Hex.liftZ ((u : ℂ), c)) (Hex.liftW ((u : ℂ), c)) :=
    Hex.scale_pos (.inr (Hex.liftW_ne_zero (Circle.coe_ne_zero u)
      (Hex.liftEta_mem (Circle.norm_coe _) hc)))
  set μt := Hex.scale (Hex.tripleZ (proj z)) (Hex.tripleW (proj z))
  set μl := Hex.scale (Hex.liftZ ((u : ℂ), c)) (Hex.liftW ((u : ℂ), c))
  have hμ : μt = μl * tubeScale * (innerRadius * s) := by
    have hw := Real.sqrt_pos.2
      (Hex.weight_pos (Hex.unitPoint (Hex.liftZ ((u : ℂ), c)) (Hex.liftW ((u : ℂ), c))))
    rw [Hex.coverRoot, hU] at hy
    have h3 := congrArg norm hy
    simp only [norm_mul, norm_pow, Hex.norm_timePoint, Complex.norm_real, c, ζ, Hex.norm_rotation,
      one_pow, mul_one, Real.norm_eq_abs, abs_of_pos hw, abs_of_pos hμl,
      abs_of_pos tubeScale_pos, abs_of_pos innerRadius_pos, abs_of_pos h0] at h3
    rw [abs_of_pos (Hex.scale_pos (Hex.triple_ne_zero hne))] at h3
    refine (pow_left_inj₀ hμt.le (mul_pos (mul_pos hμl tubeScale_pos) hκs).le
      (by norm_num : (3 : ℕ) ≠ 0)).1 (mul_left_cancel₀ hw.ne' ?_)
    linear_combination h3
  refine Subtype.ext ?_
  rw [show fillPoint (s • (u : ℂ), t) = toBundle (proj (fillLift (s • (u : ℂ), t))) from rfl,
    coverPoint_toBundle, coe_coverLift hne', coe_liftPoint (q := (u, c')) hc']
  simp only [coverVal, liftVal, coverRoot, hZ, hW, tripleZ_proj, tripleW_proj, reparam_fillLift,
    timePoint_fillLift]
  refine Prod.ext hU ?_
  show ((rootWeight (Hex.unitPoint (Hex.tripleZ (proj z)) (Hex.tripleW (proj z))) * μt ^ 2 : ℝ) :
    ℂ) * ζ ^ 2 = _
  rw [hU, hμ]
  simp only [c', μl]
  push_cast
  ring

/-- The lift to space has injective differential. -/
theorem injective_fderiv_fillLift {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    ContDiffAt ℝ ∞ fillLift q ∧ Function.Injective (fderiv ℝ fillLift q) := by
  obtain ⟨h1, h2⟩ := Hex.injective_fderiv_fillLift hq
  refine ⟨reparam.symm.contDiff.contDiffAt.comp q h1, ?_⟩
  rw [show fillLift = reparam.symm ∘ Hex.fillLift from rfl, reparam.symm.comp_fderiv]
  exact reparam.symm.injective.comp h2

/-- **The tube is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_fillPoint {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fillPoint q := by
  have hev : ∀ᶠ p : ℂ × ℝ in 𝓝 q, ‖p.1‖ < 1 :=
    (continuous_fst.norm).continuousAt.eventually (gt_mem_nhds hq)
  have hA := (injective_fderiv_fillLift hq).2
  have hlift : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fillLift q := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' q)
      (hev.mono fun p hp => (injective_fderiv_fillLift hp).1.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ fillLift q : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hA⟩
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ hlift (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _))
    (isLocalDiffeomorph_toBundle _)

end FurtherTheory.CassonGordonTau.Triple
