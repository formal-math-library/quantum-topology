/-
The slide of the ring on the arcs of the strands.
-/
import Canon.Lemmas.Kirby.DualHandles.SlideArcs
import Canon.Lemmas.Kirby.DualHandles.SlideMap

/-!
# The slide on the smooth strands

The slide of the ring along the loop of translations carries the smooth strand to the slid smooth
strand and fixes the points of radius at least `3/5` and those of height at least `13/100000`.
Replaced paths along combinations of arcs and of curves for the first component have the same
class.

## Main results

* `Kirby.DualHandles.exists_slideMap`: the slide.
* `Kirby.DualHandles.StrandGaps.nearIso_step`: the steps of the rounding.
-/

open Real PolyLink Knot MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

noncomputable section

namespace Kirby.DualHandles

/-- Where two paths agree over the support of the bump, so do their mollifications. -/
theorem mollify_congr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : ℝ)) {f g : ℝ → F} {x : ℝ}
    (h : ∀ y, |y - x| < φ.rOut → f y = g y) : mollify φ f x = mollify φ g x := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    show φ.normed volume t • f (x - t) = φ.normed volume t • g (x - t)
    rw [h (x - t) (by rwa [show x - t - x = -t by ring, abs_neg])]
  · have h0 : φ.normed volume t = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq]
      exact ht
    simp [h0]

/-- The translation vanishes at the points off a thin slab. -/
theorem slideVec_ringCoord_eq_zero (ccw : Bool) {X : R3} (h : 13 / 100000 ≤ |X 2|) :
    slideVec ccw (ringCoord (ringSphere X)).1 = 0 := by
  refine slideVec_eq_zero ccw ?_
  set N := ‖X‖ ^ 2 with hN
  have hN1 : 0 < N + 1 := by positivity
  have hz : zPart (ringSphere X) = (⟨2 * X 2 / (N + 1), (N - 1) / (N + 1)⟩ : ℂ) := by
    rw [ringSphere, zPart_toR4]
  have hu : (ringCoord (ringSphere X)).1 =
      ‖zPart (ringSphere X)‖⁻¹ • zPart (ringSphere X) := rfl
  rw [hu]
  rcases le_or_gt 1 N with h1 | h1
  · refine Or.inr ?_
    rw [Complex.smul_im, hz, smul_eq_mul]
    exact mul_nonneg (by positivity) (div_nonneg (by linarith) hN1.le)
  · refine Or.inl ?_
    have hX : 0 < |X 2| := lt_of_lt_of_le (by norm_num) h
    have hz0 : 0 < ‖zPart (ringSphere X)‖ := by
      rw [norm_pos_iff, hz]
      intro e
      have := congrArg Complex.re e
      simp only [Complex.zero_re, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        at this
      rcases this with e' | e'
      · rw [e', abs_zero] at hX
        exact lt_irrefl _ hX
      · exact hN1.ne' e'
    rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_eq_div,
      le_div_iff₀ hz0]
    refine (le_abs_self _).trans (sq_le_sq.1 ?_)
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, hz]
    simp only
    rw [show 2 * X 2 / (N + 1) * (2 * X 2 / (N + 1)) + (N - 1) / (N + 1) * ((N - 1) / (N + 1)) =
      (4 * X 2 ^ 2 + (N - 1) ^ 2) / (N + 1) ^ 2 by field_simp; ring, div_pow, div_pow,
      mul_div_assoc',
      div_le_div_iff_of_pos_right (by positivity)]
    have h2 : (13 / 100000 : ℝ) ^ 2 ≤ X 2 ^ 2 := by
      rw [← sq_abs (X 2)]
      exact pow_le_pow_left₀ (by norm_num) h 2
    nlinarith [sq_nonneg N, sq_nonneg ‖X‖]

/-- The hand on a page point. -/
theorem handR3_pagePoint (τ : ℝ) (h : ℂ) : handR3 false (pagePoint τ h) = pagePoint τ (conj h) := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [pagePoint]

/-- The flat point commutes with conjugation. -/
theorem flatOfPole_conj (y : ℂ) : flatOfPole (conj y) = conj (flatOfPole y) := by
  simp [flatOfPole, Complex.real_smul]

/-- The strand is the flat point of its chart point. -/
theorem flatOfPole_strandPole {x : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000) :
    flatOfPole (strandPole x : ℂ) = ((x / 1000000 : ℝ) : ℂ) := by
  rw [← slideFlat_of_le_abs (σ := 1) hx (by norm_num) (by norm_num), slideFlat, slideTurn,
    slideAngle_of_ge]
  · congr 1
    simp [slidPole, Complex.ext_iff]
  · have := sin_sub_ge (σ := 0) (τ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.sin_zero] at this
    linarith

/-- The hand fixes the strands where the slid strand is straight. -/
theorem handR3_slid_eq_smooth (ccw : Bool) {n : ℕ} {s : Strand n}
    (hx : 535000 ≤ s.x ∧ s.x ≤ 545000) {σ : ℝ} (h0 : 13 / 50 ≤ |σ|) (h1 : |σ| ≤ 1) :
    handR3 ccw (s.slidArc σ) = s.smoothArc σ := by
  rw [Strand.slidArc, slideFlat_of_le_abs hx h0 h1, Strand.smoothArc]
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [blendPoint, (pagePoint_horiz _ _).2]

/-- **The slide of the ring.** -/
theorem exists_slideMap (ccw : Bool) : ∃ Φ : RingMap,
    (∀ X, ringSphere X ∈ solidRing →
      (3 / 5 ≤ ‖zPart (ringSphere X)‖ ∨ 13 / 100000 ≤ |X 2|) → Φ (ringSphere X) = ringSphere X) ∧
    ∀ x : ℤ, 535000 ≤ x ∧ x ≤ 545000 → ∀ σ : ℝ, |σ| ≤ 1 / 2 →
      Φ (ringSphere (blendPoint σ ((x / 1000000 : ℝ) : ℂ))) =
        ringSphere (handR3 ccw (blendPoint σ (slideFlat x σ))) := by
  obtain ⟨Φ, -, hfix, hmove⟩ := RingMap.exists_slide (contDiff_slideVec ccw)
    (norm_slideVec_le ccw) (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 13 / 10)
  refine ⟨Φ, fun X hX h => hfix _ hX ?_, fun x hx σ hσ => ?_⟩
  · exact h.imp (le_norm_ringCoord_of_le (norm_ringSphere X)) (slideVec_ringCoord_eq_zero ccw)
  · rw [blendPoint_of_le hσ, blendPoint_of_le hσ, ← flatOfPole_strandPole hx]
    have hτ := abs_div_thousand_le (hσ.trans (by norm_num) : |σ| ≤ 1)
    have hcos : 1 / 2 ≤ cos (σ / 1000) := le_trans (by norm_num) (cos_mem_of_small hτ).1
    have hr := abs_strandPole_sub_le hx
    obtain ⟨r1, r2⟩ := strandPole_mem hx
    unfold slideRadius at r1 r2
    have hy1 : 1 ≤ ‖(strandPole x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (by linarith) (le_abs_self _)
    obtain ⟨m1, m2⟩ := norm_slidPole_mem hr (slideTurn σ)
    have hv := add_slideVec_pageDir hcos (strandPole x)
    have hn : ∀ y : ℂ, y = slidPole (slideTurn σ) (strandPole x) ∨
        y = conj (slidPole (slideTurn σ) (strandPole x)) → 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4 := by
      rintro y (rfl | rfl)
      · exact ⟨by linarith, by linarith⟩
      · rw [Complex.norm_conj]
        exact ⟨by linarith, by linarith⟩
    have key : ∀ y : ℂ, (strandPole x : ℂ) + slideVec ccw (pageDir (σ / 1000)) = y →
        1 ≤ ‖y‖ → ‖y‖ ≤ 5 / 4 →
        Φ (ringSphere (pagePoint (σ / 1000) (flatOfPole (strandPole x)))) =
          ringSphere (pagePoint (σ / 1000) (flatOfPole y)) := by
      intro y e h1 h2
      rw [ringSphere_pagePoint_flatOfPole (by linarith) hy1,
        ringSphere_pagePoint_flatOfPole (by linarith) h1,
        hmove _ 1 _ (norm_pageDir _) (by norm_num) le_rfl ?_ (by rw [e]; exact h2), e]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    cases ccw
    · have e : (strandPole x : ℂ) + slideVec false (pageDir (σ / 1000)) =
          conj (slidPole (slideTurn σ) (strandPole x)) := by
        rw [show slideVec false (pageDir (σ / 1000)) =
          conj (slideVec true (pageDir (σ / 1000))) by simp [slideVec], slideTurn, ← hv,
          map_add, Complex.conj_ofReal]
      obtain ⟨k1, k2⟩ := hn _ (Or.inr rfl)
      rw [key _ e k1 k2, flatOfPole_conj, handR3_pagePoint, slideFlat]
    · obtain ⟨k1, k2⟩ := hn _ (Or.inl rfl)
      rw [key _ hv k1 k2]
      rfl

/-- A point near enough the axis has radius above one half. -/
theorem half_lt_norm_zPart {X : R3} (h : X 0 ^ 2 + X 1 ^ 2 < 8 / 25) :
    1 / 2 < ‖zPart (ringSphere X)‖ := by
  have hN : (0 : ℝ) < ‖X‖ ^ 2 + 1 := by positivity
  have e := norm_sq_eq_horiz X
  rw [← norm_sq_horiz] at h
  have hw : ‖wPart (ringSphere X)‖ ^ 2 < 3 / 4 := by
    rw [ringSphere, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (X 2), sq_nonneg ‖horiz X‖]
  nlinarith [norm_sq_parts_ringSphere X, norm_nonneg (zPart (ringSphere X))]

/-- The smooth and the slid strand are inside radius `8/25` squared. -/
theorem sq_horiz_blendPoint_lt {σ : ℝ} (hσ : |σ| ≤ 1) {h : ℂ}
    (hh : ‖h‖ ^ 2 ∈ Set.Icc (28 / 100 : ℝ) (30 / 100)) :
    blendPoint σ h 0 ^ 2 + blendPoint σ h 1 ^ 2 < 8 / 25 := by
  obtain ⟨G, hG, e⟩ := exists_horiz_blendPoint hσ
    (h := h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [← norm_sq_horiz, e, norm_smul, Real.norm_of_nonneg (by linarith [hG.1]), mul_pow]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by linarith [hG.1]) hG.2 2) hh.2
    (sq_nonneg _) (sq_nonneg _)) (by norm_num)

variable {n : ℕ} {u : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
  {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}

/-- Combinations of replaced paths replace by the combinations. -/
theorem substitute_combine (w : ℝ) (F G : Strand n → ℝ → R3) (A A' : ℝ → R3) (i : Fin (n + 1))
    (t : ℝ) :
    (1 - w) • substitute q strands a b F A i t + w • substitute q strands a b G A' i t =
      substitute q strands a b (fun s σ => (1 - w) • F s σ + w • G s σ)
        (fun t => (1 - w) • A t + w • A' t) i t := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [substitute, Fin.cases_succ]
    split_ifs with h
    · rfl
    · rw [← add_smul, sub_add_cancel, one_smul]

namespace StrandGaps

/-- Replacing the strands by themselves keeps the path. -/
theorem substitute_vert (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) :
    substitute q strands a b (fun s => vertPoint s.x) (q 0) = q := by
  funext i t
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    rcases hg.mem_or_not_inBox hu hq i t with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, -⟩
    · rw [hg.substitute_of_mem hq hu.strandArcs_vert hs m ⟨hm.1.le, hm.2.le⟩,
        ← hg.apply_eq s hs _ ⟨hm.1.le, hm.2.le⟩]
      have := (hq.periodic s.comp.succ).int_mul m (t - m * (2 * π))
      rw [sub_add_cancel] at this
      exact this.symm
    · exact hg.substitute_of_notMem hq hu.strandArcs_vert h1

/-- **A step of the rounding.**  Along combinations of arcs and of first components the class is
kept. -/
theorem nearIso_step (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) (hP : (realLink u).Embedded)
    {F G : Strand n → ℝ → R3} {A A' : ℝ → R3}
    (hFG : ∀ w ∈ Set.Icc (0 : ℝ) 1, StrandArcs strands fun s σ => (1 - w) • F s σ + w • G s σ)
    {δ : ℝ} (hδ : 0 < δ) (hc : Continuous A) (hc' : Continuous A')
    (hper : Function.Periodic A (2 * π)) (hper' : Function.Periodic A' (2 * π))
    (hAA : ∀ w ∈ Set.Icc (0 : ℝ) 1, LocDir (fun t => (1 - w) • A t + w • A' t) δ ∧
      (∀ t, ((1 - w) • A t + w • A' t) 2 = 0 ∧
        9 / 20 ≤ ((1 - w) • A t + w • A' t) 0 ^ 2 + ((1 - w) • A t + w • A' t) 1 ^ 2 ∧
        ((1 - w) • A t + w • A' t) 0 ^ 2 + ((1 - w) • A t + w • A' t) 1 ^ 2 < 121 / 25) ∧
      ∀ s t, (1 - w) • A s + w • A' s = (1 - w) • A t + w • A' t →
        ∃ k : ℤ, s - t = k * (2 * π))
    {L : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : NearIso (substitute q strands a b F A) L) :
    NearIso (substitute q strands a b G A') L := by
  have hF : StrandArcs strands F := by
    have := hFG 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hG : StrandArcs strands G := by
    have := hFG 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hγ := hq.pos 0
  refine NearIso.of_segment (fun i => hg.continuous_substitute hq hF hc i)
    (fun i => hg.continuous_substitute hq hG hc' i) (periodic_substitute hq hper)
    (periodic_substitute hq hper') (lt_min hδ (by linarith : (0 : ℝ) < γ / 8))
    (fun w hw i j s t e => ?_) (fun w hw i => ?_) hL
  · simp only [substitute_combine] at e
    exact hg.injective_substitute hu hq hP (hFG w hw) (hAA w hw).2.1 (hAA w hw).2.2 i j s t e
  · simp only [substitute_combine]
    exact hg.locDir_substitute hq hP (hFG w hw) (hAA w hw).1 i

end StrandGaps

end Kirby.DualHandles

end
