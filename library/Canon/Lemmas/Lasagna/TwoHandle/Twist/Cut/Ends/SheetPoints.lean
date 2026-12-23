/-
The points, bases and fields of the two sheets that end the cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.EndMove

/-!
# The sheets at the ends of the cut

Both functions are `x + 1` times a rest that is positive on the strand `x = -1`, so each sheet is
the strand with the band or with the sphere beside it.  The band is drawn over the born arc at
the depth of the born pair, at the radii of at least `3/5`.

## Main definitions and results

* `Lasagna.TwistModel.axisFn`, `Lasagna.TwistModel.bandFn`, `Lasagna.TwistModel.ballFn`: the
  factors.
* `Lasagna.TwistModel.iUnion_cutPieces`: the sheets split.
* `Lasagna.TwistModel.strandPoints`: the strands.
* `Lasagna.TwistModel.bandPoints`: the band.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- The straight strand. -/
def axisFn (q : Slice) : ℝ := q.2 + 1

/-- The band beside the strand in `bornFn`. -/
def bandFn (q : Slice) : ℝ :=
  (1 - rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2)) * (q.2 ^ 2 - q.2 + bornTerm (‖q.1‖ ^ 2)) +
    rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2) * ((q.2 + 1) ^ 2 + 1)

/-- The sphere beside the strand in `fingerFn`. -/
def ballFn (q : Slice) : ℝ := q.2 * (q.2 - 1) + fingerTerm q.1

theorem bornFn_eq_mul : bornFn = fun q => axisFn q * bandFn q := funext fun q => by
  rw [bornFn, axisFn, bandFn]; ring

theorem fingerFn_eq_mul : fingerFn = fun q => axisFn q * ballFn q := rfl

theorem contDiff_bandFn : ContDiff ℝ ∞ bandFn := by
  have hu : ContDiff ℝ ∞ fun q : Slice => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hr : ContDiff ℝ ∞ fun q : Slice => rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2) :=
    contDiff_rise.comp hu
  exact ((contDiff_const.sub hr).mul (((contDiff_snd.pow 2).sub contDiff_snd).add
    (contDiff_bornTerm.comp hu))).add
      (hr.mul (((contDiff_snd.add contDiff_const).pow 2).add contDiff_const))

theorem contDiff_ballFn : ContDiff ℝ ∞ ballFn :=
  (contDiff_snd.mul (contDiff_snd.sub contDiff_const)).add (contDiff_fingerTerm.comp contDiff_fst)

theorem fderiv_axisFn (q : Slice) : fderiv ℝ axisFn q = ContinuousLinearMap.snd ℝ ℂ ℝ :=
  (hasFDerivAt_snd.add_const (1 : ℝ)).fderiv

/-- The band lies over the segment, where the depth is that of the born pair. -/
theorem bandFn_eq_zero {q : Slice} (h : bandFn q = 0) :
    ‖q.1‖ ≤ 7 / 5 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
      bornLag (‖q.1‖ ^ 2) ≤ 1 ∧ q.2 * (1 - q.2) =
        bornLag (‖q.1‖ ^ 2) / (2 * (1 + bornLag (‖q.1‖ ^ 2))) := by
  set u := ‖q.1‖ ^ 2 with hu
  obtain ⟨e0, e1⟩ := rise_mem_Icc (a := 43 / 20) (w := 7 / 100) (u := u)
  have hl := bornLag_nonneg u
  rw [bandFn, ← hu] at h
  set r := rise (43 / 20) (7 / 100) u with hr
  -- the weight is zero
  have hr0 : r = 0 := by
    by_contra hne
    have hbig : 43 / 20 < u := by
      by_contra hle
      exact hne (rise_eq_zero (by norm_num) (not_lt.1 hle))
    have hT := two_le_bornTerm (u := u) (by linarith)
    have hpos : 0 < q.2 ^ 2 - q.2 + bornTerm u := by nlinarith [sq_nonneg (q.2 - 1 / 2)]
    rcases eq_or_lt_of_le e1 with e | e
    · rw [e] at h; nlinarith [sq_nonneg (q.2 + 1)]
    · nlinarith [mul_pos (sub_pos.2 e) hpos, mul_nonneg e0
        (show 0 ≤ (q.2 + 1) ^ 2 + 1 by positivity)]
  rw [hr0] at h
  have hx : q.2 * (1 - q.2) = bornTerm u := by linear_combination -h
  have hsmall : bornTerm u ≤ 1 / 4 := by rw [← hx]; nlinarith [sq_nonneg (q.2 - 1 / 2)]
  have hrise := (rise_mem_Icc (a := 49 / 25) (w := 2 / 25) (u := u)).1
  have hfrac : bornLag u / (2 * (1 + bornLag u)) ≤ 1 / 4 := by
    rw [bornTerm] at hsmall; linarith
  have hlag : bornLag u ≤ 1 := by
    rw [div_le_iff₀ (by linarith)] at hfrac; linarith
  have hn : ‖q.1‖ ≤ 7 / 5 := by
    by_contra hgt
    rw [not_le] at hgt
    have hroot : root u = ‖q.1‖ := by
      rw [root_of_le (by nlinarith), hu, Real.sqrt_sq (norm_nonneg _)]
    have e : bornLag u = 4 * (‖q.1‖ - 1) := by
      rw [bornLag, hroot, bornGrowth_of_le (by linarith), bornBend_eq_self (by linarith)]
      ring
    rw [e] at hlag
    linarith
  have hzero : rise (49 / 25) (2 / 25) u = 0 :=
    rise_eq_zero (by norm_num) (by rw [hu]; nlinarith [norm_nonneg q.1])
  have hx' : q.2 * (1 - q.2) = bornLag u / (2 * (1 + bornLag u)) := by
    rw [hx, bornTerm, hzero]; ring
  have h0 : 0 ≤ q.2 * (1 - q.2) := by rw [hx']; positivity
  refine ⟨hn, ⟨?_, ?_⟩, hlag, hx'⟩ <;> by_contra hc <;> rw [not_le] at hc <;> nlinarith

/-- Below the birth a point of the segment is on the band as soon as it has the depth. -/
theorem bandFn_of_depth {q : Slice} (hn : ‖q.1‖ ≤ 7 / 5)
    (h : q.2 * (1 - q.2) = bornLag (‖q.1‖ ^ 2) / (2 * (1 + bornLag (‖q.1‖ ^ 2)))) :
    bandFn q = 0 := by
  have hu : ‖q.1‖ ^ 2 ≤ 49 / 25 := by nlinarith [norm_nonneg q.1]
  rw [bandFn, rise_eq_zero (a := 43 / 20) (by norm_num) (by linarith), bornTerm,
    rise_eq_zero (a := 49 / 25) (by norm_num) hu]
  linear_combination -h

/-- The height of the born arc at the parameter `pairArg d x`. -/
theorem sin_pairArg {d : ℝ} (hd : d = 1 ∨ d = -1) (x : ℝ) :
    Real.sin (Real.pi * pairArg d x) = 2 * (x * (1 - x)) / (1 - 2 * (x * (1 - x))) := by
  set y := 2 * (x - 1 / 2) with hy
  set t := Real.arctan y with ht
  have e : Real.sin (Real.pi * pairArg d x) = Real.cos (2 * t) := by
    rw [pairArg, show Real.pi * (1 / 2 - d * (2 / Real.pi) * Real.arctan (2 * (x - 1 / 2))) =
      Real.pi / 2 - d * (2 * t) by rw [← hy, ← ht]; field_simp, Real.sin_pi_div_two_sub]
    rcases hd with rfl | rfl <;> simp
  rw [e, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h2 : 0 < 1 - 2 * (x * (1 - x)) := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [show 1 + y ^ 2 = 2 * (1 - 2 * (x * (1 - x))) by rw [hy]; ring,
    eq_div_iff h2.ne']
  linear_combination one_div_mul_cancel (show 2 * (1 - 2 * (x * (1 - x))) ≠ 0 by positivity)

variable {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}

/-- One sheet at `a`. -/
def endPiece (a : Strand k) (Φ : ℂ → ℂ) (p₀ q₀ : ℤ) (f : Slice → ℝ) : Piece m :=
  ⟨a.1, a.direction, Φ, f, cutBaseField Φ p₀ q₀⟩

/-- A product with `x + 1` splits into the two sheets. -/
theorem endPiece_mul {h : Slice → ℝ} (hh : Differentiable ℝ h)
    (h₁ : ∀ q : Slice, q.2 = -1 → 0 < h q)
    (h₂ : ∀ q ∈ window h, -1 < q.2) :
    (endPiece a Φ p₀ q₀ fun q => axisFn q * h q).points T =
        (endPiece a Φ p₀ q₀ axisFn).points T ∪ (endPiece a Φ p₀ q₀ h).points T ∧
      (endPiece a Φ p₀ q₀ fun q => axisFn q * h q).frames T =
        (endPiece a Φ p₀ q₀ axisFn).frames T ∪ (endPiece a Φ p₀ q₀ h).frames T ∧
      (endPiece a Φ p₀ q₀ fun q => axisFn q * h q).normal T =
        (endPiece a Φ p₀ q₀ axisFn).normal T ∪ (endPiece a Φ p₀ q₀ h).normal T := by
  set G : Slice → ℝ := fun q => axisFn q * h q
  have hw : window G = window axisFn ∪ window h := by
    ext q
    simp only [window, G, mem_ofPred_eq, mul_eq_zero, mem_union]
    tauto
  have haxis : ∀ q ∈ window axisFn, q.2 = -1 := fun q hq => by
    have := hq.1; rw [axisFn] at this; linarith
  -- near either part the product is a positive multiple of its factor
  have hd : ∀ q, HasFDerivAt G (axisFn q • fderiv ℝ h q + h q • fderiv ℝ axisFn q) q := fun q => by
    have h1 : HasFDerivAt axisFn (fderiv ℝ axisFn q) q := by
      rw [fderiv_axisFn]; exact hasFDerivAt_snd.add_const (1 : ℝ)
    exact h1.mul (hh q).hasFDerivAt
  have hscale : ∀ (F : Slice → ℝ) (C : Set Slice), (∀ q ∈ C, F q = 0 → G q = 0) →
      (∀ q ∈ C, F q = 0) → (∀ q ∈ C, ∃ c : ℝ, 0 < c ∧ fderiv ℝ G q = c • fderiv ℝ F q) →
      levelFrames G C = levelFrames F C := fun F C hFG hF hc => by
    ext P
    constructor <;> rintro ⟨q, u, v, hq, -, hu, hv, hdet, rfl⟩ <;>
      obtain ⟨c, hc0, hc'⟩ := hc q hq <;> refine ⟨q, u, v, hq, ?_, ?_, ?_, fun n hn => ?_, rfl⟩
    · exact hF q hq
    · simpa [hc', hc0.ne'] using hu
    · simpa [hc', hc0.ne'] using hv
    · exact hdet n (by rw [hc']; exact mul_pos hc0 hn)
    · exact hFG q hq (hF q hq)
    · simp [hc', hu]
    · simp [hc', hv]
    · refine hdet n ?_
      rw [hc'] at hn
      exact pos_of_mul_pos_right hn hc0.le
  have h1 : levelFrames G (window axisFn) = levelFrames axisFn (window axisFn) :=
    hscale _ _ (fun q _ e => by simp [G, e]) (fun q hq => hq.1) fun q hq =>
      ⟨h q, h₁ q (haxis q hq), by
        rw [(hd q).fderiv, show axisFn q = 0 from hq.1, zero_smul, zero_add]⟩
  have h2 : levelFrames G (window h) = levelFrames h (window h) :=
    hscale _ _ (fun q _ e => by simp [G, e]) (fun q hq => hq.1) fun q hq =>
      ⟨axisFn q, by rw [axisFn]; linarith [h₂ q hq], by
        rw [(hd q).fderiv, hq.1, zero_smul, add_zero]⟩
  have hu : levelFrames G (window G) = levelFrames G (window axisFn) ∪
      levelFrames G (window h) := by
    ext P
    rw [hw]
    simp only [levelFrames, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨q, u, v, hq | hq, hr⟩
      exacts [Or.inl ⟨q, u, v, hq, hr⟩, Or.inr ⟨q, u, v, hq, hr⟩]
    · rintro (⟨q, u, v, hq, hr⟩ | ⟨q, u, v, hq, hr⟩)
      exacts [⟨q, u, v, Or.inl hq, hr⟩, ⟨q, u, v, Or.inr hq, hr⟩]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Piece.points, endPiece]
    rw [hw, image_union, image_union]
  · simp only [Piece.frames, endPiece]
    rw [hu, h1, h2, image_union]
  · simp only [Piece.normal, endPiece]
    rw [hw, image_union]
    rfl

/-- The sheets of a product are the strands and the rest. -/
theorem iUnion_cutPieces {h : Slice → ℝ} (hh : Differentiable ℝ h)
    (h₁ : ∀ q : Slice, q.2 = -1 → 0 < h q) (h₂ : ∀ q ∈ window h, -1 < q.2) :
    (⋃ j, (cutPieces a Φ (fun q => axisFn q * h q) (cutBaseField Φ p₀ q₀) j).points T) =
        (⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).points T) ∪
          (endPiece a Φ p₀ q₀ h).points T ∧
      (⋃ j, (cutPieces a Φ (fun q => axisFn q * h q) (cutBaseField Φ p₀ q₀) j).frames T) =
        (⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).frames T) ∪
          (endPiece a Φ p₀ q₀ h).frames T ∧
      (⋃ j, (cutPieces a Φ (fun q => axisFn q * h q) (cutBaseField Φ p₀ q₀) j).normal T) =
        (⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).normal T) ∪
          (endPiece a Φ p₀ q₀ h).normal T := by
  obtain ⟨e1, e2, e3⟩ := endPiece_mul (T := T) (a := a) (Φ := Φ) (p₀ := p₀) (q₀ := q₀) hh h₁ h₂
  simp only [iUnion_option]
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (· ∪ _) e1).trans (union_right_comm _ _ _)
  · exact (congrArg (· ∪ _) e2).trans (union_right_comm _ _ _)
  · exact (congrArg (· ∪ _) e3).trans (union_right_comm _ _ _)

theorem bandFn_pos_of_axis {q : Slice} (h : q.2 = -1) : 0 < bandFn q := by
  obtain ⟨e0, e1⟩ := rise_mem_Icc (a := 43 / 20) (w := 7 / 100) (u := ‖q.1‖ ^ 2)
  have := bornTerm_nonneg (‖q.1‖ ^ 2)
  rw [bandFn, h]
  nlinarith [mul_nonneg (sub_nonneg.2 e1) this]

theorem ballFn_pos_of_axis {q : Slice} (h : q.2 = -1) : 0 < ballFn q := by
  have := (fingerTerm_mem_Icc q.1).1
  rw [ballFn, h]
  linarith

theorem neg_one_lt_of_bandFn {q : Slice} (h : q ∈ window bandFn) : -1 < q.2 := by
  linarith [(bandFn_eq_zero h.1).2.1.1]

theorem ballFn_eq_zero {q : Slice} (h : ballFn q = 0) : q.2 ∈ Icc (0 : ℝ) 1 := by
  have := (fingerTerm_mem_Icc q.1).1
  rw [ballFn] at h
  constructor <;> by_contra hc <;> rw [not_le] at hc <;> nlinarith

theorem neg_one_lt_of_ballFn {q : Slice} (h : q ∈ window ballFn) : -1 < q.2 := by
  linarith [(ballFn_eq_zero h.1).1]

/-! ### Lanes -/

/-- The field of a piece at a lane is a scaled parallel field. -/
theorem Piece.fieldAt_lanePoint {P : Piece m} (hd : P.dir = 1 ∨ P.dir = -1)
    (hc : ContDiff ℝ ∞ P.coord) {ρ t x : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2) {v : ℂ}
    (hv : P.field (lanePoint ρ P.dir t x) = (0, v)) :
    P.fieldAt T (lanePoint ρ P.dir t x) =
      radialField ρ (T.parallelField (P.coord x) (fderiv ℝ P.coord x v) P.idx t) := by
  have e : spin P.dir (shellArg ρ (-P.dir * t)) = shellArg ρ t := by
    rw [spin_shellArg hd]
    rcases hd with h | h <;> simp [h]
  rw [radialField_parallel_eq_radialTube P.idx hρ hρ2]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show radialTube T P.idx (spin P.dir (shellArg ρ (-P.dir * t)), P.coord x) = _
    rw [e]
  · show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord)
      (lift (lanePoint ρ P.dir t x)) (P.field (lanePoint ρ P.dir t x)) = _
    rw [mfderiv_eq_fderiv, hv]
    have hn := norm_lanePoint hρ2.le P.dir t x
    refine (fderiv_sheetMap hd hc (p := lift (lanePoint ρ P.dir t x)) ⟨fun h0 => by
        rw [show (lanePoint ρ P.dir t x).1 = 0 from h0, norm_zero] at hn; linarith,
      show ‖(lanePoint ρ P.dir t x).1‖ < 2 by linarith⟩ _).trans ?_
    show fderiv ℝ (radialTube T P.idx) (spin P.dir (shellArg ρ (-P.dir * t)), P.coord x)
      (spin P.dir 0, _) = _
    rw [e, map_zero]
    rfl

/-- The points of the shell over the lane `x` are its lane points. -/
theorem lane_iff {d : ℝ} (hd : d = 1 ∨ d = -1) {q : Slice} :
    0 ≤ windowFun q ↔ ∃ t, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, q = lanePoint ρ d t q.2 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := windowFun_nonneg_iff.1 h
    obtain ⟨t, ht⟩ := exists_lanePoint hd (ρ := 2 - ‖q.1‖) (q := q) (by ring)
    exact ⟨t, 2 - ‖q.1‖, ⟨by linarith, by linarith⟩, ht⟩
  · rintro ⟨t, ρ, hρ, e⟩
    rw [windowFun_nonneg_iff, e, norm_lanePoint (by linarith [hρ.2])]
    constructor <;> linarith [hρ.1, hρ.2]

variable (a Φ p₀ q₀)

/-- The field of a strand in the disc. -/
def endVec (c : Strand k) (ρ t : ℝ) : ℂ :=
  if c = a then fderiv ℝ Φ (-1) (strandVec Φ p₀ q₀ (lanePoint ρ a.direction t (-1)).1)
  else Complex.I

variable {a Φ p₀ q₀} (hΦ : IsPairChart a Φ)

include hΦ

theorem endVec_of_le (c : Strand k) {ρ : ℝ} (h1 : 19 / 20 ≤ ρ) (h2 : ρ ≤ 1) (t : ℝ) :
    endVec a Φ p₀ q₀ c ρ t = Complex.I := by
  rw [endVec]
  split_ifs with hc
  swap
  · rfl
  set w := (lanePoint ρ a.direction t (-1)).1
  have hu : ‖w‖ ^ 2 ≤ 111 / 100 := by
    rw [norm_lanePoint (by linarith)]
    nlinarith
  have hv : laneVec Φ (-1) ≠ 0 := fun e => by
    have h := fderiv_laneVec hΦ.det_ne (-1)
    rw [e, map_zero] at h
    exact Complex.I_ne_zero h.symm
  obtain ⟨c', hc', e⟩ := exists_eq_smul_angleDir one_ne_zero hv q₀
  have e' : laneVec Φ (-1) = c' • angleDir (laneAngle 1 (laneVec Φ (-1)) + 2 * Real.pi * q₀) := by
    rw [← e]; simp
  have hn : c' = ‖laneVec Φ (-1)‖ := by
    rw [e', norm_smul, Real.norm_of_nonneg hc'.le, angleDir, Complex.norm_def, Complex.normSq_mk,
      show Real.sin _ * Real.sin _ + Real.cos _ * Real.cos _ = 1 from by
        rw [← sq, ← sq, Real.sin_sq_add_cos_sq], Real.sqrt_one, mul_one]
  have hs : strandVec Φ p₀ q₀ w = laneVec Φ (-1) := by
    conv_rhs => rw [e', hn]
    simp only [strandVec]
    rw [bump_eq_zero (Or.inl hu), rise_eq_zero (a := 1 / 4) (by norm_num) (by norm_num),
      fall_eq_one (b := 3 / 2) (by norm_num) (by linarith)]
    simp
  rw [hs]
  have := fderiv_laneVec hΦ.det_ne (-1)
  simpa using this

/-- **The strands.** -/
theorem strandPoints :
    (⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).points T) =
        strandCylinders T (fun (c : Strand k) _ => c.point) ∧
      (⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).normal T) =
        {x | ∃ (c : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
          x = radialField ρ (T.parallelField c.point (endVec a Φ p₀ q₀ c ρ t) c.1 t)} ∧
      ∀ (c : Strand k) (t s : ℝ), 0 < s → ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
        ((⟨ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
            ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4))⟩ :
              TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
          (⟨ρ • (T c.1 (t, c.point) : EuclideanSpace ℝ (Fin 4)),
            ρ • fderiv ℝ (fun y : ℝ × ℂ => (T c.1 y : EuclideanSpace ℝ (Fin 4))) (t, c.point)
              (s * c.direction, 0)⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ∈
          ⋃ j, (cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀) j).frames T := by
  classical
  set P := cutPieces a Φ axisFn (cutBaseField Φ p₀ q₀)
  let x₀ : Option {c : Strand k // c ≠ a} → ℝ := fun j => j.elim (-1) fun _ => 0
  let str : Option {c : Strand k // c ≠ a} → Strand k := fun j => j.elim a fun c => c.1
  have hzero : ∀ j q, (P j).fn q = 0 ↔ q.2 = x₀ j := by
    rintro (_ | c) q
    · show q.2 + 1 = 0 ↔ q.2 = -1
      constructor <;> intro h <;> linarith
    · exact Iff.rfl
  have hd : ∀ j, (P j).dir = 1 ∨ (P j).dir = -1 := by
    rintro (_ | c)
    exacts [a.direction_eq, c.1.direction_eq]
  have hdir : ∀ j, (P j).dir = (str j).direction := by rintro (_ | c) <;> rfl
  have hidx : ∀ j, (P j).idx = (str j).1 := by rintro (_ | c) <;> rfl
  have hpt : ∀ j, (P j).coord (x₀ j) = (str j).point := by
    rintro (_ | c)
    · show Φ ((-1 : ℝ) : ℂ) = a.point
      rw [← hΦ.apply_neg_one]; simp
    · show c.1.point + ((0 : ℝ) : ℂ) = c.1.point
      simp
  have hcd : ∀ j, ContDiff ℝ ∞ (P j).coord := by
    rintro (_ | c)
    exacts [hΦ.contDiff, contDiff_const.add contDiff_id]
  have hsurj : ∀ c : Strand k, ∃ j, str j = c := fun c => by
    by_cases hc : c = a
    exacts [⟨none, hc.symm⟩, ⟨some ⟨c, hc⟩, rfl⟩]
  have hwin : ∀ j q, q ∈ window (P j).fn ↔
      ∃ t, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, q = lanePoint ρ (P j).dir t (x₀ j) := by
    intro j q
    constructor
    · rintro ⟨h0, hw⟩
      obtain ⟨t, ρ, hρ, e⟩ := (lane_iff (hd j)).1 hw
      exact ⟨t, ρ, hρ, by rw [← (hzero j q).1 h0]; exact e⟩
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨(hzero j _).2 rfl, (lane_iff (hd j)).2 ⟨t, ρ, hρ, rfl⟩⟩
  have hfield : ∀ j t ρ, ρ ∈ Icc (1 / 2 : ℝ) 1 → (P j).fieldAt T (lanePoint ρ (P j).dir t (x₀ j)) =
      radialField ρ (T.parallelField (str j).point (endVec a Φ p₀ q₀ (str j) ρ t) (str j).1 t) :=
    fun j t ρ hρ => by
    obtain ⟨v, hv, hv'⟩ : ∃ v, (P j).field (lanePoint ρ (P j).dir t (x₀ j)) = (0, v) ∧
        fderiv ℝ (P j).coord (x₀ j) v = endVec a Φ p₀ q₀ (str j) ρ t := by
      rcases j with _ | c
      · refine ⟨strandVec Φ p₀ q₀ (lanePoint ρ a.direction t (-1)).1, ?_, ?_⟩
        · show ((0 : ℂ), _) = _
          rw [show (lanePoint ρ (P none).dir t (x₀ none)).2 = -1 from rfl,
            rise_eq_zero (a := -(3 / 4)) (by norm_num) (by norm_num)]
          simp [lanePoint]
          rfl
        · rw [show str none = a from rfl, endVec, if_pos rfl]
          show fderiv ℝ Φ ((-1 : ℝ) : ℂ) _ = _
          simp
      · refine ⟨Complex.I, ?_, ?_⟩
        · show ((0 : ℂ), turnVec 0 _) = _
          simp [turnVec]
        · rw [show str (some c) = c.1 from rfl, endVec, if_neg c.2]
          show fderiv ℝ (fun z => c.1.point + z) _ _ = _
          rw [fderiv_strand_coord]
          rfl
    rw [Piece.fieldAt_lanePoint (hd j) (hcd j) (by linarith [hρ.1]) (by linarith [hρ.2]) hv, hv',
      hpt, hidx]
  have hmap : ∀ j t ρ, ρ ∈ Icc (1 / 2 : ℝ) 1 →
      sheetMap T (P j).idx (P j).dir (P j).coord (lift (lanePoint ρ (P j).dir t (x₀ j))) =
        ρ • (T (str j).1 (t, (str j).point) : EuclideanSpace ℝ (Fin 4)) := fun j t ρ hρ => by
    rw [sheetMap_lanePoint (hd j) (by linarith [hρ.2]), hidx, hpt]
  refine ⟨?_, ?_, fun c t s hs ρ hρ => ?_⟩
  · ext x
    simp only [mem_iUnion, Piece.points, mem_image, exists_exists_and_eq_and, strandCylinders,
      mem_ofPred_eq]
    constructor
    · rintro ⟨j, q, hq, rfl⟩
      obtain ⟨t, ρ, hρ, rfl⟩ := (hwin j q).1 hq
      exact ⟨str j, t, ρ, hρ, hmap j t ρ hρ⟩
    · rintro ⟨c, t, ρ, hρ, rfl⟩
      obtain ⟨j, rfl⟩ := hsurj c
      exact ⟨j, _, (hwin j _).2 ⟨t, ρ, hρ, rfl⟩, hmap j t ρ hρ⟩
  · ext x
    simp only [mem_iUnion, Piece.normal, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, q, hq, rfl⟩
      obtain ⟨t, ρ, hρ, rfl⟩ := (hwin j q).1 hq
      exact ⟨str j, t, ρ, hρ, hfield j t ρ hρ⟩
    · rintro ⟨c, t, ρ, hρ, rfl⟩
      obtain ⟨j, rfl⟩ := hsurj c
      exact ⟨j, _, (hwin j _).2 ⟨t, ρ, hρ, rfl⟩, hfield j t ρ hρ⟩
  · obtain ⟨j, rfl⟩ := hsurj c
    refine mem_iUnion.2 ⟨j, ?_⟩
    have hfd : ∀ q : Slice, fderiv ℝ (P j).fn q = ContinuousLinearMap.snd ℝ ℂ ℝ := by
      rcases j with _ | c
      exacts [fderiv_axisFn, fun q => fderiv_snd]
    have hm := Piece.mem_frames_of_lane (T := T) (s := s * (str j).direction) (hd j) (hcd j)
      (ρ := ρ) (τ := t) (x := x₀ j) (by linarith [hρ.1]) (by linarith [hρ.2])
      ((hwin j _).2 ⟨t, ρ, hρ, rfl⟩) (fun v => by rw [hfd]; rfl)
      (by rw [hfd, hdir]; rcases (str j).direction_eq with h | h <;> simp [h, hs])
    rwa [hidx, hpt] at hm

omit hΦ

end Lasagna.TwistModel

end
