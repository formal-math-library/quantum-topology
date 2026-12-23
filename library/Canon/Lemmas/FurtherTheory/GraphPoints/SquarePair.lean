/-
Pairs of flat bands in a square.
-/
import Canon.Lemmas.FurtherTheory.GraphPoints.SquareBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pairs of flat bands in a square

Four intervals of width one quarter lie about the heights `±1/2` on the left and right sides of
the square.  They are joined by two straight bands across, or by two half rings, one at each side.

## Main results

* `FurtherTheory.GraphPoints.isRelFramingOf_pair`: two flat bands in the square, ending in the
  four intervals, are a relative framing of their middle lines.
* `FurtherTheory.GraphPoints.isRelFramingOf_across`, `isRelFramingOf_back`: the two pairs.
-/

open scoped Manifold ContDiff
open Set Skein Skein.LadderGraph

noncomputable section

namespace FurtherTheory.GraphPoints

/-- The height `-1/2` of the lower strand or `1/2` of the upper one. -/
def strandMid (j : Fin 2) : ℝ := if j = 1 then 1 / 2 else -(1 / 2)

/-- The four intervals, lower and upper on the left, then on the right, directed as the boundary of
the square. -/
def pairPoints (i : Fin 4) (t : ℝ) : Plane × ℝ :=
  (rung 0 (![(0, -1 / 2 - t / 4), (0, 1 / 2 - t / 4), (1, -1 / 2 + t / 4),
    (1, 1 / 2 + t / 4)] i), 0)

/-- A flat band in the parameters of the square. -/
def flat (g : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : Plane × ℝ := (rung 0 (g q), 0)

/-- The middle line of a band in the parameters of the square. -/
def midLine (g : ℝ × ℝ → ℝ × ℝ) : Set Plane :=
  (fun s => rung 0 (g (s, 0))) '' Icc 0 1

/-- Two flat bands in the square which end in the four intervals, and leave the sides of the square
with a velocity that is not vertical, are a framing of their middle lines. -/
theorem isRelFramingOf_pair {g : Fin 2 → ℝ × ℝ → ℝ × ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (himm : ∀ j, ∀ q ∈ rect, Function.Injective (fderiv ℝ (g j) q))
    (hinj : ∀ j j', ∀ q ∈ rect, ∀ q' ∈ rect, g j q = g j' q' → j = j' ∧ q = q')
    (hin : ∀ j, ∀ q ∈ rect, (g j q).1 ∈ Icc (0 : ℝ) 1 ∧ |(g j q).2| < 1 ∧
      ((g j q).1 = 0 ∨ (g j q).1 = 1 ↔ q.1 = 0 ∨ q.1 = 1))
    (hend : ∀ j, ∃ i i', ∀ t, flat (g j) (0, t) = pairPoints i (-t) ∧
      flat (g j) (1, t) = pairPoints i' t)
    (hall : ∀ i, ∃ j, flat (g j) (0, 0) = pairPoints i 0 ∨ flat (g j) (1, 0) = pairPoints i 0)
    (htr : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∃ e : ℝ, |e| = 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (g j (s, t)).1 = (1 - e) / 2 ∧
      ∃ c, 0 < (1 - 2 * s) * (e * c) ∧ HasDerivAt (fun u => (g j (u, t)).1) c s) :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare pairPoints
      (flat (g 0) '' rect ∪ flat (g 1) '' rect) ((midLine (g 0) ∪ midLine (g 1)) ×ˢ {0}) := by
  have hf : ∀ j, ContDiff ℝ ∞ fun q => rung 0 (g j q) := fun j =>
    contDiff_const.add (rungLinear.contDiff.comp (hg j))
  have hp : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare pairPoints
      (fun i : Fin 0 => i.elim0) (fun j => flat (g j)) := by
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, fun i => i.elim0, fun j => ?_, fun j q hq => ?_,
      fun j j' q hq q' hq' h => ?_, fun i => i.elim0, fun j q hq => ?_,
      fun j => let ⟨i, i', h⟩ := hend j; ⟨i, i', fun t _ => h t⟩, hall⟩
    · exact ((hf j).contMDiff.prodMk contMDiff_const).contMDiffOn
    · have hu : UniqueDiffWithinAt ℝ rect q :=
        ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))) q hq
      have hF : HasFDerivAt (fun q => rung 0 (g j q)) (rungLinear.comp (fderiv ℝ (g j) q)) q :=
        (rungLinear.hasFDerivAt.comp q
          ((hg j).differentiable (by simp) q).hasFDerivAt).const_add _
      rw [show (fun j => flat (g j)) j = fun q => (rung 0 (g j q), (0 : ℝ)) from rfl,
        mfderivWithin_prodMk ((hf j).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt
          mdifferentiableWithinAt_const hu.uniqueMDiffWithinAt,
        mfderivWithin_eq_fderivWithin, mfderivWithin_const, hF.hasFDerivWithinAt.fderivWithin hu]
      intro v v' h
      exact himm j q hq (rungLinear_injective (congrArg Prod.fst h))
    · exact hinj j j' q hq q' hq'
        (rungLinear_injective (add_left_cancel (congrArg Prod.fst h)))
    · obtain ⟨hu, hv, he⟩ := hin j q hq
      refine ⟨⟨⟨?_, ?_⟩, by simp [flat]⟩,
        (mem_regionBoundary_iff (q := g j q) hu hv (by norm_num)).trans he⟩
      · simp [flat]; constructor <;> linarith [hu.1, hu.2]
      · simpa [flat] using abs_le.1 hv.le
  have hset : flat (g 0) '' rect ∪ flat (g 1) '' rect =
      bandSet (fun i : Fin 0 => i.elim0) ∪ arcSet (fun j => flat (g j)) := by
    ext x
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
        exact Or.inr ⟨_, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    · rintro (⟨i, -⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
      · exact i.elim0
      · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with (rfl : j = 0) | (rfl : j = 1)
        · exact Or.inl ⟨(s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
        · exact Or.inr ⟨(s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
  have ht : IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare fun j => flat (g j) := by
    refine isTransverseToBoundary_square hp.2.2.1 fun j s hs => ?_
    obtain ⟨e, he, h⟩ := htr j s hs
    refine ⟨e, he, fun t ht => ?_⟩
    obtain ⟨h0, c, hc, hd⟩ := h t ht
    have hq : (s, t) ∈ rect := by
      refine ⟨?_, ht⟩
      rcases hs with rfl | rfl <;> norm_num
    refine ⟨by simp [flat, h0]; ring, by simpa [flat] using (hin j _ hq).2.1, by simp [flat], 2 * c,
      by linarith, ?_⟩
    exact ((hd.const_mul 2).sub_const 1).hasDerivWithinAt.congr (fun u _ => by simp [flat])
      (by simp [flat])
  refine ⟨⟨0, 2, _, _, hp.isRelBandSystem ht, hset⟩, 0, 2, _, _, hp, hset, ?_⟩
  ext ⟨p, h⟩
  simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, rfl⟩ <;> exact Or.inr ⟨_, s, hs.1, hs.2, rfl⟩
  · rintro (⟨i, -⟩ | ⟨j, s, h0, h1, he⟩)
    · exact i.elim0
    · rw [flat, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, rfl⟩
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with (rfl : j = 0) | (rfl : j = 1)
      · exact Or.inl ⟨s, ⟨h0, h1⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h0, h1⟩, rfl⟩

/-- The straight band across at the height of the strand `j`. -/
def across (j : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, strandMid j + q.2 / 4)

/-- The half ring at the left side for `0` and at the right side for `1`, of mean radius a half in
the plane. -/
def back (j : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ :=
  (strandMid j + 1 / 2 - strandMid j * ((1 / 2 + strandMid j * q.2 / 2) * Real.sin (Real.pi * q.1)),
    -((1 / 2 + strandMid j * q.2 / 2) * Real.cos (Real.pi * q.1)))

/-- The straight pair is a framing of the two segments. -/
theorem isRelFramingOf_across :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare pairPoints
      (flat (across 0) '' rect ∪ flat (across 1) '' rect)
      ((midLine (across 0) ∪ midLine (across 1)) ×ˢ {0}) := by
  refine isRelFramingOf_pair (fun j => by unfold across; fun_prop) (fun j q _ => ?_)
    (fun j j' q hq q' hq' h => ?_) (fun j q hq => ?_) (fun j => ?_) (fun i => ?_)
    fun j s hs => ⟨1 - 2 * s, ?_, fun t _ => ⟨by simp [across], 1, ?_, hasDerivAt_id' s⟩⟩
  · have hd : HasFDerivAt (across j) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      refine HasFDerivAt.prodMk hasFDerivAt_fst ?_
      convert (((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).const_add
        (strandMid j) using 1
      funext p
      simp
      ring
    rw [hd.fderiv]
    intro v v' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp at h1 h2
    exact Prod.ext h1 (by linarith)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [across] at h1 h2
    fin_cases j <;> fin_cases j' <;> simp [strandMid] at h2 ⊢ <;>
      first
      | exact Prod.ext h1 (by linarith)
      | linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2]
  · refine ⟨hq.1, ?_, Iff.rfl⟩
    fin_cases j <;> simp [across, strandMid, abs_lt] <;> constructor <;>
      linarith [hq.2.1, hq.2.2]
  · fin_cases j
    · exact ⟨0, 2, fun t => by simp [flat, across, pairPoints, strandMid]; ring_nf; simp⟩
    · exact ⟨1, 3, fun t => by simp [flat, across, pairPoints, strandMid]; ring_nf⟩
  · refine ⟨![0, 1, 0, 1] i, ?_⟩
    fin_cases i <;> norm_num [flat, across, pairPoints, strandMid]
  · rcases hs with rfl | rfl <;> norm_num
  · rcases hs with rfl | rfl <;> norm_num

/-- The two half rings are a framing of the two half circles. -/
theorem isRelFramingOf_back :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare pairPoints
      (flat (back 0) '' rect ∪ flat (back 1) '' rect)
      ((midLine (back 0) ∪ midLine (back 1)) ×ˢ {0}) := by
  have hrad : ∀ j : Fin 2, ∀ t ∈ Icc (-1 : ℝ) 1,
      1 / 2 + strandMid j * t / 2 ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun j t ht => by
    fin_cases j <;> simp [strandMid] <;> constructor <;> linarith [ht.1, ht.2]
  have hsin : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * s) ∧ Real.sin (Real.pi * s) ≤ 1 ∧
      (Real.sin (Real.pi * s) = 0 ↔ s = 0 ∨ s = 1) := fun s hs => by
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
      (mul_le_of_le_one_right Real.pi_pos.le hs.2), Real.sin_le_one _, fun h => ?_, ?_⟩
    · by_contra hne
      rw [not_or] at hne
      exact (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hne.1)))
        (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hs.2 hne.2))).ne' h
    · rintro (rfl | rfl) <;> simp
  have hm : ∀ j : Fin 2, strandMid j ≠ 0 := fun j => by fin_cases j <;> simp [strandMid]
  refine isRelFramingOf_pair (fun j => by unfold back; fun_prop) (fun j q hq => ?_)
    (fun j j' q hq q' hq' h => ?_) (fun j q hq => ?_) (fun j => ?_) (fun i => ?_) fun j s hs =>
      ⟨-(2 * strandMid j), ?_, fun t ht => ⟨?_, -(strandMid j * ((1 / 2 + strandMid j * t / 2) *
        (Real.cos (Real.pi * s) * Real.pi))), ?_, ?_⟩⟩
  · set r : ℝ := 1 / 2 + strandMid j * q.2 / 2
    set r' : ℝ × ℝ →L[ℝ] ℝ := (strandMid j / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    set θ' : ℝ × ℝ →L[ℝ] ℝ := Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hr : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + strandMid j * q.2 / 2) r' q := by
      rw [show (fun q : ℝ × ℝ => 1 / 2 + strandMid j * q.2 / 2) = fun q => 1 / 2 + r' q from
        funext fun q => by simp [r']; ring]
      exact r'.hasFDerivAt.const_add _
    have hθ : HasFDerivAt (fun q : ℝ × ℝ => Real.pi * q.1) θ' q := θ'.hasFDerivAt (x := q)
    have hd : HasFDerivAt (back j)
        ((-(strandMid j • (r • (Real.cos (Real.pi * q.1) • θ') +
            Real.sin (Real.pi * q.1) • r'))).prod
          (-(r • ((-Real.sin (Real.pi * q.1)) • θ') + Real.cos (Real.pi * q.1) • r'))) q :=
      (((hr.mul hθ.sin).const_mul (strandMid j)).const_sub (strandMid j + 1 / 2)).prodMk
        (hr.mul hθ.cos).neg
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp [r', θ'] at h1 h2
    replace h1 : Real.sin (Real.pi * q.1) * (strandMid j / 2 * v.2) +
        r * (Real.cos (Real.pi * q.1) * (Real.pi * v.1)) = 0 :=
      mul_left_cancel₀ (hm j) (by linarith)
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * q.1)
    have ha : strandMid j / 2 * v.2 = 0 := by
      linear_combination (Real.sin (Real.pi * q.1)) * h1 - (Real.cos (Real.pi * q.1)) * h2 -
        (strandMid j / 2 * v.2) * hcs
    have hb : r * (Real.pi * v.1) = 0 := by
      linear_combination (Real.cos (Real.pi * q.1)) * h1 + (Real.sin (Real.pi * q.1)) * h2 -
        (r * (Real.pi * v.1)) * hcs
    have hr0 : r ≠ 0 :=
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hrad j q.2 hq.2).1).ne'
    exact Prod.ext (by simpa [hr0, Real.pi_ne_zero] using hb) (by simpa [hm j] using ha)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [back] at h1 h2
    obtain ⟨hs0, hs1, -⟩ := hsin q.1 hq.1
    obtain ⟨hs0', hs1', -⟩ := hsin q'.1 hq'.1
    have ha := hrad j q.2 hq.2
    have ha' := hrad j' q'.2 hq'.2
    have hp := mul_le_mul ha.2 hs1 hs0 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hp' := mul_le_mul ha'.2 hs1' hs0' (by norm_num : (0 : ℝ) ≤ 3 / 4)
    obtain rfl : j = j' := by
      fin_cases j <;> fin_cases j' <;> simp [strandMid] at h1 hp hp' ⊢ <;> linarith
    have e1 : (1 / 2 + strandMid j * q.2 / 2) * Real.sin (Real.pi * q.1) =
        (1 / 2 + strandMid j * q'.2 / 2) * Real.sin (Real.pi * q'.1) :=
      mul_left_cancel₀ (hm j) (by linarith)
    have e2 : (1 / 2 + strandMid j * q.2 / 2) * Real.cos (Real.pi * q.1) =
        (1 / 2 + strandMid j * q'.2 / 2) * Real.cos (Real.pi * q'.1) := neg_inj.1 h2
    have hrr : 1 / 2 + strandMid j * q.2 / 2 = 1 / 2 + strandMid j * q'.2 / 2 := by
      refine (sq_eq_sq₀ (by linarith [ha.1]) (by linarith [ha'.1])).1 ?_
      linear_combination
        ((1 / 2 + strandMid j * q.2 / 2) * Real.sin (Real.pi * q.1) +
          (1 / 2 + strandMid j * q'.2 / 2) * Real.sin (Real.pi * q'.1)) * e1 +
        ((1 / 2 + strandMid j * q.2 / 2) * Real.cos (Real.pi * q.1) +
          (1 / 2 + strandMid j * q'.2 / 2) * Real.cos (Real.pi * q'.1)) * e2 -
        (1 / 2 + strandMid j * q.2 / 2) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * q.1) +
        (1 / 2 + strandMid j * q'.2 / 2) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * q'.1)
    rw [← hrr] at e2
    have hq1 : Real.pi * q.1 = Real.pi * q'.1 := Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hq.1.1, mul_le_of_le_one_right Real.pi_pos.le hq.1.2⟩
      ⟨mul_nonneg Real.pi_pos.le hq'.1.1, mul_le_of_le_one_right Real.pi_pos.le hq'.1.2⟩
      (mul_left_cancel₀ (show (0 : ℝ) < 1 / 2 + strandMid j * q.2 / 2 by linarith [ha.1]).ne' e2)
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ Real.pi_ne_zero hq1)
      (mul_left_cancel₀ (hm j) (by linarith))⟩
  · obtain ⟨hs0, hs1, hs⟩ := hsin q.1 hq.1
    have ha := hrad j q.2 hq.2
    have hp := mul_le_mul ha.2 hs1 hs0 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hp0 : 0 ≤ (1 / 2 + strandMid j * q.2 / 2) * Real.sin (Real.pi * q.1) :=
      mul_nonneg (by linarith [ha.1]) hs0
    refine ⟨?_, ?_, ?_⟩
    · fin_cases j <;> simp [back, strandMid] at hp hp0 ⊢ <;> constructor <;> linarith
    · rw [back, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 + strandMid j * q.2 / 2 by
        linarith [ha.1])]
      linarith [mul_le_mul ha.2 (Real.abs_cos_le_one (Real.pi * q.1)) (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    · have h0 : (1 / 2 + strandMid j * q.2 / 2) * Real.sin (Real.pi * q.1) = 0 ↔
          Real.sin (Real.pi * q.1) = 0 := by
        rw [mul_eq_zero, or_iff_right (by linarith [ha.1])]
      rw [← hs, ← h0]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> fin_cases j <;>
        simp only [back, strandMid] at hp hp0 h ⊢ <;> norm_num [-mul_eq_zero] at hp hp0 h ⊢ <;>
        (try rcases h with h | h) <;>
        first
        | linarith
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)
  · fin_cases j
    · exact ⟨0, 1, fun t => by
        simp [flat, back, pairPoints, strandMid]; constructor <;> ring_nf⟩
    · exact ⟨2, 3, fun t => by
        simp [flat, back, pairPoints, strandMid]; constructor <;> ring_nf⟩
  · refine ⟨![0, 0, 1, 1] i, ?_⟩
    fin_cases i <;> norm_num [flat, back, pairPoints, strandMid]
  · fin_cases j <;> norm_num [strandMid]
  · rcases hs with rfl | rfl <;> simp [back] <;> ring
  · have hr := (hrad j t ht).1
    have hm2 : strandMid j * strandMid j = 1 / 4 := by fin_cases j <;> norm_num [strandMid]
    have hcos : (1 - 2 * s) * Real.cos (Real.pi * s) = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hval : (1 - 2 * s) * (-(2 * strandMid j) * -(strandMid j *
        ((1 / 2 + strandMid j * t / 2) * (Real.cos (Real.pi * s) * Real.pi)))) =
        (1 / 2 + strandMid j * t / 2) * Real.pi / 2 := by
      linear_combination 2 * (1 / 2 + strandMid j * t / 2) * Real.pi *
        (strandMid j * strandMid j * hcos + hm2)
    rw [hval]
    exact half_pos (mul_pos (by linarith) Real.pi_pos)
  · have h1 : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * u))
        (Real.cos (Real.pi * s) * Real.pi) s := by
      simpa using ((hasDerivAt_id' s).const_mul Real.pi).sin
    exact ((h1.const_mul (1 / 2 + strandMid j * t / 2)).const_mul (strandMid j)).const_sub _

end FurtherTheory.GraphPoints

end
