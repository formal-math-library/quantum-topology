/-
Exchanging the heights of two ends at a puncture does not change the class in the classical limit.
-/
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Resolutions
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist

/-!
# Exchanging two ends at a puncture

Two links agree outside a standard ball around a puncture.  Inside it the one consists of two
strands of constant heights that end at the puncture, and in the other these strands change places
before they end there.  A half turn about the puncture exchanges the two sides, so both links have
the same two resolutions, and at `q ^ (1/2) = 1` one class.

## Main definition and result

* `FurtherTheory.RogerYang.exchangedStrands`: the two strands that change places.
* `FurtherTheory.RogerYang.mk_eq_of_exchange`: the exchange keeps the class.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang Skein.RogerYang.Quantum Skein.RogerYang.Merge

noncomputable section

namespace FurtherTheory.RogerYang

/-! ### The pictures -/

/-- The height of the strand that is the higher one for `1 ≤ |x|` and the lower one for
`|x| ≤ 1 / 2`. -/
def swapHeight (x : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition (4 / 3 * (1 - x * x))

theorem swapHeight_of_le {x : ℝ} (hx : |x| ≤ 1 / 2) : swapHeight x = -1 := by
  rw [swapHeight, Real.smoothTransition.one_of_one_le]
  · norm_num
  · nlinarith [abs_mul_abs_self x, abs_nonneg x]

theorem swapHeight_of_ge {x : ℝ} (hx : 1 ≤ |x|) : swapHeight x = 1 := by
  rw [swapHeight, Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · nlinarith [abs_mul_abs_self x]

theorem contDiff_swapHeight : ContDiff ℝ ∞ swapHeight :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem abs_swapHeight_le (x : ℝ) : |swapHeight x| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg (4 / 3 * (1 - x * x))
  have h₁ := Real.smoothTransition.le_one (4 / 3 * (1 - x * x))
  rw [swapHeight, abs_le]
  constructor <;> linarith

/-- The two standard strands ending at a puncture with their heights exchanged near the axis: the
ribbon over the negative first axis comes in at height `1` and ends at height `-1`, the one over
the positive first axis comes in at height `-1` and ends at height `1`. -/
def exchangedStrands : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - swapHeight (p 0)| ≤ 1 / 4} ∪
    {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + swapHeight (p 0)| ≤ 1 / 4}

/-- The half turn about the axis, shrunk to the cylinder in which the strands have changed
places. -/
def shrunkTurn (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(p 0) / 6, -(p 1) / 6, p 2]

theorem shrunkTurn_injective : Function.Injective shrunkTurn := fun p q e => by
  have h : ∀ k, shrunkTurn p k = shrunkTurn q k := fun k => by rw [e]
  ext k
  fin_cases k
  · simpa [shrunkTurn] using h 0
  · simpa [shrunkTurn] using h 1
  · simpa [shrunkTurn] using h 2

theorem contDiff_shrunkTurn : ContDiff ℝ ∞ shrunkTurn := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [shrunkTurn] using (hk 0).neg.div_const 6
  · simpa [shrunkTurn] using (hk 1).neg.div_const 6
  · simpa [shrunkTurn] using hk 2

theorem preserves_shrunkTurn :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      shrunkTurn := by
  intro x
  let c : Fin 3 → ℝ := ![-(6)⁻¹, -(6)⁻¹, 1]
  have hd : HasFDerivAt shrunkTurn (fderiv ℝ shrunkTurn x) x :=
    (contDiff_shrunkTurn.differentiable (by simp) x).hasFDerivAt
  have hf : ∀ i v, fderiv ℝ shrunkTurn x v i = c i * v i := fun i v => by
    have hs : HasFDerivAt (fun y => shrunkTurn y i)
        (c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => c i * y i)
          (c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul (c i)
      refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      fin_cases i <;> simp [c, shrunkTurn] <;> ring
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).unique hs
    simpa using DFunLike.congr_fun this v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, hf, c]

theorem shrunkTurn_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    shrunkTurn p ∈ standardBall := by
  have h0 := hp 0
  have h1 := hp 1
  intro k
  fin_cases k
  · simp [shrunkTurn, abs_div]
    linarith
  · simp [shrunkTurn, abs_div]
    linarith
  · simpa [shrunkTurn] using hp 2

/-! ### The bands -/

/-- The standing ribbon over the graph of `g` at the heights `z`. -/
def graphBand (g z : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, g p.1, z p.1 + p.2 / 4]

variable {g z : ℝ → ℝ}

theorem isInnerBand_graphBand (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z) (hg1 : ∀ x, |g x| ≤ 1)
    (hz1 : ∀ x, |z x| ≤ 1) (hg0 : g 0 ≠ 0) (hout : ∀ x, 1 ≤ |x| → g x = 0)
    (hle : ∀ x ≤ -1, z x = 1) (hge : ∀ x, 1 ≤ x → z x = -1) :
    IsInnerBand standardBall (graphBand g z) := by
  have hsm : ContDiff ℝ ∞ (graphBand g z) := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    · simpa [graphBand] using contDiff_fst
    · simpa [graphBand, Function.comp_def] using hg.comp contDiff_fst
    · simpa [graphBand] using (hz.comp contDiff_fst).add (contDiff_snd.div_const 4)
  refine ⟨hsm, fun x s hx => ?_, fun x s hx => ?_, fun p hp => ?_, fun p _ q _ e => ?_,
    fun p _ => (injective_iff_map_eq_zero _).2 fun w hw => ?_, fun p _ h => ?_⟩
  · simp [graphBand, hout x (le_abs.2 (.inr (by linarith))), hle x hx]
  · simp [graphBand, hout x (le_abs.2 (.inl hx)), hge x hx]
  · have h2 : |z p.1 + p.2 / 4| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div]
      have := abs_le.2 hp.2
      norm_num
      linarith [hz1 p.1]
    have h3 : graphBand g z p ∈ standardBall := fun k => by
      fin_cases k
      · simpa [graphBand] using abs_le.2 hp.1
      · simpa [graphBand] using (hg1 p.1).trans (by norm_num)
      · simpa [graphBand] using h2
    exact ⟨h3, h3⟩
  · have h0 : p.1 = q.1 := by simpa [graphBand] using congrArg (fun r => r 0) e
    have h2 : z p.1 + p.2 / 4 = z q.1 + q.2 / 4 := by
      simpa [graphBand] using congrArg (fun r => r 2) e
    rw [h0] at h2
    exact Prod.ext h0 (by linarith)
  · have hd : HasFDerivAt (graphBand g z) (fderiv ℝ (graphBand g z) p) p :=
      (hsm.differentiable (by simp) p).hasFDerivAt
    have hproj : ∀ k, HasFDerivAt (fun q => graphBand g z q k)
        ((EuclideanSpace.proj k).comp (fderiv ℝ (graphBand g z) p)) p := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd
    have e0 := (hproj 0).unique ((hasFDerivAt_fst (p := p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [graphBand]))
    have e2 := (hproj 2).unique ((((hz.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt
      (f := Prod.fst) p hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul (4 : ℝ)⁻¹)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
          simp [graphBand, div_eq_inv_mul]))
    have hw1 : w.1 = 0 := by simpa [hw] using (DFunLike.congr_fun e0 w).symm
    have hw2 : w.2 = 0 := by simpa [hw, hw1] using (DFunLike.congr_fun e2 w).symm
    exact Prod.ext hw1 hw2
  · have hx : p.1 = 0 := by simpa [graphBand] using h.1
    exact hg0 (by simpa [graphBand, hx] using h.2)

/-- The ribbon that joins the exchanged strands on the side `e`. -/
def swapBand (e : ℝ) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  graphBand (fun x => e * (hill (6 * x) / 6)) fun x => swapHeight x * resHeight (6 * x)

theorem bandsIsotopic_swapBand {e : ℝ} (he : |e| = 1) : BandsIsotopic (resBand e) (swapBand e) := by
  let G : ℝ → ℝ → ℝ := fun u x =>
    (1 - familyTime u) * (e * hill x) + familyTime u * (e * (hill (6 * x) / 6))
  let Z : ℝ → ℝ → ℝ := fun u x =>
    (1 - familyTime u) * resHeight x + familyTime u * (swapHeight x * resHeight (6 * x))
  have hconv : ∀ (u a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
      |(1 - familyTime u) * a + familyTime u * b| ≤ 1 := fun u a b ha hb => by
    obtain ⟨h0, h1⟩ := familyTime_mem u
    rw [abs_le] at ha hb ⊢
    constructor <;> nlinarith
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2 := by
    have hτ := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    exact ((contDiff_const.sub hτ).mul (contDiff_const.mul (contDiff_hill.comp contDiff_snd))).add
      (hτ.mul (contDiff_const.mul ((contDiff_hill.comp
        (contDiff_const.mul contDiff_snd)).div_const 6)))
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2 := by
    have hτ := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    exact ((contDiff_const.sub hτ).mul (contDiff_resHeight.comp contDiff_snd)).add
      (hτ.mul ((contDiff_swapHeight.comp contDiff_snd).mul (contDiff_resHeight.comp
        (contDiff_const.mul contDiff_snd))))
  have hhill : ∀ x, |hill x| ≤ 1 := fun x => by
    rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨fun u => graphBand (G u) (Z u), ?_, fun u => isInnerBand_graphBand
    (hG.comp (contDiff_const.prodMk contDiff_id)) (hZ.comp (contDiff_const.prodMk contDiff_id))
    (fun x => hconv u _ _ ?_ ?_) (fun x => hconv u _ _ (abs_resHeight_le x) ?_) ?_
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_, ?_, ?_⟩
  · refine (contDiff_piLp 2).2 fun k => ?_
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    fin_cases k
    · simpa [graphBand, Function.comp_def] using contDiff_fst.comp contDiff_snd
    · simpa [graphBand, Function.comp_def] using hG.comp h1
    · simpa [graphBand] using (hZ.comp h1).add ((contDiff_snd.comp contDiff_snd).div_const 4)
  · rw [abs_mul, he, one_mul]
    exact hhill x
  · rw [abs_mul, he, one_mul, abs_div, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
    linarith [hhill (6 * x)]
  · rw [abs_mul]
    exact mul_le_one₀ (abs_swapHeight_le x) (abs_nonneg _) (abs_resHeight_le _)
  · obtain ⟨h0, h1⟩ := familyTime_mem u
    have he0 : e ≠ 0 := fun h => by simp [h] at he
    have : G u 0 = e * (1 - familyTime u + familyTime u / 6) := by
      simp only [G, mul_zero, hill_zero]
      ring
    rw [this]
    exact mul_ne_zero he0 (by linarith)
  · have h6 : 1 ≤ |6 * x| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      linarith
    simp [G, hill_eq_zero_of_one_le_abs hx, hill_eq_zero_of_one_le_abs h6]
  · simp only [Z, resHeight_of_le hx, resHeight_of_le (show 6 * x ≤ -1 by linarith),
      swapHeight_of_ge (le_abs.2 (.inr (by linarith : 1 ≤ -x)))]
    ring
  · simp only [Z, resHeight_of_ge hx, resHeight_of_ge (show 1 ≤ 6 * x by linarith),
      swapHeight_of_ge (le_abs.2 (.inl hx))]
    ring
  · funext p
    simp [graphBand, G, Z, resBand]
  · funext p
    simp [graphBand, G, Z, swapBand]

/-! ### The sets -/

theorem mem_image_shrunkTurn {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ shrunkTurn '' standardBall ↔ p ∈ standardBall ∧ |p 0| ≤ 1 / 2 ∧ |p 1| ≤ 1 / 2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h0 := hq 0
    have h1 := hq 1
    refine ⟨shrunkTurn_mem_standardBall hq, ?_, ?_⟩ <;> simp [shrunkTurn, abs_div] <;> linarith
  · rintro ⟨hp, h0, h1⟩
    refine ⟨!₂[-(6 * p 0), -(6 * p 1), p 2], fun k => ?_, ?_⟩
    · fin_cases k
      · simp [abs_mul]
        linarith
      · simp [abs_mul]
        linarith
      · simpa using hp 2
    · ext k
      fin_cases k <;> simp [shrunkTurn]

theorem resHeight_neg (x : ℝ) : resHeight (-x) = -resHeight x := by
  rw [resHeight, resHeight, show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring,
    Real.smoothTransition_one_sub]
  ring

/-- In the middle the exchanged strands are the standard ones after a half turn. -/
theorem image_shrunkTurn_strands :
    shrunkTurn '' (punctureStrands ∩ standardBall) =
      exchangedStrands ∩ shrunkTurn '' standardBall := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hqB⟩
    have h0 : |shrunkTurn q 0| ≤ 1 / 2 := (mem_image_shrunkTurn.1 (mem_image_of_mem _ hqB)).2.1
    have hs := swapHeight_of_le h0
    rcases hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine .inr ⟨by simp [shrunkTurn, h1], by simp [shrunkTurn]; linarith, ?_⟩
      rw [hs]
      simpa [shrunkTurn, ← sub_eq_add_neg] using h3
    · refine .inl ⟨by simp [shrunkTurn, h1], by simp [shrunkTurn]; linarith, ?_⟩
      rw [hs]
      simpa [shrunkTurn] using h3
  · rintro ⟨hp, q, hqB, rfl⟩
    refine mem_image_of_mem _ ⟨?_, hqB⟩
    have h0 : |shrunkTurn q 0| ≤ 1 / 2 := (mem_image_shrunkTurn.1 (mem_image_of_mem _ hqB)).2.1
    have hs := swapHeight_of_le h0
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hs] at h3
      simp [shrunkTurn] at h1 h2 h3
      exact .inr ⟨h1, by linarith, by simpa using h3⟩
    · rw [hs] at h3
      simp [shrunkTurn] at h1 h2 h3
      exact .inl ⟨h1, by linarith, by simpa [sub_eq_add_neg] using h3⟩

/-- The joined exchanged strands are a resolution after the half turn. -/
theorem image_swapBand {e : ℝ} (he : |e| = 1) :
    swapBand (-e) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      (exchangedStrands ∩ standardBall) \ shrunkTurn '' standardBall ∪
        shrunkTurn '' (punctureResolution e ∩ standardBall) := by
  have hbig : ∀ {x : ℝ}, 1 / 2 < |x| → hill (6 * x) = 0 ∧
      resHeight (6 * x) = if x < 0 then 1 else -1 := fun {x} hx => by
    refine ⟨hill_eq_zero_of_one_le_abs ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      linarith
    · split_ifs with h
      · rw [abs_of_neg h] at hx
        exact resHeight_of_le (by linarith)
      · rw [abs_of_nonneg (not_lt.1 h)] at hx
        exact resHeight_of_ge (by linarith)
  rw [punctureResolution_inter_standardBall he]
  ext p
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hB : swapBand (-e) (x, s) ∈ standardBall := by
      obtain ⟨F, -, hF, -, h1⟩ := bandsIsotopic_swapBand (e := -e) (by rwa [abs_neg])
      exact h1 ▸ ((hF 1).mem (x, s) ⟨hx, hs⟩).1
    rcases le_or_gt |x| (1 / 2) with h | h
    · refine .inr ⟨resBand e (-(6 * x), s), ⟨(-(6 * x), s), ⟨abs_le.1 ?_, hs⟩, rfl⟩, ?_⟩
      · rw [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
        linarith
      · ext k
        fin_cases k
        · simp [shrunkTurn, resBand, swapBand, graphBand]
        · simp [shrunkTurn, resBand, swapBand, graphBand, hill]
          ring
        · simp [shrunkTurn, resBand, swapBand, graphBand, swapHeight_of_le h, resHeight_neg]
    · obtain ⟨h1, h2⟩ := hbig h
      refine .inl ⟨⟨?_, hB⟩, fun hm => ?_⟩
      · have h4 : |s / 4| ≤ 1 / 4 := by
          rw [abs_div]
          have := abs_le.2 hs
          norm_num
          linarith
        split_ifs at h2 with h3
        · exact .inl ⟨by simp [swapBand, graphBand, h1], by simpa [swapBand, graphBand] using h3.le,
            by simpa [swapBand, graphBand, h2] using h4⟩
        · exact .inr ⟨by simp [swapBand, graphBand, h1],
            by simpa [swapBand, graphBand] using h3, by simpa [swapBand, graphBand, h2] using h4⟩
      · have := (mem_image_shrunkTurn.1 hm).2.1
        simp [swapBand, graphBand] at this
        linarith
  · rintro (⟨⟨hp, hB⟩, hn⟩ | ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩)
    · have hp1 : p 1 = 0 := by rcases hp with h | h <;> exact h.1
      have h : 1 / 2 < |p 0| := by
        by_contra hle
        exact hn (mem_image_shrunkTurn.2 ⟨hB, not_lt.1 hle, by simp [hp1]⟩)
      obtain ⟨h1, h2⟩ := hbig h
      have hp0 : p 0 ≠ 0 := fun h0 => by norm_num [h0] at h
      have h4 : |4 * (p 2 - swapHeight (p 0) * resHeight (6 * p 0))| ≤ 1 := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), h2]
        rcases hp with ⟨-, h5, h6⟩ | ⟨-, h5, h6⟩
        · rw [if_pos (h5.lt_of_ne hp0), mul_one]
          linarith
        · rw [if_neg h5.not_gt, mul_neg_one, sub_neg_eq_add]
          linarith
      refine ⟨(p 0, 4 * (p 2 - swapHeight (p 0) * resHeight (6 * p 0))),
        ⟨abs_le.1 (hB 0), abs_le.1 h4⟩, ?_⟩
      ext k
      fin_cases k
      · simp [swapBand, graphBand]
      · simp [swapBand, graphBand, h1, hp1]
      · simp [swapBand, graphBand]
    · have h : |-x / 6| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
        linarith [abs_le.2 hx]
      refine ⟨(-x / 6, s), ⟨abs_le.1 (h.trans (by norm_num)), hs⟩, ?_⟩
      have h6 : 6 * (-x / 6) = -x := by ring
      ext k
      fin_cases k
      · simp [shrunkTurn, resBand, swapBand, graphBand]
      · simp only [swapBand, graphBand, h6]
        simp [shrunkTurn, resBand, hill]
        ring
      · simp only [swapBand, graphBand, h6, swapHeight_of_le h, resHeight_neg]
        simp [shrunkTurn, resBand]

/-! ### The links -/

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- The shrunk half turn of a puncture ball is a puncture ball. -/
theorem isPunctureBall_comp_shrunkTurn (hφ : IsPunctureBall o V v φ) :
    IsPunctureBall o V v (φ ∘ shrunkTurn) := by
  obtain ⟨hball, ψ, h, hmono, hψ, hval, hiff⟩ := hφ
  refine ⟨⟨hball.1.comp contDiff_shrunkTurn.contMDiff, fun x =>
    Manifold.Orientation.PreservesAt.comp (f := shrunkTurn) (g := φ) (hball.2.1 (shrunkTurn x))
      (preserves_shrunkTurn x) (hball.1.mdifferentiableAt (by simp))
      (contDiff_shrunkTurn.contMDiff.mdifferentiableAt (by simp)), fun p hp q hq e =>
    shrunkTurn_injective (hball.2.2 (shrunkTurn_mem_standardBall hp)
      (shrunkTurn_mem_standardBall hq) e)⟩, fun q => ψ (-q.1 / 6, -q.2 / 6), h, hmono,
    by simpa using hψ, fun p => by simp [hval, shrunkTurn], fun p hp => ?_⟩
  rw [Function.comp_apply, hiff _ (shrunkTurn_mem_standardBall hp)]
  simp [shrunkTurn]

variable [T2Space Sbar]

/-- **Exchanging two ends keeps the class in the classical limit.** -/
theorem mk_eq_of_exchange (R : Type*) [CommRing R] (u : V → Rˣ) (hV : V.Finite)
    (hφ : IsPunctureBall o V v φ) {L L' : Link V}
    (hL : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    (hL' : L'.1 ∩ φ '' standardBall = φ '' (exchangedStrands ∩ standardBall))
    (hout : L.1 \ φ '' standardBall = L'.1 \ φ '' standardBall) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := by
  have hinj := hφ.1.2.2
  have hsub : shrunkTurn '' standardBall ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact shrunkTurn_mem_standardBall hp
  have hv : v ∈ V := by
    obtain ⟨-, ψ, h, -, hψ, hval, hiff⟩ := hφ
    have := (hiff 0 fun k => by simp).2 ⟨rfl, rfl⟩
    rwa [hval, show ((0 : EuclideanSpace ℝ (Fin 3)) 0, (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ((0, 0) : ℝ × ℝ) from rfl, hψ] at this
  -- the second link in the turned ball
  have hL'S : L'.1 ∩ (φ ∘ shrunkTurn) '' standardBall =
      (φ ∘ shrunkTurn) '' (punctureStrands ∩ standardBall) := by
    rw [image_comp, image_comp, image_shrunkTurn_strands]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hp, q, hq, rfl⟩
      obtain ⟨q', ⟨h1, h2⟩, e⟩ := hL'.subset ⟨hp, mem_image_of_mem φ (hsub hq)⟩
      obtain rfl := hinj h2 (hsub hq) e
      exact mem_image_of_mem φ ⟨h1, hq⟩
    · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hL'.symm.subset (mem_image_of_mem φ ⟨h1, hsub h2⟩)).1, mem_image_of_mem φ h2⟩
  obtain ⟨Ll, Lr, hT⟩ := exists_isBallTriple hV hφ hL
  obtain ⟨Ll', Lr', hT'⟩ := exists_isBallTriple hV (isPunctureBall_comp_shrunkTurn hφ) hL'S
  -- the resolutions are joins of one pair of strands by isotopic bands
  obtain ⟨φ', hφ', heq⟩ := exists_isAxisBall_eqOn hV hφ
  have himg : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ standardBall → φ '' S = φ' '' S :=
    fun hS => image_congr fun p hp => (heq (hS hp)).symm
  have hset : L.1 ∩ φ' '' standardBall = φ' '' (punctureStrands ∩ standardBall) := by
    rw [← himg subset_rfl, ← himg inter_subset_right, hL]
  obtain ⟨n, m, c, a, j₁, j₂, c₁, c₂, hc, hpair⟩ := exists_isStrandPair_squash hφ' hset
  have key : ∀ e : ℝ, |e| = 1 → ∀ K K' : Link V,
      K.1 ∩ φ '' standardBall = φ '' (punctureResolution (-e) ∩ standardBall) →
      L.1 \ φ '' standardBall = K.1 \ φ '' standardBall →
      K'.1 ∩ (φ ∘ shrunkTurn) '' standardBall =
        (φ ∘ shrunkTurn) '' (punctureResolution e ∩ standardBall) →
      L'.1 \ (φ ∘ shrunkTurn) '' standardBall = K'.1 \ (φ ∘ shrunkTurn) '' standardBall →
      LinkClass.mk K = LinkClass.mk K' := by
    intro e he K K' h1 h2 h3 h4
    have he' : |-e| = 1 := by rwa [abs_neg]
    have hb := bandsIsotopic_swapBand he'
    have hWr : IsInnerBand standardBall (swapBand (-e)) := by
      obtain ⟨F, -, hF, -, h1⟩ := hb
      exact h1 ▸ hF 1
    have hmid : ∀ W ∈ ({resBand (-e), swapBand (-e)} : Set (ℝ × ℝ → EuclideanSpace ℝ (Fin 3))),
        ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |W p 0| ≤ 3 / 2 ∧ |W p 1| ≤ 3 / 2 := by
      have hhill : ∀ x, |hill x| ≤ 1 := fun x => by
        rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      rintro W (rfl | rfl) p hp
      · refine ⟨(abs_le.2 hp.1).trans (by norm_num), ?_⟩
        simp [resBand, abs_mul, he]
        linarith [hhill p.1]
      · refine ⟨(abs_le.2 hp.1).trans (by norm_num), ?_⟩
        simp [swapBand, graphBand, abs_mul, he, abs_div]
        linarith [hhill (6 * p.1)]
    refine mk_eq_of_isotopic hpair hb ?_ ?_
    · rw [joinSet, ← hc, ← join_squash_eq hφ'.injective hset (isInnerBand_resBand he')
        (hmid _ (.inl rfl)), ← punctureResolution_inter_standardBall he', ← himg subset_rfl,
        ← himg inter_subset_right, ← h1, h2, union_comm, inter_union_sdiff]
    · rw [joinSet, ← hc, ← join_squash_eq hφ'.injective hset hWr (hmid _ (.inr rfl)),
        ← himg subset_rfl, image_swapBand he, ← himg (union_subset (sdiff_subset.trans
          inter_subset_right) ((image_mono inter_subset_right).trans hsub)), image_union,
        ← image_comp, ← h3, hout, ← union_assoc]
      have h5 : L'.1 \ φ '' standardBall ∪ φ '' ((exchangedStrands ∩ standardBall) \
          shrunkTurn '' standardBall) = L'.1 \ (φ ∘ shrunkTurn) '' standardBall := by
        rw [image_comp]
        refine Subset.antisymm ?_ fun x hx => ?_
        · rintro x (⟨hx, hn⟩ | ⟨q, ⟨hq, hn⟩, rfl⟩)
          · exact ⟨hx, fun h => hn (image_mono hsub h)⟩
          · refine ⟨(hL'.symm.subset (mem_image_of_mem φ hq)).1, ?_⟩
            rintro ⟨q', hq', e⟩
            exact hn (hinj (hsub hq') hq.2 e ▸ hq')
        · by_cases hb : x ∈ φ '' standardBall
          · obtain ⟨q, hq, rfl⟩ := hL'.subset ⟨hx.1, hb⟩
            exact .inr (mem_image_of_mem φ ⟨hq, fun h => hx.2 (mem_image_of_mem φ h)⟩)
          · exact .inl ⟨hx.1, hb⟩
      rw [h5, h4, sdiff_union_inter]
  have e₁ : LinkClass.mk Ll = LinkClass.mk Lr' :=
    key (-1) (by simp) Ll Lr' (by rw [neg_neg]; exact hT.2.2.1) hT.2.2.2.2.1 hT'.2.2.2.1
      hT'.2.2.2.2.2
  have e₂ : LinkClass.mk Lr = LinkClass.mk Ll' :=
    key 1 abs_one Lr Ll' hT.2.2.2.1 hT.2.2.2.2.2 hT'.2.2.1 hT'.2.2.2.2.1
  obtain ⟨E, hE⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have rel : ∀ {Lp Ll Lr : Link V}, IsPunctureTriple o v Lp Ll Lr →
      (u ⟨v, hv⟩ : R) • SkeinModule.mk o R 1 u Lp =
        SkeinModule.mk o R 1 u Ll + SkeinModule.mk o R 1 u Lr := by
    intro Lp Ll Lr h
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl (.inl (.inr
      ⟨⟨v, hv⟩, Lp, Ll, Lr, h, ?_⟩))))
    simp [sub_sub]
  refine E.injective ?_
  rw [hE, hE]
  refine (u ⟨v, hv⟩).isUnit.smul_left_cancel.1 ?_
  rw [rel ⟨φ, hT⟩, rel ⟨_, hT'⟩, add_comm]
  simp only [RogerYang.SkeinModule.mk, e₁, e₂]

end FurtherTheory.RogerYang
