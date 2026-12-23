/-
Thinning a box towards its middle line away from its ends.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.SmallMoves
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Thinning a box

Two monotone shears of the cross-sections, one in each coordinate, cut off near the ends of the
box, move the inner part of the box as near to its middle line as wanted.  They keep the parameter
along the line and take the box into itself.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.sideCutoff`: an even cutoff of a coordinate of the cross-section.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.exists_isMoveIn_thin`: the move.
-/

open Set Function Metric IsotopyExtension
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- The even cutoff: `1` up to `a`, `0` from `b` on. -/
def sideCutoff (a b x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

/-- The cutoff is smooth. -/
theorem contDiff_sideCutoff (a b : ℝ) : ContDiff ℝ ∞ (sideCutoff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

/-- The values of the cutoff lie in the unit interval. -/
theorem sideCutoff_mem (a b x : ℝ) : sideCutoff a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The cutoff is `1` in the middle and `0` outside. -/
theorem sideCutoff_spec {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : ℝ) :
    (|x| ≤ a → sideCutoff a b x = 1) ∧ (b ≤ |x| → sideCutoff a b x = 0) := by
  have h : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [sideCutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg ?_ h.le
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  · rw [sideCutoff, Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_div_iff₀ h, ← sq_abs x]
    nlinarith

/-- The cutoff does not increase away from `0`. -/
theorem mul_deriv_sideCutoff_nonpos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : ℝ) :
    x * deriv (sideCutoff a b) x ≤ 0 := by
  have h : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hi : HasDerivAt (fun y : ℝ => (y ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
      (2 * x / (b ^ 2 - a ^ 2)) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (a ^ 2)).div_const (b ^ 2 - a ^ 2)
  have hd : HasDerivAt (sideCutoff a b) (-(deriv Real.smoothTransition
      ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) * (2 * x / (b ^ 2 - a ^ 2)))) x :=
    ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero)
      _).hasDerivAt.comp x hi).const_sub 1
  rw [hd.deriv, mul_neg, neg_nonpos, ← mul_assoc, mul_comm x, mul_assoc]
  refine mul_nonneg Real.smoothTransition.monotone.deriv_nonneg ?_
  rw [← mul_div_assoc]
  exact div_nonneg (by nlinarith [mul_self_nonneg x]) h.le

/-- **A shear of a line**: a family of diffeomorphisms that squeeze `[-a, a]` towards `0` by the
factor `c` and fix the line outside `[-b, b]`. -/
theorem exists_lineSqueeze {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ f g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry f) ∧ ContDiff ℝ ∞ (uncurry g) ∧
      (∀ k x, g k (f k x) = x) ∧ (∀ k x, f k (g k x) = x) ∧
      (∀ k x, k ≤ 0 ∨ b ≤ |x| → f k x = x) ∧ (∀ k x, |f k x| ≤ |x|) ∧
      ∀ x, |x| ≤ a → |f 1 x| ≤ c * |x| := by
  let φ : ℝ → ℝ := fun k => (1 - c) * Real.smoothTransition k
  let F : ℝ × ℝ → ℝ := fun p => p.2 * (1 - φ p.1 * sideCutoff a b p.2)
  have hφ : ∀ k, φ k ∈ Icc 0 (1 - c) := fun k =>
    ⟨mul_nonneg (sub_nonneg.2 hc1) (Real.smoothTransition.nonneg k),
      mul_le_of_le_one_right (sub_nonneg.2 hc1) (Real.smoothTransition.le_one k)⟩
  have hfac : ∀ k x, 1 - φ k * sideCutoff a b x ∈ Icc c 1 := fun k x => by
    obtain ⟨h₁, h₂⟩ := sideCutoff_mem a b x
    obtain ⟨h₃, h₄⟩ := hφ k
    constructor <;> nlinarith
  have hF : ContDiff ℝ ∞ F := contDiff_snd.mul (contDiff_const.sub
    (((contDiff_const.mul Real.smoothTransition.contDiff).comp contDiff_fst).mul
      ((contDiff_sideCutoff a b).comp contDiff_snd)))
  have hd : ∀ k x, 0 < deriv (fun x => F (k, x)) x := fun k x => by
    have h : HasDerivAt (fun x => F (k, x))
        (1 * (1 - φ k * sideCutoff a b x) + x * -(φ k * deriv (sideCutoff a b) x)) x :=
      (hasDerivAt_id x).mul (((((contDiff_sideCutoff a b).differentiable (by simp))
        x).hasDerivAt.const_mul (φ k)).const_sub 1)
    rw [h.deriv]
    nlinarith [(hfac k x).1,
      mul_nonneg (hφ k).1 (neg_nonneg.2 (mul_deriv_sideCutoff_nonpos ha hab x))]
  have hout : ∀ k x, k ≤ 0 ∨ b ≤ |x| → F (k, x) = x := fun k x h => by
    rcases h with h | h
    · simp [F, φ, Real.smoothTransition.zero_of_nonpos h]
    · simp [F, (sideCutoff_spec ha hab x).2 h]
  have hle : ∀ k x, |F (k, x)| ≤ |x| := fun k x => by
    obtain ⟨h₁, h₂⟩ := hfac k x
    rw [show F (k, x) = x * (1 - φ k * sideCutoff a b x) from rfl, abs_mul,
      abs_of_pos (hc.trans_le h₁)]
    exact mul_le_of_le_one_right (abs_nonneg x) h₂
  have hsurj : ∀ k, Surjective fun x => F (k, x) := fun k y => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show -(|y| + |b|) ≤ |y| + |b| by linarith [abs_nonneg y, abs_nonneg b])
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (f := fun x => F (k, x)))
      (show y ∈ Icc (F (k, -(|y| + |b|))) (F (k, |y| + |b|)) by
        have hb : b ≤ abs (|y| + |b|) := (le_abs_self b).trans
          ((le_add_of_nonneg_left (abs_nonneg y)).trans (le_abs_self _))
        rw [hout _ _ (Or.inr (by rwa [abs_neg])), hout _ _ (Or.inr hb)]
        constructor <;> linarith [abs_nonneg b, neg_abs_le y, le_abs_self y])
    exact ⟨x, hx⟩
  obtain ⟨G, hG, hGl, hGr⟩ := Real.exists_contDiff_fibrewise_inverse hF hd hsurj
  refine ⟨fun k x => F (k, x), fun k x => G (k, x), hF, hG, hGl, hGr, hout, hle, fun x hx => ?_⟩
  simp [F, φ, Real.smoothTransition.one, (sideCutoff_spec ha hab x).1 hx, abs_mul,
    abs_of_pos hc, mul_comm]

/-- **Thinning the box away from its ends.** -/
theorem exists_isMoveIn_thin {δ ρ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hρ : 0 < ρ)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hOb : ∀ q ∈ box, q.2.1 ∈ Icc (δ / 2) (1 - δ / 2) → q ∈ O) :
    ∃ Φ, IsMoveIn O Φ ∧ (∀ u q, (Φ u q).2.1 = q.2.1) ∧ (∀ u, MapsTo (Φ u) box box) ∧
      ∀ q ∈ box, q.2.1 ∈ Icc δ (1 - δ) → ‖sectionPos (Φ 1 q)‖ < ρ := by
  -- room about the inner part of the box
  obtain ⟨η, hη, hηO⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := δ / 2) (b := 1 - δ / 2)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).exists_cthickening_subset_open hO
    fun q hq => hOb q ⟨hq.1, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hq.2.2⟩ hq.2.1
  set K : Set (ℝ × ℝ × ℝ) := Icc (-η) (1 + η) ×ˢ Icc (δ / 2) (1 - δ / 2) ×ˢ Icc (-1 - η) (1 + η)
    with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKO : K ⊆ O := fun q hq => by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hq
    refine hηO (mem_cthickening_of_dist_le q (max 0 (min 1 q.1), q.2.1, max (-1) (min 1 q.2.2)) η _
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, h₃,
        le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ ?_)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.2 ?_) (max_le hη.le (abs_le.2 ?_))
    · rcases max_cases 0 (min 1 q.1) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases 1 q.1 with ⟨e', _⟩ | ⟨e', _⟩ <;> constructor <;> linarith
    · rcases max_cases (-1) (min 1 q.2.2) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases 1 q.2.2 with ⟨e', _⟩ | ⟨e', _⟩ <;> constructor <;> linarith
  obtain ⟨c, hc, hc1, hcρ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c < ρ :=
    ⟨min 1 (ρ / 2), lt_min one_pos (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  -- the cutoff near the ends
  have hd : (0 : ℝ) < δ / 2 := by linarith
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 2) / (δ / 2)) *
    Real.smoothTransition ((1 - δ / 2 - t) / (δ / 2))
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ0 : ∀ t ∉ Icc (δ / 2) (1 - δ / 2), χ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : t - δ / 2 ≤ 0) hd.le)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - δ / 2 - t ≤ 0) hd.le)]
  have hχ1 : ∀ t ∈ Icc δ (1 - δ), χ t = 1 := fun t ht => by
    simp [χ, Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith [ht.1] :
      δ / 2 ≤ t - δ / 2)), Real.smoothTransition.one_of_one_le ((one_le_div hd).2
      (by linarith [ht.2] : δ / 2 ≤ 1 - δ / 2 - t))]
  -- the shear in the first coordinate
  obtain ⟨f, f', hf, hf', hfl, hfr, hfo, hfle, hf1⟩ :=
    exists_lineSqueeze (a := 1 / 2) (b := 1 / 2 + η) (by norm_num) (by linarith) hc hc1
  let k : ℝ → ℝ × ℝ × ℝ → ℝ := fun u q =>
    Real.smoothTransition u * (χ q.2.1 * sideCutoff 1 (1 + η) q.2.2)
  have hk : ContDiff ℝ ∞ (uncurry k) := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((hχ.comp (by fun_prop)).mul ((contDiff_sideCutoff _ _).comp (by fun_prop)))
  let X : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u q => (1 / 2 + f (k u q) (q.1 - 1 / 2), q.2)
  have hX : IsMoveIn O X := by
    refine ⟨⟨?_, fun q => ?_, fun u => ⟨⟨fun q => (1 / 2 + f' (k u q) (q.1 - 1 / 2), q.2), ?_,
      fun q => ?_, fun q => ?_⟩, by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩⟩,
      K, hK, hKO, fun u q hq => ?_⟩
    · exact (contDiff_const.add (hf.comp (hk.prodMk (by fun_prop)))).prodMk (by fun_prop)
    · simp [X, k, hfo 0 _ (Or.inl le_rfl)]
    · exact (contDiff_const.add (hf'.comp
        ((hk.comp (contDiff_prodMk_right u)).prodMk (by fun_prop)))).prodMk contDiff_snd
    · simp [X, k, hfl]
    · simp [X, k, hfr]
    · suffices h : f (k u q) (q.1 - 1 / 2) = q.1 - 1 / 2 from
        Prod.ext (show 1 / 2 + f (k u q) (q.1 - 1 / 2) = q.1 by linarith) rfl
      simp only [hKdef, mem_prod, not_and_or] at hq
      rcases hq with h | h | h
      · refine hfo _ _ (Or.inr ?_)
        rcases not_and_or.1 h with h | h <;> rw [not_le] at h
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (le_abs_self _)
      · exact hfo _ _ (Or.inl (by simp [k, hχ0 _ h]))
      · refine hfo _ _ (Or.inl ?_)
        have : 1 + η ≤ |q.2.2| := by
          rcases not_and_or.1 h with h | h <;> rw [not_le] at h
          · exact le_trans (by linarith) (neg_le_abs _)
          · exact le_trans (by linarith) (le_abs_self _)
        simp [k, (sideCutoff_spec zero_le_one (by linarith : (1 : ℝ) < 1 + η) q.2.2).2 this]
  -- the shear in the last coordinate
  obtain ⟨g, g', hg, hg', hgl, hgr, hgo, hgle, hg1⟩ :=
    exists_lineSqueeze (a := 1) (b := 1 + η) zero_le_one (by linarith) hc hc1
  let l : ℝ → ℝ × ℝ × ℝ → ℝ := fun u q =>
    Real.smoothTransition u * (χ q.2.1 * sideCutoff (1 / 2) (1 / 2 + η) (q.1 - 1 / 2))
  have hl : ContDiff ℝ ∞ (uncurry l) := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((hχ.comp (by fun_prop)).mul ((contDiff_sideCutoff _ _).comp (by fun_prop)))
  let Z : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u q => (q.1, q.2.1, g (l u q) q.2.2)
  have hZ : IsMoveIn O Z := by
    refine ⟨⟨?_, fun q => ?_, fun u => ⟨⟨fun q => (q.1, q.2.1, g' (l u q) q.2.2), ?_,
      fun q => ?_, fun q => ?_⟩, by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩⟩,
      K, hK, hKO, fun u q hq => ?_⟩
    · exact (contDiff_fst.comp contDiff_snd).prodMk (ContDiff.prodMk (by fun_prop)
        (hg.comp (hl.prodMk (by fun_prop))))
    · simp [Z, l, hgo 0 _ (Or.inl le_rfl)]
    · exact contDiff_fst.prodMk (ContDiff.prodMk (by fun_prop)
        (hg'.comp ((hl.comp (contDiff_prodMk_right u)).prodMk (by fun_prop))))
    · simp [Z, l, hgl]
    · simp [Z, l, hgr]
    · suffices h : g (l u q) q.2.2 = q.2.2 by simp [Z, h]
      simp only [hKdef, mem_prod, not_and_or] at hq
      rcases hq with h | h | h
      · refine hgo _ _ (Or.inl ?_)
        have : 1 / 2 + η ≤ |q.1 - 1 / 2| := by
          rcases not_and_or.1 h with h | h <;> rw [not_le] at h
          · exact le_trans (by linarith) (neg_le_abs _)
          · exact le_trans (by linarith) (le_abs_self _)
        have e := (sideCutoff_spec (by norm_num) (by linarith : (1 / 2 : ℝ) < 1 / 2 + η) _).2 this
        simp only [l, e, mul_zero, le_refl]
      · exact hgo _ _ (Or.inl (by simp [l, hχ0 _ h]))
      · refine hgo _ _ (Or.inr ?_)
        rcases not_and_or.1 h with h | h <;> rw [not_le] at h
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (le_abs_self _)
  refine ⟨fun u q => Z u (X u q), hX.comp hZ, fun u q => rfl, fun u q hq => ?_, fun q hq ht => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hq
    have hx := (hfle (k u q) (q.1 - 1 / 2)).trans
      (abs_le.2 ⟨by linarith, by linarith⟩ : |q.1 - 1 / 2| ≤ 1 / 2)
    have hz := (hgle (l u (X u q)) q.2.2).trans (abs_le.2 ⟨h₄, h₅⟩)
    show (1 / 2 + f (k u q) (q.1 - 1 / 2), q.2.1, g (l u (X u q)) q.2.2) ∈ box
    exact ⟨⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩, h₃, abs_le.1 hz⟩
  · obtain ⟨⟨h₁, h₂⟩, -, h₄, h₅⟩ := hq
    have hqx : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hqz : |q.2.2| ≤ 1 := abs_le.2 ⟨h₄, h₅⟩
    have hk1 : k 1 q = 1 := by
      simp [k, hχ1 _ ht, Real.smoothTransition.one,
        (sideCutoff_spec zero_le_one (by linarith : (1 : ℝ) < 1 + η) _).1 hqz]
    have hl1 : l 1 (X 1 q) = 1 := by
      have e := (sideCutoff_spec (by norm_num) (by linarith : (1 / 2 : ℝ) < 1 / 2 + η)
        ((X 1 q).1 - 1 / 2)).1 (by simpa [X] using (hfle _ _).trans hqx)
      simp only [l, X, e, hχ1 _ ht, Real.smoothTransition.one, mul_one]
    have hb : ∀ {y : ℝ}, |y| ≤ 1 → c * |y| < ρ := fun hy =>
      (mul_le_of_le_one_right hc.le hy).trans_lt hcρ
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨?_, ?_⟩
    · show |1 / 2 + f (k 1 q) (q.1 - 1 / 2) - 1 / 2| < ρ
      rw [add_sub_cancel_left, hk1]
      exact (hf1 _ hqx).trans_lt (hb (hqx.trans (by norm_num)))
    · show |g (l 1 (X 1 q)) q.2.2| < ρ
      rw [hl1]
      exact (hg1 _ hqz).trans_lt (hb hqz)

end FieldTheoryResults.SurgeryHQFT.Exact

end
