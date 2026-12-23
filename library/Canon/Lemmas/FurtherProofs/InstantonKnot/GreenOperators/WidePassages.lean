/-
Terms on a wide strip which go from one static term to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Passages
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideLines

/-!
# Passages between static terms on a wide strip

A slow passage from one static term on a wide strip to another one is such a term again: the walls
of both terms move slowly into each other.

## Main definition

* `FurtherProofs.InstantonKnot.stripPassage k S S'`: the passage from the potential `S` to `S'`
  with the speed `k`.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSlowWall_stripPassage`: thin walls move slowly into each
  other.
* `FurtherProofs.InstantonKnot.pageStripTerm_stripPassage`: the term of a passage.
* `FurtherProofs.InstantonKnot.isWideTerm_passage`: **passages between static terms.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open AffineMap (lineMap lineMap_apply_module)
open FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The passage** from `S` to `S'` with the speed `k`, both at the time `0`. -/
def stripPassage (k : ℝ) (S S' : ℝ × ℝ →ᵇ E) : ℝ × ℝ →ᵇ E :=
  .ofNormedAddCommGroup (fun p => lineMap (S (p.1, 0)) (S' (p.1, 0)) (Real.sigmoid (k * p.2)))
    (by
      simp only [lineMap_apply_module]
      have h1 : Continuous fun p : ℝ × ℝ => Real.sigmoid (k * p.2) :=
        continuous_sigmoid.comp (continuous_const.mul continuous_snd)
      fun_prop)
    (max ‖S‖ ‖S'‖) fun p => by
      rw [← mem_closedBall_zero_iff]
      exact (convex_closedBall 0 _).lineMap_mem
        (mem_closedBall_zero_iff.2 ((S.norm_coe_le_norm _).trans (le_max_left _ _)))
        (mem_closedBall_zero_iff.2 ((S'.norm_coe_le_norm _).trans (le_max_right _ _)))
          ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

theorem stripPassage_apply (k : ℝ) (S S' : ℝ × ℝ →ᵇ E) (s t : ℝ) :
    stripPassage k S S' (s, t) = lineMap (S (s, 0)) (S' (s, 0)) (Real.sigmoid (k * t)) := rfl

theorem norm_stripPassage_le (k : ℝ) (S S' : ℝ × ℝ →ᵇ E) :
    ‖stripPassage k S S'‖ ≤ max ‖S‖ ‖S'‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    ((norm_nonneg S).trans (le_max_left _ _)) _

section Walls

variable {d : ℕ} {K κ r L α β k : ℝ}

private theorem stripPassage_mul (k : ℝ) (m n : ℝ × ℝ →ᵇ ℝ) (s t : ℝ) :
    stripPassage k m n (s, t) =
      (1 - Real.sigmoid (k * t)) * m (s, 0) + Real.sigmoid (k * t) * n (s, 0) := by
  rw [stripPassage_apply, lineMap_apply_module, smul_eq_mul, smul_eq_mul]

/-- The derivative of a passage in the time. -/
private def passageDeriv (k : ℝ) (m n : ℝ × ℝ →ᵇ ℝ) : ℝ × ℝ →ᵇ ℝ :=
  k • (stripPassage k 0 1 * (1 - stripPassage k 0 1) * (stripPassage 0 n n - stripPassage 0 m m))

private theorem passageDeriv_apply (k : ℝ) (m n : ℝ × ℝ →ᵇ ℝ) (s t : ℝ) :
    passageDeriv k m n (s, t) =
      k * (Real.sigmoid (k * t) * (1 - Real.sigmoid (k * t)) * (n (s, 0) - m (s, 0))) := by
  simp only [passageDeriv, BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_mul,
    BoundedContinuousFunction.coe_sub, Pi.mul_apply, Pi.sub_apply, stripPassage_mul, smul_eq_mul,
    BoundedContinuousFunction.coe_zero, BoundedContinuousFunction.coe_one, Pi.zero_apply,
    Pi.one_apply]
  ring

private theorem hasDerivAt_stripPassage (k : ℝ) (m n : ℝ × ℝ →ᵇ ℝ) (s t : ℝ) :
    HasDerivAt (fun t => stripPassage k m n (s, t)) (passageDeriv k m n (s, t)) t := by
  have h1 := (Real.hasDerivAt_sigmoid (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  simp only [stripPassage_mul, passageDeriv_apply]
  refine (((h1.const_sub 1).mul_const (m (s, 0))).add (h1.mul_const (n (s, 0)))).congr_deriv ?_
  ring

/-- The derivative of a passage is small compared to the passage. -/
private theorem abs_passage_le {x y i p : ℝ} (hx : -i ≤ x) (hy : -i ≤ y) (hp : p ∈ Icc (0 : ℝ) 1) :
    p * (1 - p) * |y - x| ≤ |(1 - p) * x + p * y| + i := by
  have h1 : |y - x| ≤ (x + i) + (y + i) := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.2 hp.2)
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  have h4 := le_abs_self ((1 - p) * x + p * y)
  nlinarith [mul_nonneg (sq_nonneg (1 - p)) (neg_le_iff_add_nonneg.1 hx),
    mul_nonneg (sq_nonneg p) (neg_le_iff_add_nonneg.1 hy)]

/-- **Thin walls move slowly** into each other. -/
theorem exists_isSlowWall_stripPassage {B B' : Set ℝ} {m c n e : ℝ × ℝ →ᵇ ℝ}
    (h : IsThinWall K r α β B (timeSlice m 0) (timeSlice c 0))
    (h' : IsThinWall K r α β B' (timeSlice n 0) (timeSlice e 0)) (hK : 0 < K) (hr : 0 < r)
    (hk : |k| ≤ κ) : ∃ m' c',
      IsSlowWall (2 * K) κ r α β (B ∪ B') (stripPassage k m n) m' (stripPassage k c e) c' := by
  let i (s : ℝ) : ℝ := (B ∪ B').indicator (fun _ => K / r) s
  have hKr : 0 ≤ K / r := by positivity
  have h1 (s : ℝ) : (B ∪ B').indicator (fun _ => 2 * K / r) s = 2 * i s := by
    simp only [i, indicator]
    split_ifs <;> ring
  have h2 (s : ℝ) : 0 ≤ i s := indicator_nonneg (fun _ _ => hKr) s
  have h3 (s : ℝ) : B.indicator (fun _ => K / r) s ≤ i s :=
    indicator_le_indicator_of_subset subset_union_left (fun _ => hKr) s
  have h4 (s : ℝ) : B'.indicator (fun _ => K / r) s ≤ i s :=
    indicator_le_indicator_of_subset subset_union_right (fun _ => hKr) s
  have hp (t : ℝ) : Real.sigmoid (k * t) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  have hc {s : ℝ} (hs : s ∈ Icc α β) : |c (s, 0)| ≤ i s := (h.shear hs).trans (h3 s)
  have he {s : ℝ} (hs : s ∈ Icc α β) : |e (s, 0)| ≤ i s := (h'.shear hs).trans (h4 s)
  refine ⟨passageDeriv k m n, passageDeriv k c e,
    fun t => ⟨h.measurableSet.union h'.measurableSet, ?_,
    fun hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_⟩,
    fun hs t => hasDerivAt_stripPassage k m n _ t, fun hs t => hasDerivAt_stripPassage k c e _ t,
    fun {s} hs t => ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add h.volume_le h'.volume_le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  · have h5 := h.page hs
    have h6 := h'.page hs
    simp only [timeSlice_apply] at h5 h6
    simp [stripPassage_mul, h5, h6]
  · have h5 := ((neg_le_neg (h3 s)).trans (h.left hs))
    have h6 := ((neg_le_neg (h4 s)).trans (h'.left hs))
    simp only [timeSlice_apply] at h5 h6
    rw [h1, timeSlice_apply, stripPassage_mul]
    nlinarith [(hp t).1, (hp t).2, h2 s, mul_le_mul_of_nonneg_left h6 (hp t).1,
      mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (hp t).2)]
  · have h5 := (h.right hs).trans (h3 s)
    have h6 := (h'.right hs).trans (h4 s)
    simp only [timeSlice_apply] at h5 h6
    rw [h1, timeSlice_apply, stripPassage_mul]
    nlinarith [(hp t).1, (hp t).2, h2 s, mul_le_mul_of_nonneg_left h6 (hp t).1,
      mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (hp t).2)]
  · rw [h1, timeSlice_apply, stripPassage_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp t).1, abs_of_nonneg (sub_nonneg.2 (hp t).2)]
    nlinarith [(hp t).1, (hp t).2, h2 s, mul_le_mul_of_nonneg_left (he hs) (hp t).1,
      mul_le_mul_of_nonneg_left (hc hs) (sub_nonneg.2 (hp t).2)]
  · set p := Real.sigmoid (k * t) with hpt
    have h5 : p * (1 - p) * |n (s, 0) - m (s, 0)| ≤ |stripPassage k m n (s, t)| + i s := by
      rw [stripPassage_mul, ← hpt]
      rcases le_total s 0 with h6 | h6
      · exact abs_passage_le ((neg_le_neg (h3 s)).trans (h.left ⟨hs.1, h6⟩))
          ((neg_le_neg (h4 s)).trans (h'.left ⟨hs.1, h6⟩)) (hp t)
      rcases le_total s 1 with h7 | h7
      · have h8 := (h.page ⟨h6, h7⟩).1
        have h9 := (h'.page ⟨h6, h7⟩).1
        rw [timeSlice_apply] at h8 h9
        simp [h8, h9, h2]
      · have h8 := abs_passage_le (neg_le_neg ((h.right ⟨h7, hs.2⟩).trans (h3 s)))
          (neg_le_neg ((h'.right ⟨h7, hs.2⟩).trans (h4 s))) (hp t)
        rw [timeSlice_apply, timeSlice_apply, neg_sub_neg, abs_sub_comm, mul_neg, mul_neg,
          ← neg_add, abs_neg] at h8
        exact h8
    have h6 : 2 * (p * (1 - p) * |e (s, 0) - c (s, 0)|) ≤ i s := by
      have h7 := (abs_sub (e (s, 0)) (c (s, 0))).trans (add_le_add (he hs) (hc hs))
      have h8 : 0 ≤ p * (1 - p) := mul_nonneg (hp t).1 (sub_nonneg.2 (hp t).2)
      nlinarith [mul_le_mul_of_nonneg_left h7 h8, mul_nonneg (sq_nonneg (2 * p - 1)) (h2 s)]
    have h7 : 0 ≤ p * (1 - p) := mul_nonneg (hp t).1 (sub_nonneg.2 (hp t).2)
    rw [passageDeriv_apply, passageDeriv_apply, ← hpt, abs_mul, abs_mul k, abs_mul (p * (1 - p)),
      abs_mul (p * (1 - p)), abs_of_nonneg h7, h1]
    have h8 : p * (1 - p) * |n (s, 0) - m (s, 0)| + 2 * (p * (1 - p) * |e (s, 0) - c (s, 0)|) ≤
        |stripPassage k m n (s, t)| + 2 * i s := by linarith
    refine le_trans ?_ (mul_le_mul hk h8 (by positivity) ((abs_nonneg k).trans hk))
    linarith

private theorem timeSlice_stripPassage (k t : ℝ) (S S' : ℝ × ℝ →ᵇ E) :
    timeSlice (stripPassage k S S') t = (1 - Real.sigmoid (k * t)) • timeSlice S 0 +
      Real.sigmoid (k * t) • timeSlice S' 0 := by
  ext1 s
  exact lineMap_apply_module _ _ _

theorem sliceTerm_stripPassage (k t : ℝ)
    (S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    sliceTerm α β (stripPassage k S S') t =
      lineMap (sliceTerm α β S 0) (sliceTerm α β S' 0) (Real.sigmoid (k * t)) := by
  rw [lineMap_apply_module, sliceTerm_apply, timeSlice_stripPassage, map_add, map_smul, map_smul]
  rfl

theorem wallField_stripPassage (k : ℝ) (m c n e : Fin d → ℝ × ℝ →ᵇ ℝ) :
    wallField (fun j => stripPassage k (m j) (n j)) (fun j => stripPassage k (c j) (e j)) =
      stripPassage k (wallField m c) (wallField n e) := by
  ext ⟨s, t⟩ a j
  simp only [wallField_apply, stripPassage_apply, lineMap_apply_module, add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, wallMap_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private theorem pageStripTerm_apply_lineMap (k t : ℝ)
    (S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    pageStripTerm α β (stripPassage k S S') t =
      lineMap (pageStripTerm α β S 0) (pageStripTerm α β S' 0) (Real.sigmoid (k * t)) := by
  simp only [pageStripTerm_apply, sliceTerm_stripPassage, lineMap_apply_module]
  ext1 x
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul]
  module

/-- **The term of a passage** between static terms. -/
theorem pageStripTerm_stripPassage
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b b' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (hS : pageStripTerm α β S = .const ℝ b) (hS' : pageStripTerm α β S' = .const ℝ b') :
    pageStripTerm α β (stripPassage k S S') = passage k b b' := by
  ext1 t
  rw [pageStripTerm_apply_lineMap, hS, hS']
  rfl

/-- The bound of a thin wall may be larger. -/
theorem _root_.FloerAnalysis.IsThinWall.mono {K' : ℝ} {B : Set ℝ} {m c : ℝ → ℝ} (hr : 0 < r)
    (hK : K ≤ K') (h : IsThinWall K r α β B m c) : IsThinWall K' r α β B m c := by
  have h1 (s : ℝ) : B.indicator (fun _ => K / r) s ≤ B.indicator (fun _ => K' / r) s :=
    indicator_le_indicator (div_le_div_of_nonneg_right hK hr.le)
  exact ⟨h.measurableSet, h.volume_le.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hK hr.le)), h.page, fun hs => (neg_le_neg (h1 _)).trans (h.left hs),
      fun hs => (h.right hs).trans (h1 _), fun hs => (h.shear hs).trans (h1 _)⟩

/-- The bounds of the walls may be larger. -/
theorem IsSlowWall.mono {K' κ' : ℝ} {B : Set ℝ} {m m' c c' : ℝ × ℝ →ᵇ ℝ} (hr : 0 < r)
    (hK : |K| ≤ K') (hκ : |κ| ≤ κ') (h : IsSlowWall K κ r α β B m m' c c') :
    IsSlowWall K' κ' r α β B m m' c c' := by
  refine ⟨fun t => (h.isThinWall t).mono hr ((le_abs_self K).trans hK), h.hasDerivAt_mass,
    h.hasDerivAt_shear, fun {s} hs t => (h.rate hs t).trans ((le_abs_self _).trans ?_)⟩
  rw [abs_mul]
  refine mul_le_mul hκ ?_ (abs_nonneg _) ((abs_nonneg κ).trans hκ)
  refine (abs_add_le _ _).trans (add_le_add (abs_abs _).le ?_)
  by_cases hs : s ∈ B
  · rw [indicator_of_mem hs, indicator_of_mem hs, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hK hr.le
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, abs_zero]

/-- The bound of the walls may be larger. -/
theorem IsWideTerm.mono {K' : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hK : K ≤ K')
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWideTerm K κ r L α β Q b) : IsWideTerm K' κ r L α β Q b := by
  obtain ⟨B, m, m', c, c', S, hw, hS, hb⟩ := h
  have h1 (j : Fin d) (s : ℝ) :
      (B j).indicator (fun _ => K / r) s ≤ (B j).indicator (fun _ => K' / r) s :=
    indicator_le_indicator (div_le_div_of_nonneg_right hK hr.le)
  exact ⟨B, m, m', c, c', S, fun j => ⟨fun t => ((hw j).isThinWall t).mono hr hK,
    (hw j).hasDerivAt_mass, (hw j).hasDerivAt_shear, fun {s} hs t => ((hw j).rate hs t).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (h1 j s) _) hκ)⟩, hS, hb⟩

/-- **Passages between static terms** on the wide strip are terms on the wide strip. -/
theorem isWideTerm_passage
    {Q Q' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {b b' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (h : IsWideTerm K κ r L α β Q (.const ℝ b)) (h' : IsWideTerm K κ r L α β Q' (.const ℝ b'))
    (hK : 0 < K) (hr : 0 < r) (hk : |k| ≤ κ) :
    IsWideTerm (2 * K) κ r L α β (stripPassage k Q Q') (passage k b b') := by
  obtain ⟨B, m, m', c, c', S, hw, hS, hb⟩ := h
  obtain ⟨B', n, n', e, e', S', hw', hS', hb'⟩ := h'
  choose o o' ho using fun j => exists_isSlowWall_stripPassage ((hw j).isThinWall 0)
    ((hw' j).isThinWall 0) hK hr hk
  refine ⟨fun j => B j ∪ B' j, _, o, _, o', stripPassage k S S', ho, ?_, ?_⟩
  · refine (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans hS)).2 fun ⟨s, t⟩ => ?_
    have h1 := (convex_closedBall (0 : EuclideanSpace ℂ (Fin d) →L[ℝ] _) L).lineMap_mem
      (mem_closedBall_zero_iff.2 (((S - Q).norm_coe_le_norm (s, 0)).trans hS))
      (mem_closedBall_zero_iff.2 (((S' - Q').norm_coe_le_norm (s, 0)).trans hS'))
      (t := Real.sigmoid (k * t)) ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    rw [mem_closedBall_zero_iff] at h1
    refine le_of_eq_of_le (congrArg _ ?_) h1
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, stripPassage_apply,
      lineMap_apply_module]
    module
  · ext1 t
    have h1 := DFunLike.congr_fun hb 0
    have h2 := DFunLike.congr_fun hb' 0
    simp only [BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_add,
      Pi.add_apply] at h1 h2 ⊢
    rw [wallField_stripPassage, sliceTerm_stripPassage, pageStripTerm_apply_lineMap, passage_apply,
      h1, h2]
    simp only [lineMap_apply_module]
    module

end Walls

end FurtherProofs.InstantonKnot
