/-
The iterated integral of an integrable word cut at four levels.
-/
import Canon.Lemmas.Kontsevich.Plat.TermLimit

/-!
# Cutting an iterated integral at four levels

If the integrand of a word is integrable and a beginning of the word has a nonzero iterated
integral above a level, then the rest of the word has an integrable integrand below the level,
and symmetrically.  Hence the iterated integral of an integrable word can be cut at four levels
`a ≥ a' ≥ b' ≥ b` though the pieces need not all be integrable.

* `Kontsevich.Closing.integrableOn_drop`, `Kontsevich.Closing.integrableOn_take`: the other
  piece is integrable.
* `Kontsevich.Closing.listIntegral_eq_convCoeff_levels`: the cut at four levels.
-/

open MeasureTheory Set Filter KZAssociator

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance Plat

variable (M : Picture)

/-- Decreasing heights above a level. -/
def upperSet (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) :=
  {τ | ∀ i, a < τ i} ∩ {τ | StrictAnti τ}

/-- Decreasing heights below a level. -/
def lowerSet (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) :=
  {τ | ∀ i, τ i < a} ∩ {τ | StrictAnti τ}

/-- The sequences above a level form a measurable set. -/
theorem measurableSet_forall_lt (k : ℕ) (a : ℝ) :
    MeasurableSet {τ : Fin k → ℝ | ∀ i, a < τ i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The sequences below a level form a measurable set. -/
theorem measurableSet_forall_gt (k : ℕ) (a : ℝ) :
    MeasurableSet {τ : Fin k → ℝ | ∀ i, τ i < a} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const

/-- The integrand of a cut word is integrable on the product of the two regions. -/
theorem integrable_prod_cut {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ) (k : Fin (m + 1))
    (hw : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ}) :
    Integrable (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) =>
        M.wordIntegrand (wordTake w k) p.1 * M.wordIntegrand (wordDrop w k) p.2)
      ((volume.restrict (upperSet k a)).prod (volume.restrict (lowerSet (m - k) a))) := by
  have h1 : IntegrableOn (M.wordIntegrand w) (splitSet m a k) := hw.mono_set fun τ hτ => hτ.1
  have h2 : cutGlue m k ⁻¹' splitSet m a k = upperSet k a ×ˢ lowerSet (m - k) a := by
    ext p
    rw [mem_preimage, cutGlue_mem_splitSet_iff]
    simp [upperSet, lowerSet, and_comm, and_left_comm, and_assoc]
  rw [← (measurePreserving_cutGlue m k).integrableOn_comp_preimage
    (cutGlue m k).measurableEmbedding, h2] at h1
  rw [Measure.prod_restrict]
  exact h1.congr (Eventually.of_forall fun p => M.wordIntegrand_cutGlue w k p)

/-- **The end of an integrable word.**  If the beginning has a nonzero iterated integral above a
level, the end is integrable below it. -/
theorem integrableOn_drop {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ) (k : Fin (m + 1))
    (hw : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ})
    (h : (M.clipBelow a).wordIntegral (wordTake w k) ≠ 0) :
    IntegrableOn ((M.clipAbove a).wordIntegrand (wordDrop w k))
      {τ : Fin (m - k) → ℝ | StrictAnti τ} := by
  rw [M.wordIntegrand_clipAbove_eq_indicator, integrableOn_indicator_iff
    (measurableSet_forall_gt _ a)]
  obtain ⟨x, hx0, hx⟩ : ∃ x, M.wordIntegrand (wordTake w k) x ≠ 0 ∧
      Integrable (fun y => M.wordIntegrand (wordTake w k) x * M.wordIntegrand (wordDrop w k) y)
        (volume.restrict (lowerSet (m - k) a)) := by
    by_contra hne
    push Not at hne
    refine h ?_
    unfold Picture.wordIntegral
    simp only [M.wordIntegrand_clipBelow_eq_indicator]
    rw [setIntegral_indicator (measurableSet_forall_lt _ a), inter_comm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(integrable_prod_cut M w a k hw).prod_right_ae] with x hx
    by_contra hx0
    exact hne x hx0 hx
  have h1 := hx.const_mul (M.wordIntegrand (wordTake w k) x)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hx0, one_mul, lowerSet] at h1
  exact h1

/-- **The beginning of an integrable word.**  If the end has a nonzero iterated integral below a
level, the beginning is integrable above it. -/
theorem integrableOn_take {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ) (k : Fin (m + 1))
    (hw : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ})
    (h : (M.clipAbove a).wordIntegral (wordDrop w k) ≠ 0) :
    IntegrableOn ((M.clipBelow a).wordIntegrand (wordTake w k))
      {τ : Fin k → ℝ | StrictAnti τ} := by
  rw [M.wordIntegrand_clipBelow_eq_indicator, integrableOn_indicator_iff
    (measurableSet_forall_lt _ a)]
  obtain ⟨y, hy0, hy⟩ : ∃ y, M.wordIntegrand (wordDrop w k) y ≠ 0 ∧
      Integrable (fun x => M.wordIntegrand (wordTake w k) x * M.wordIntegrand (wordDrop w k) y)
        (volume.restrict (upperSet k a)) := by
    by_contra hne
    push Not at hne
    refine h ?_
    unfold Picture.wordIntegral
    simp only [M.wordIntegrand_clipAbove_eq_indicator]
    rw [setIntegral_indicator (measurableSet_forall_gt _ a), inter_comm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(integrable_prod_cut M w a k hw).prod_left_ae] with y hy
    by_contra hy0
    exact hne y hy0 hy
  have h1 := hy.mul_const (M.wordIntegrand (wordDrop w k) y)⁻¹
  simp only [mul_assoc, mul_inv_cancel₀ hy0, mul_one, upperSet] at h1
  exact h1

/-- The end of an integrable list of letters. -/
theorem integrableOn_list_drop (l : List (Fin M.c × Fin M.c)) (a : ℝ) {i : ℕ} (hi : i ≤ l.length)
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ})
    (h : (M.clipBelow a).listIntegral (l.take i) ≠ 0) :
    IntegrableOn ((M.clipAbove a).wordIntegrand (l.drop i).get) {τ | StrictAnti τ} := by
  have h1 : (M.clipBelow a).wordIntegral (wordTake l.get ⟨i, Nat.lt_succ_iff.2 hi⟩) ≠ 0 := by
    refine fun h0 => h ((Eq.symm ?_).trans h0)
    exact ((M.clipBelow a).wordIntegral_eq_listIntegral _).trans
      (congrArg (M.clipBelow a).listIntegral ((ofFn_wordTake l.get _).trans (by
        rw [List.ofFn_get]; rfl)))
  have h2 := integrableOn_drop M l.get a ⟨i, Nat.lt_succ_iff.2 hi⟩ hl h1
  refine (integrableOn_wordIntegrand_congr_cast (M.clipAbove a) (by simp) _ _ fun j => ?_).2 h2
  simp [wordDrop]
  rfl

/-- The beginning of an integrable list of letters. -/
theorem integrableOn_list_take (l : List (Fin M.c × Fin M.c)) (a : ℝ) {i : ℕ} (hi : i ≤ l.length)
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ})
    (h : (M.clipAbove a).listIntegral (l.drop i) ≠ 0) :
    IntegrableOn ((M.clipBelow a).wordIntegrand (l.take i).get) {τ | StrictAnti τ} := by
  have h1 : (M.clipAbove a).wordIntegral (wordDrop l.get ⟨i, Nat.lt_succ_iff.2 hi⟩) ≠ 0 := by
    refine fun h0 => h ((Eq.symm ?_).trans h0)
    exact ((M.clipAbove a).wordIntegral_eq_listIntegral _).trans
      (congrArg (M.clipAbove a).listIntegral ((ofFn_wordDrop l.get _).trans (by
        rw [List.ofFn_get]; rfl)))
  have h2 := integrableOn_take M l.get a ⟨i, Nat.lt_succ_iff.2 hi⟩ hl h1
  refine (integrableOn_wordIntegrand_congr_cast (M.clipBelow a) (by simp [hi]) _ _ fun j => ?_).2 h2
  simp [wordTake]
  rfl

/-- The iterated integral depends on the ends of the edges only through their values. -/
theorem listIntegral_congr_ends {lo lo' hi hi' : Fin M.c → ℝ} (hlo : lo = lo') (hhi : hi = hi')
    (l : List (Fin M.c × Fin M.c)) :
    Picture.listIntegral ⟨M.c, M.up, lo, hi, M.pos⟩ l =
      Picture.listIntegral ⟨M.c, M.up, lo', hi', M.pos⟩ l := by
  subst hlo hhi
  rfl

/-- **Cutting at four levels.**  The iterated integral of an integrable word is its coefficient in
the product of the series of the five slabs. -/
theorem listIntegral_eq_convCoeff_levels {a a' b' b : ℝ} (hb : b ≤ b') (hab : b' ≤ a')
    (ha : a' ≤ a) (l : List (Fin M.c × Fin M.c))
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ}) :
    M.listIntegral l = convCoeff (aboveCoeff M a)
      (convCoeff (convCoeff (betweenCoeff M a a')
        (convCoeff (betweenCoeff M a' b') (betweenCoeff M b' b))) (belowCoeff M b)) l := by
  have hba : b ≤ a := hb.trans (hab.trans ha)
  rw [listIntegral_eq_convCoeff M hba l hl]
  unfold convCoeff
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hT : aboveCoeff M a (l.take i) = 0
  · rw [hT, zero_mul, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hB : belowCoeff M b ((l.drop i).drop j) = 0
  · rw [hB, mul_zero, mul_zero]
  congr 1
  have hdrop := integrableOn_list_drop M l a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hl hT
  have hmid := integrableOn_list_take (M.clipAbove a) (l.drop i) b
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hdrop (fun h0 => hB
      ((Picture.listIntegral_clipAbove_clipAbove M hba _).symm.trans h0))
  show ((M.clipBelow b).clipAbove a).listIntegral _ = _
  refine (listIntegral_eq_convCoeff ((M.clipBelow b).clipAbove a) hab _ hmid).trans ?_
  have e1 : ∀ v, aboveCoeff ((M.clipBelow b).clipAbove a) a' v = betweenCoeff M a a' v :=
    fun v => listIntegral_congr_ends M (funext fun x => by
      show max (max (M.lo x) b) a' = max (M.lo x) a'
      rw [max_assoc, max_eq_right (hb.trans hab)]) rfl v
  have e2 : ∀ v, betweenCoeff ((M.clipBelow b).clipAbove a) a' b' v = betweenCoeff M a' b' v :=
    fun v => listIntegral_congr_ends M (funext fun x => by
      show max (max (M.lo x) b) b' = max (M.lo x) b'
      rw [max_assoc, max_eq_right hb]) (funext fun x => by
      show min (min (M.hi x) a) a' = min (M.hi x) a'
      rw [min_assoc, min_eq_right ha]) v
  have e3 : ∀ v, belowCoeff ((M.clipBelow b).clipAbove a) b' v = betweenCoeff M b' b v :=
    fun v => listIntegral_congr_ends M rfl (funext fun x => by
      show min (min (M.hi x) a) b' = min (M.hi x) b'
      rw [min_assoc, min_eq_right (hab.trans ha)]) v
  unfold convCoeff
  exact Finset.sum_congr rfl fun i' _ => congrArg₂ (· * ·) (e1 _)
    (Finset.sum_congr rfl fun j' _ => congrArg₂ (· * ·) (e2 _) (e3 _))

end Closing

end Kontsevich

end
