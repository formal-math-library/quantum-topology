/-
Series of perturbations with coefficients of one sign and regular instantons over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceCoefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CombinationBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericSeries

/-!
# Generic series with coefficients of one sign

The critical connections of a perturbation of the Chern-Simons function may be non-degenerate, and
countably many terms may vanish near them.  Then there is a series of these terms which makes all
instantons regular at which the linearised equation is onto together with the terms, and whose
coefficients have the same sign: a small generic series is added to one with such coefficients.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isSeries_mul_nonpos`
-/

open scoped Quaternion NNReal ENNReal
open Set

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
  [IsNearlyDouble I N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {R : ℕ → SliceTerm F}

/-- **A generic series with coefficients of one sign.** -/
theorem IsRegular.exists_isSeries_mul_nonpos (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ i, S.IsDirection (R i)) {ε : ℝ} (hε : |ε| = 1) :
    ∃ (c : ℕ → ℝ) (W : SliceTerm F), (∀ i, ε * c i ≤ 0) ∧ W.IsSmoothTerm ∧ IsSeries R c W ∧
      (S + W).IsRegular ∧ (∀ X, (S + W).IsCritical X ↔ S.IsCritical X) ∧
        ∀ A, (S + W).IsInstanton A → (S + W).IsRegularWith (range R) A →
          (S + W).IsRegularWith ∅ A := by
  obtain ⟨B, hB⟩ := hS.exists_forall_isSeries hR
  obtain ⟨v, M, hv, hvB, hM⟩ := exists_forall_tsum (fun i => (hR i).isSmoothTerm) B
  -- the size of the coefficients
  set m : ℝ≥0 := 1 + ∑' i, v i * B i
  let a (i : ℕ) : ℝ≥0 := v i / (2 * m)
  have ha (i : ℕ) : 0 < a i := div_pos (hv i) (by positivity)
  have hav (i : ℕ) : 2 * a i = v i / m := by
    simp only [a]
    field_simp
  have key (c : ℕ → ℝ) (hc : ∀ i, |c i| ≤ 2 * a i) : ∃ W : SliceTerm F, W.IsSmoothTerm ∧
      IsSeries R c W ∧ (S + W).IsRegular ∧ ∀ X, (S + W).IsCritical X ↔ S.IsCritical X := by
    have hc' (i : ℕ) : ‖c i‖₊ ≤ v i / m := (hav i) ▸ hc i
    obtain ⟨W, hW, -, -, h⟩ := hM c fun i => (hc' i).trans (div_le_self zero_le le_self_add)
    have hWc : IsSeries R c W :=
      ⟨fun hA => (h _ hA).1, fun x hA => (h _ hA).2.1 x, fun x hA ha => (h _ hA).2.2 _ ha x⟩
    refine ⟨W, hW, hWc, hB c W hWc ((ENNReal.tsum_le_tsum fun i => ?_).trans
      ((ENNReal.hasSum_coe.2 (hvB.hasSum.div_const m)).tsum_eq.trans_le
        (ENNReal.coe_le_coe.2 ((div_le_one (by positivity)).2 le_add_self))))⟩
    rw [mul_div_right_comm, ENNReal.coe_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (hc' i)) le_rfl
  obtain ⟨V, hV, hVa, h1, h2⟩ := key (fun i => -ε * a i) fun i => by
    rw [abs_mul, abs_neg, hε, one_mul, NNReal.abs_eq]
    exact le_mul_of_one_le_left (a i).2 one_le_two
  obtain ⟨B', hB'⟩ := h1.exists_isSeries_isRegularWith_empty (isSmoothTerm_ofField (hS'.add hV))
    fun i => (hR i).congr h2
  obtain ⟨δ, hδ, s, hs, -⟩ := NNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  obtain ⟨c, V', hc, hV', hVc, h3, h4, h5⟩ := hB' (fun i => min (a i) (δ i / (1 + B' i)))
    (fun i => lt_min (ha i) (div_pos (hδ i) (by positivity)))
    (NNReal.summable_of_le (fun i => (mul_le_mul' (min_le_right _ _) le_rfl).trans (by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).2 (mul_le_mul' le_rfl le_add_self))) hs.summable)
    fun c hc => (key c fun i => (hc i).trans (NNReal.coe_le_coe.2 ((min_le_left _ _).trans
      (le_mul_of_one_le_left zero_le one_le_two)))).imp fun W hW => ⟨hW.1, hW.2.1⟩
  have hca (i : ℕ) : |c i| ≤ a i := (hc i).trans (NNReal.coe_le_coe.2 (min_le_left _ _))
  obtain ⟨W, hW, hWc, h6, h7⟩ := key (fun i => -ε * a i + c i) fun i => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, hε, one_mul, NNReal.abs_eq, two_mul]
    exact add_le_add_right (hca i) _
  have hf (A) (hA : F.IsConnection A) : (S + W).toFun A = (S + V + V').toFun A := by
    refine (congrArg (S.toFun A + ·) (funext fun x => (hWc.hasSum_toFun x hA).unique ?_)).trans
      (add_assoc _ _ _).symm
    exact ((hVa.hasSum_toFun x hA).add (hVc.hasSum_toFun x hA)).congr_fun fun i => add_smul _ _ _
  refine ⟨_, W, fun i => ?_, hW, hWc, h6, h7, fun A hA hr => ?_⟩
  · have h8 : ε * c i ≤ a i := (le_abs_self _).trans ((abs_mul _ _).trans_le (by
      rw [hε, one_mul]
      exact hca i))
    have h9 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    calc ε * (-ε * a i + c i) = ε * c i - ε * ε * a i := by ring
      _ ≤ 0 := by rw [h9, one_mul, sub_nonpos]; exact h8
  · rw [isRegularWith_congr hf hA.isConnection] at hr ⊢
    exact h5 A (hA.congr_term fun A hA => (hf A hA).symm) hr

end FurtherProofs.Orbifold.SliceTerm
