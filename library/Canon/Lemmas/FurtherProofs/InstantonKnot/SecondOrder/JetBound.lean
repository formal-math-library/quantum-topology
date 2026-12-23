/-
Norms of the images of sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product

/-!
# Norms of the images of sections of class `L²_1`

Parallel maps and products with bounded sections are bounded on sections of class `L²_1`, with
constants which only depend on those of the linear maps and sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.norm_mapJets_le`: parallel maps.
* `FurtherProofs.InstantonKnot.MetricBundle.norm_pairJets_le`: products with bounded sections.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {b c : ℝ≥0}

/-- **The norm of the image under a parallel map.** -/
theorem norm_mapJets_le {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h : ∀ p, ‖L p‖ ≤ c * ‖p‖)
    (J : F.jets) : ‖mapJets hL J‖ ≤ c * ‖J‖ := by
  have h1 : ‖F'.jetValue (mapJets hL J)‖ ≤ c * ‖F.jetValue J‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_jetValue_mapJets hL J] with x hx
    exact (congrArg norm hx).trans_le (h _)
  have h2 : ‖F'.jetGradient (mapJets hL J)‖ ≤ c * ‖F.jetGradient J‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_jetGradient_mapJets hL J] with x hx
    exact (congrArg norm hx).trans_le (norm_mapForm_le_mul c.2 h _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  refine (WithLp.prod_norm_sq_eq_of_L2 (mapJets hL J).1).trans_le ((add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, ← mul_add]
  exact congrArg _ (WithLp.prod_norm_sq_eq_of_L2 J.1).symm

/-- **The norm of the product with a bounded section.** -/
theorem norm_pairJets_le {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (h : ∀ p q, ‖B p q‖ ≤ b * ‖p‖ * ‖q‖) {a : M → V} (ha : F.IsBounded a)
    (hc : ∀ x, ‖a x‖ ≤ c ∧ ‖F.gradient a x‖ ≤ c) (J : F'.jets) :
    ‖pairJets hB ha J‖ ≤ 3 * (b * c) * ‖J‖ := by
  have h0 (x : M) (p : V') : ‖B (a x) p‖ ≤ (b * c : ℝ≥0) * ‖p‖ :=
    (h _ p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc x).1 b.2)
      (norm_nonneg p))
  have h1 : ‖(pairJet B ha J.1).fst‖ ≤ (b * c : ℝ≥0) * ‖J.1.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_pairJet_fst B ha J.1] with x hx
    exact (congrArg norm hx).trans_le (h0 x _)
  have h2 : ‖fieldMulL T.volume _ (ha.memLp (mapForm n ∘ₗ B)) J.1.snd‖ ≤
      (b * c : ℝ≥0) * ‖J.1.snd‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_fieldMulL (ha.memLp (mapForm n ∘ₗ B)) J.1.snd] with x hx
    exact (congrArg norm hx).trans_le (norm_mapForm_le_mul (b * c).2 (h0 x) _)
  have h3 : ‖fieldMulL T.volume _ (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.1.fst‖ ≤
      (b * c : ℝ≥0) * ‖J.1.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_fieldMulL (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.1.fst]
      with x hx
    refine (congrArg norm hx).trans_le ((norm_mapForm_le_mul (L := B.flip (J.1.fst x))
      (c := b * ‖J.1.fst x‖) (by positivity) (fun p => (h p _).trans_eq
        (mul_right_comm _ _ _)) _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (hc x).2 (by positivity)).trans_eq ?_
    push_cast
    exact mul_right_comm _ _ _
  have h4 : ‖J.1.fst‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h5 : ‖J.1.snd‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  calc ‖pairJets hB ha J‖ ≤ (b * c : ℝ≥0) * ‖J.1.fst‖ +
        ((b * c : ℝ≥0) * ‖J.1.snd‖ + (b * c : ℝ≥0) * ‖J.1.fst‖) :=
        (norm_le_norm_fst_add_norm_snd (pairJet B ha J.1)).trans
          (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
    _ ≤ (b * c : ℝ≥0) * ‖J‖ + ((b * c : ℝ≥0) * ‖J‖ + (b * c : ℝ≥0) * ‖J‖) := by gcongr
    _ = _ := by
        push_cast
        ring

end FurtherProofs.InstantonKnot.MetricBundle
