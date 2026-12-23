/-
Sections of class `L²_2` for two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.FieldMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Smooth

/-!
# Sections of class `L²_2` for two metrics

Let two Riemannian metrics on one manifold and sections of two bundles be given.  If one volume and
the derivatives of one section up to the order two are bounded by the others, then this section is
of class `L²_2` if the other one is.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJetField.orderSize_le`: the derivatives of
  images under a field of linear maps.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJet.exists_isSecondJet`: class `L²_2`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

universe u

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T T' : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type u} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T' W}
  {v : M → V} {w : M → W} {B C : ℝ≥0}

/-- **Derivatives of images** under a field of linear maps. -/
theorem IsSecondJetField.orderSize_le {Y : M → V →L[ℝ] W} (hY : IsSecondJetField F F' Y C)
    (hv : F.IsSmooth v) (x : M) :
    F'.orderSize 2 (fun y => Y y (v y)) x ≤ (4 * C : ℝ≥0) * F.orderSize 2 v x := by
  have h1 := (Y x).le_of_opNorm_le (hY.norm_le x) (v x)
  have h2 := hY.norm_gradient_le x hv
  have h3 := hY.norm_gradient_gradient_le hv x
  have h4 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ENNReal.ofReal a + (ENNReal.ofReal b + ENNReal.ofReal c) = ENNReal.ofReal (a + (b + c)) := by
    rw [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_add ha (by positivity)]
  simp only [orderSize_succ, orderSize_zero, ← ofReal_norm]
  rw [h4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _),
    h4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith [mul_nonneg C.coe_nonneg (norm_nonneg (F.gradient v x)),
    mul_nonneg C.coe_nonneg (norm_nonneg (F.forms.gradient (F.gradient v) x))]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Sections of class `L²_2`** for two metrics. -/
theorem IsSecondJet.exists_isSecondJet {J : F.secondJets} (hJ : F.IsSecondJet J.1 v) {τ : M → ℝ}
    (hτ : IsSecondExhaustion T' τ) (hw : F'.IsSmooth w) (hT : T'.volume ≤ (B : ℝ≥0∞) • T.volume)
    (hB : 1 ≤ B) (h : ∀ x, F'.orderSize 2 w x ≤ C * F.orderSize 2 v x) :
    ∃ K : F'.secondJets, F'.IsSecondJet K.1 w ∧ ‖K‖ ≤ 12 * (C * B) * ‖J‖ := by
  have h0 : eLpNorm (F'.orderSize 2 w) 2 T'.volume ≤ C * eLpNorm (F.orderSize 2 v) 2 T'.volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => by
      simpa only [enorm_eq_self] using h x) 2
  have h1 : eLpNorm (F'.orderSize 2 w) 2 T'.volume ≤
      (3 * (C * B) : ℝ≥0) * ENNReal.ofReal ‖J‖ := by
    calc _ ≤ (C : ℝ≥0∞) * (B * (3 * ‖J.1‖ₑ)) := h0.trans (mul_le_mul_right
          ((PropertyP.eLpNorm_le_mul_of_le_smul hT hB one_le_two (F.orderSize 2 v)).trans
            (mul_le_mul_right hJ.eLpNorm_orderSize_le _)) _)
      _ = _ := by
        rw [show ‖J.1‖ₑ = ENNReal.ofReal ‖J‖ from (ofReal_norm _).symm]
        push_cast
        ring
  have h2 {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
      {G : MetricBundle T' X} {u : M → X} (hu : G.IsSmooth u)
      (h3 : ∀ x, ‖u x‖ₑ ≤ F'.orderSize 2 w x) : MemLp u 2 T'.volume :=
    ⟨hu.stronglyMeasurable.aestronglyMeasurable,
      (eLpNorm_mono_enorm h3).trans_lt (h1.trans_lt (by finiteness))⟩
  have hg := isSmooth_gradient hw
  obtain ⟨K, hK⟩ := exists_isSecondJet_of_memLp hτ hw (h2 hw fun x => le_self_add)
    (h2 hg fun x => le_self_add.trans le_add_self)
    (h2 (isSmooth_gradient hg) fun x => le_add_self.trans le_add_self)
  refine ⟨K, hK, ?_⟩
  have h3 := norm_le_of_eLpNorm_orderSize_le (J := F'.toJet K) hK.fst (norm_nonneg J)
    ((eLpNorm_mono_enorm fun x => orderSize_le_orderSize one_le_two).trans h1)
  have h4 := norm_le_of_eLpNorm_orderSize_le (J := F'.gradientJet K) hK.snd (norm_nonneg J)
    ((eLpNorm_mono_enorm fun x => le_add_self).trans h1)
  refine (norm_le_norm_fst_add_norm_snd K.1).trans ((add_le_add h3 h4).trans_eq ?_)
  push_cast
  ring

end FurtherProofs.InstantonKnot.MetricBundle
