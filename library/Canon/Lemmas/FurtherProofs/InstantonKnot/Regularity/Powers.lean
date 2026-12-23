/-
The inequality of Sobolev for sections of metric bundles in dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.MiddleOrder
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Powers

/-!
# Covariant derivatives in Lebesgue spaces

On sections with support in a compact set of a Riemannian manifold of dimension four the covariant
derivatives of order `i` are bounded in `L^{2m/i}` by those up to the order `m` in `L²`: read the
section in the gauges, where this is the inequality of Sobolev for functions.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_orderSize_le_four`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_orderSize_le_of_four`: the inequality
  of Sobolev.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_orderSize_le`: derivatives of middle
  order.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (exists_eLpNorm_le_of_gain exists_isSobolevPiece_of_isCompact
  jetNorm)

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {k : T.Index} {p q : ℝ≥0∞} {K : Set M}

namespace MetricBundle

/-- A gain of integrability for functions in a gauge is one for sections which are cut off there. -/
private theorem exists_eLpNorm_smul_le (F : MetricBundle T V) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) (hk : tsupport χ ⊆ T.source k)
    (h : ∀ L : Set (T.piece k), IsCompact L → ∃ D : ℝ≥0, ∀ w : T.piece k → V,
      ContMDiff I 𝓘(ℝ, V) ∞ w → HasCompactSupport w → tsupport w ⊆ L →
        eLpNorm w q (frameVolume (T.gaugeFrame k)) ≤ D * jetNorm (T.gaugeFrame k) p w) :
    ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → eLpNorm (fun x => χ x • f x) q T.volume ≤
      D * eLpNorm (F.orderSize 1 f) p T.volume := by
  have he := T.isLocalFrameOn_gaugeFrame k
  have hL : IsCompact (Subtype.val ⁻¹' tsupport χ : Set (T.piece k)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by rwa [Subtype.range_coe])
  have hχ' : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ fun x : T.piece k => χ x • ContinuousLinearMap.id ℝ V :=
    (hχ.comp contMDiff_subtype_val).smul contMDiff_const
  obtain ⟨D, hD⟩ := h _ hL
  obtain ⟨C, hC⟩ := exists_enorm_foldr_read_le F hL 1
  obtain ⟨P, hP⟩ := exists_enorm_foldr_field_le he hL 1 hχ'
  refine ⟨D * ((1 + n) * (P * C)), fun f hf => ?_⟩
  have hr : ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k f x := fun x =>
    contMDiffAt_subtype_iff.2 (hf.contMDiffAt x.2)
  set w : T.piece k → V := fun x => χ x • F.read k f x
  have hws : tsupport w ⊆ Subtype.val ⁻¹' tsupport χ := closure_minimal (fun x hx =>
    subset_tsupport χ (left_ne_zero_of_smul hx))
      ((isClosed_tsupport χ).preimage continuous_subtype_val)
  have hwf : F.ofPiece k w = fun x => χ x • f x := by
    have h1 : w = fun x : T.piece k => F.read k (fun x => χ x • f x) x :=
      funext fun x => (map_smul (F.turn k x) _ _).symm
    rw [h1]
    exact F.ofPiece_read (f := fun x => χ x • f x) ((Function.support_smul_subset_left χ f).trans
      ((subset_tsupport χ).trans hk))
  have h1 (l : List (Fin n)) (hl : l.length ≤ 1) :
      eLpNorm (l.foldr (frameDeriv (T.gaugeFrame k)) w) p (frameVolume (T.gaugeFrame k)) ≤
        (P * C : ℝ≥0) * eLpNorm (F.orderSize 1 f) p T.volume := by
    refine le_trans (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := P * C)
      (g := fun x : T.piece k => F.orderSize 1 f x) (ae_of_all _ fun x => ?_) p)
      (mul_le_mul' le_rfl ((T.eLpNorm_restrict_source k _ p).symm.trans_le
        (eLpNorm_mono_measure _ Measure.restrict_le_self)))
    by_cases hx : x ∈ (Subtype.val ⁻¹' tsupport χ : Set (T.piece k))
    · rw [ENNReal.coe_mul, mul_assoc]
      exact hP _ hr x hx _ (hC f hf x hx) l hl
    · rw [foldr_frameDeriv_eq_zero_of_notMem_tsupport fun h => hx (hws h), enorm_zero]
      exact zero_le
  rw [← hwf, F.eLpNorm_ofPiece]
  refine (hD w ((hχ.comp contMDiff_subtype_val).smul hr) (hL.of_isClosed_subset
    (isClosed_tsupport w) hws) hws).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add (h1 [] zero_le_one) (Finset.sum_le_sum fun i _ =>
    h1 [i] le_rfl)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- A gain of integrability by one derivative holds for all orders. -/
private theorem exists_eLpNorm_orderSize_le_succ (hq : 1 ≤ q) (h : ∀ (V : Type u)
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (F : MetricBundle T V), ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → tsupport f ⊆ K →
        eLpNorm f q T.volume ≤ D * eLpNorm (F.orderSize 1 f) p T.volume) (i : ℕ)
    (F : MetricBundle T V) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → tsupport f ⊆ K →
      eLpNorm (F.orderSize i f) q T.volume ≤ D * eLpNorm (F.orderSize (i + 1) f) p T.volume := by
  induction i generalizing V with
  | zero =>
    obtain ⟨D, hD⟩ := h V F
    exact ⟨D, fun f hf hfK => (eLpNorm_enorm f).trans_le (hD f hf hfK)⟩
  | succ i ih =>
    obtain ⟨D, hD⟩ := h V F
    obtain ⟨D', hD'⟩ := ih F.forms
    refine ⟨D + D', fun f hf hfK => ?_⟩
    have hg := isSmooth_gradient hf
    have h1 : F.orderSize (i + 1) f = (fun x => ‖f x‖ₑ) + F.forms.orderSize i (F.gradient f) := rfl
    have h2 : tsupport (F.gradient f) ⊆ K := (closure_minimal (fun x hx =>
      not_imp_comm.1 gradient_eq_zero_of_notMem_tsupport hx) (isClosed_tsupport f)).trans hfK
    rw [h1, ENNReal.coe_add, add_mul]
    refine (eLpNorm_add_le hf.stronglyMeasurable.enorm.aestronglyMeasurable
      (measurable_orderSize i hg).aestronglyMeasurable hq).trans (add_le_add ?_ ?_)
    · refine ((eLpNorm_enorm f).trans_le (hD f hf hfK)).trans (mul_le_mul' le_rfl
        (eLpNorm_mono_enorm fun x => orderSize_le_orderSize (by omega)))
    · exact (hD' _ hg h2).trans (mul_le_mul' le_rfl (eLpNorm_mono_enorm fun x => le_add_self))

variable [T2Space M]

/-- A gain of integrability for functions in the gauges is one for sections with support in a
compact set. -/
private theorem exists_eLpNorm_le_orderSize_one (F : MetricBundle T V) (hK : IsCompact K)
    (hq : 1 ≤ q) (h : ∀ k, ∀ L : Set (T.piece k), IsCompact L → ∃ D : ℝ≥0, ∀ w : T.piece k → V,
      ContMDiff I 𝓘(ℝ, V) ∞ w → HasCompactSupport w → tsupport w ⊆ L →
        eLpNorm w q (frameVolume (T.gaugeFrame k)) ≤ D * jetNorm (T.gaugeFrame k) p w) :
    ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → tsupport f ⊆ K →
      eLpNorm f q T.volume ≤ D * eLpNorm (F.orderSize 1 f) p T.volume := by
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff T.frame hK
  obtain ⟨s, χ, hχ, hc, hk, hsum⟩ := T.exists_sum_eq hθ hθc
  choose D hD using fun k => F.exists_eLpNorm_smul_le (hχ k) (hc k) (hk k) (h k)
  refine ⟨∑ k ∈ s, D k, fun f hf hfK => ?_⟩
  have h1 : f = ∑ k ∈ s, fun x => χ k x • f x := funext fun x => by
    rw [Finset.sum_apply, ← Finset.sum_smul, hsum]
    by_cases hx : x ∈ tsupport f
    · rw [(hθ1 x (hfK hx)).1, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have h2 (k : T.Index) : F.IsSmooth fun x => χ k x • f x :=
    F.isParallelPairing_smul.isSmooth (isSmooth_trivial.2 (hχ k)) hf
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  calc eLpNorm f q T.volume = eLpNorm (∑ k ∈ s, fun x => χ k x • f x) q T.volume := by rw [← h1]
    _ ≤ _ := (eLpNorm_sum_le (fun k _ => (h2 k).stronglyMeasurable.aestronglyMeasurable) hq).trans
      (Finset.sum_le_sum fun k _ => hD k f hf)

/-- **The inequality of Sobolev** from `L²` to `L⁴`. -/
theorem exists_eLpNorm_orderSize_le_four (hE : finrank ℝ E = 4) (F : MetricBundle T V)
    (hK : IsCompact K) (i : ℕ) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → tsupport f ⊆ K →
      eLpNorm (F.orderSize i f) 4 T.volume ≤ D * eLpNorm (F.orderSize (i + 1) f) 2 T.volume := by
  refine exists_eLpNorm_orderSize_le_succ (by norm_num) (fun V _ _ _ F =>
    F.exists_eLpNorm_le_orderSize_one hK (by norm_num) fun k L hL => ?_) i F
  have he := T.isLocalFrameOn_gaugeFrame k
  obtain ⟨C, hC⟩ := exists_isSobolevPiece_of_isCompact hE he hL
  exact ⟨C + 1, fun w hw hc hs => by simpa using hC.eLpNorm_four_le_jetNorm he hw hc hs⟩

/-- **The inequality of Sobolev** from `L⁴` to higher exponents. -/
theorem exists_eLpNorm_orderSize_le_of_four (hE : finrank ℝ E = 4) (F : MetricBundle T V)
    (hK : IsCompact K) (m i : ℕ) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f → tsupport f ⊆ K →
      eLpNorm (F.orderSize i f) (4 * (m + 1) : ℕ) T.volume ≤
        D * eLpNorm (F.orderSize (i + 1) f) 4 T.volume := by
  have hq : (1 : ℝ≥0∞) ≤ (4 * (m + 1) : ℕ) := by norm_cast; omega
  refine exists_eLpNorm_orderSize_le_succ hq (fun V _ _ _ F =>
    F.exists_eLpNorm_le_orderSize_one hK hq fun k L hL => ?_) i F
  have he := T.isLocalFrameOn_gaugeFrame k
  obtain ⟨C, hC⟩ := exists_isSobolevPiece_of_isCompact hE he hL
  exact hC.exists_eLpNorm_le_jetNorm he m

/-- **Derivatives of middle order** on sections with support in a compact set. -/
theorem exists_eLpNorm_orderSize_le (hE : finrank ℝ E = 4) (F : MetricBundle T V)
    (hK : IsCompact K) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) : ∃ D : ℝ≥0, ∀ f, F.IsSmooth f →
      tsupport f ⊆ K → eLpNorm (F.orderSize i f) (2 * ENNReal.ofReal (m / i)) T.volume ≤
        D * eLpNorm (F.orderSize m f) 2 T.volume := by
  set A := {f : M → V // F.IsSmooth f ∧ tsupport f ⊆ K}
  have h2 (i : ℕ) : ∃ D : ℝ≥0, ∀ f : A, eLpNorm (F.orderSize i f.1) 4 T.volume ≤
      D * eLpNorm (F.orderSize (i + 1) f.1) 2 T.volume := by
    obtain ⟨D, hD⟩ := F.exists_eLpNorm_orderSize_le_four hE hK i
    exact ⟨D, fun f => hD f.1 f.2.1 f.2.2⟩
  have h4 (m i : ℕ) : ∃ D : ℝ≥0, ∀ f : A, eLpNorm (F.orderSize i f.1) (4 * (m + 1) : ℕ) T.volume ≤
      D * eLpNorm (F.orderSize (i + 1) f.1) 4 T.volume := by
    obtain ⟨D, hD⟩ := F.exists_eLpNorm_orderSize_le_of_four hE hK m i
    exact ⟨D, fun f => hD f.1 f.2.1 f.2.2⟩
  obtain ⟨D, hD⟩ := exists_eLpNorm_le_of_gain (g := fun i (f : A) => F.orderSize i f.1)
    hK.measure_ne_top (fun i f => measurable_orderSize i f.2.1)
    (fun i f x hx => by_contra fun h => hx (orderSize_eq_zero_of_notMem_tsupport i
      fun h' => h (f.2.2 h')))
    (fun _ _ h f x => orderSize_le_orderSize h) h2 h4 hi him
  exact ⟨D, fun f hf hfK => hD ⟨f, hf, hfK⟩⟩

end MetricBundle

end FurtherProofs.InstantonKnot
