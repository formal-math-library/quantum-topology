/-
Terms which are bounded by products of covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Powers

/-!
# Products of covariant derivatives

In dimension four a term which is linear in one section and depends on another one is bounded in
`L²` by the covariant derivatives of the first section in `L²` up to the order `m`, and by the
section itself in the supremum norm, if at each point it is bounded by products of derivatives, or
of their averages, whose orders add up to `m`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_le_of_products`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {K L : Set M}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Multiplication with a function which is one near a set. -/
private theorem eqOn_orderSize_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {χ : M → ℝ} (hχ : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    (m : ℕ) (f : M → V) : EqOn (F.orderSize m f) (F.orderSize m fun x => χ x • f x) K :=
  fun _ hx => orderSize_congr_of_eventuallyEq m <| (hχ.filter_mono (nhds_le_nhdsSet hx)).mono
    fun y hy => by simp [hy]

/-- Sections which are cut off. -/
private theorem exists_eLpNorm_cutoff_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hE : finrank ℝ E = 4) (F : MetricBundle T V) (hL : IsCompact L)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχL : ∀ x ∉ L, χ x = 0) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ i, 1 ≤ i → i ≤ m → ∀ f, F.IsSmooth f →
      eLpNorm (F.orderSize i fun x => χ x • f x) (2 * ENNReal.ofReal (m / i)) T.volume ≤
        D * eLpNorm (F.orderSize m f) 2 (T.volume.restrict L) := by
  have hs (f : M → V) : tsupport (fun x => χ x • f x) ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (by simp [hχL x h])) hL.isClosed
  obtain ⟨C, hC⟩ := exists_orderSize_field_le (F := F) (F' := F)
    (Y := fun x => χ x • ContinuousLinearMap.id ℝ V) (fun u hu => hu.smul hχ) hL m
  have h (i : ℕ) : ∃ D : ℝ≥0, 1 ≤ i → i ≤ m → ∀ f, F.IsSmooth f → tsupport f ⊆ L →
      eLpNorm (F.orderSize i f) (2 * ENNReal.ofReal (m / i)) T.volume ≤
        D * eLpNorm (F.orderSize m f) 2 T.volume := by
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · obtain ⟨D, hD⟩ := F.exists_eLpNorm_orderSize_le hE hL hi.1 hi.2
      exact ⟨D, fun _ _ => hD⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose D hD using h
  refine ⟨(∑ i ∈ Finset.range (m + 1), D i) * C, fun i hi him f hf => ?_⟩
  refine (hD i hi him _ (hf.smul hχ) (hs f)).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := D) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le him)))) ?_
  rw [← eLpNorm_restrict_eq_of_support_subset (s := L) fun x hx => by_contra fun h =>
    hx (orderSize_eq_zero_of_notMem_tsupport m fun h' => h (hs f h'))]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C) ?_ 2
  exact (ae_restrict_iff' hL.measurableSet).2 (ae_of_all _ fun x hx => hC f hf x hx)

/-- **Terms which are bounded by products of covariant derivatives**, or of their averages.  They
are linear in the second section, so the bound is a multiple of that section. -/
theorem exists_eLpNorm_le_of_products {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] (hE : finrank ℝ E = 4) (F : MetricBundle T V) (F' : MetricBundle T V')
    (J : Majorant T.volume) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hJ : ∀ f h : M → ℝ≥0∞, EqOn f h K → EqOn (J.toFun f) (J.toFun h) K)
    {Γ : ℝ≥0} (hJ1 : ∀ x, J.toFun (fun _ => 1) x ≤ Γ) (m : ℕ) {α : Type*} {A : α → M → V}
    {a : α → M → V'} (hA : ∀ k, F.IsSmooth (A k)) (ha : ∀ k, F'.IsSmooth (a k)) {b : α → M → ℝ≥0∞}
    (hb : ∀ P : ℝ≥0, ∃ C : ℝ≥0, ∀ k, ∀ x ∈ K, ∀ R Q : ℝ≥0, 1 ≤ R →
      (∀ i ≤ m, J.toFun (F.orderSize i (A k)) x ≤ P * R ^ i) →
        (∀ i ≤ m, J.toFun (F'.orderSize i (a k)) x ≤ Q * R ^ i) → b k x ≤ C * Q * R ^ m)
    (Λ : ℝ≥0) : ∃ D : ℝ≥0, ∀ k (Q : ℝ≥0), Q ≠ 0 → (∀ x ∈ K, ‖A k x‖ₑ ≤ Λ ∧ ‖a k x‖ₑ ≤ Q) →
      eLpNorm (F.orderSize m (A k)) 2 (T.volume.restrict L) ≤ Λ →
        eLpNorm (F'.orderSize m (a k)) 2 (T.volume.restrict L) ≤ Q →
          eLpNorm (b k) 2 (T.volume.restrict K) ≤ D * Q := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKL
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  obtain ⟨D₁, hD₁⟩ := exists_eLpNorm_cutoff_le hE F hL hχ hχ0 m
  obtain ⟨D₂, hD₂⟩ := exists_eLpNorm_cutoff_le hE F' hL hχ hχ0 m
  obtain ⟨C, hC⟩ := hb (1 + Λ * Γ)
  -- the pairs which satisfy the conditions
  set B := {z : α × ℝ≥0 // z.2 ≠ 0 ∧ (∀ x ∈ K, ‖A z.1 x‖ₑ ≤ Λ ∧ ‖a z.1 x‖ₑ ≤ z.2) ∧
    eLpNorm (F.orderSize m (A z.1)) 2 (T.volume.restrict L) ≤ Λ ∧
      eLpNorm (F'.orderSize m (a z.1)) 2 (T.volume.restrict L) ≤ z.2}
  set g : ℕ → B → M → ℝ≥0∞ := fun i z => (F.orderSize i fun x => χ x • A z.1.1 x) +
    fun x => (z.1.2⁻¹ : ℝ≥0) * F'.orderSize i (fun x => χ x • a z.1.1 x) x
  have m1 (i : ℕ) (k : α) : Measurable (F.orderSize i fun x => χ x • A k x) :=
    measurable_orderSize i ((hA k).smul hχ)
  have m2 (i : ℕ) (k : α) : Measurable (F'.orderSize i fun x => χ x • a k x) :=
    measurable_orderSize i ((ha k).smul hχ)
  -- the middle orders
  have h1 (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : ∃ D : ℝ≥0, ∀ z : B,
      eLpNorm (g i z) (2 * ENNReal.ofReal (m / i)) T.volume ≤ D := by
    refine ⟨D₁ * Λ + D₂, fun z => ?_⟩
    have hp : 1 ≤ 2 * ENNReal.ofReal (m / i) := by
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
      exact (ENNReal.one_le_ofReal.2 ((one_le_div hi0).2 (by exact_mod_cast him))).trans
        (le_mul_of_one_le_left zero_le one_le_two)
    refine (eLpNorm_add_le (m1 i _).aestronglyMeasurable ((m2 i _).const_mul _).aestronglyMeasurable
      hp).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul]
    refine add_le_add ((hD₁ i hi him _ (hA _)).trans (mul_le_mul' le_rfl z.2.2.2.1)) ?_
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := z.1.2⁻¹)
      (g := F'.orderSize i fun x => χ x • a z.1.1 x)
      (ae_of_all _ fun x => by simp only [enorm_eq_self, le_refl]) _).trans ?_
    refine (mul_le_mul' le_rfl ((hD₂ i hi him _ (ha _)).trans
      (mul_le_mul' le_rfl z.2.2.2.2))).trans_eq ?_
    rw [mul_left_comm, ← ENNReal.coe_mul, inv_mul_cancel₀ z.2.1, ENNReal.coe_one, mul_one]
  -- the bound at a point
  have h2 (z : B) (x : M) (R : ℝ≥0) (hR : 1 ≤ R)
      (h : ∀ i, 1 ≤ i → i ≤ m → J.toFun (g i z) x ≤ R ^ i) :
      K.indicator (fun x => (z.1.2⁻¹ : ℝ≥0) * b z.1.1 x) x ≤ (C * (1 + Γ) : ℝ≥0) * R ^ m := by
    obtain ⟨⟨k, Q⟩, hQ, h1, _⟩ := z
    by_cases hx : x ∈ K
    swap
    · rw [indicator_of_notMem hx]
      exact zero_le
    have h0 {f : M → ℝ≥0∞} {c : ℝ≥0} (hf : ∀ y ∈ K, f y ≤ c) : J.toFun f x ≤ c * Γ := by
      rw [hJ f (K.indicator f) (fun y hy => (indicator_of_mem hy f).symm) hx]
      refine (J.mono (h := fun _ => c * 1) (fun y => ?_) x).trans ?_
      · rw [mul_one]
        exact indicator_apply_le' (hf y) fun _ => zero_le
      · rw [congrFun (J.smul c measurable_const) x]
        exact mul_le_mul' le_rfl (hJ1 x)
    rw [indicator_of_mem hx]
    have h2 (i : ℕ) (him : i ≤ m) :
        J.toFun (F.orderSize i (A k)) x ≤ (1 + Λ * Γ : ℝ≥0) * R ^ i := by
      obtain rfl | hi := i.eq_zero_or_pos
      · rw [pow_zero, mul_one]
        exact (h0 fun y hy => (h1 y hy).1).trans (by push_cast; exact le_add_self)
      · rw [hJ _ _ (F.eqOn_orderSize_smul hχ1 i (A k)) hx]
        refine ((J.mono (fun y => le_self_add) x).trans (h i hi him)).trans ?_
        exact le_mul_of_one_le_left zero_le (by push_cast; exact le_self_add)
    have h3 (i : ℕ) (him : i ≤ m) :
        J.toFun (F'.orderSize i (a k)) x ≤ (Q * (1 + Γ) : ℝ≥0) * R ^ i := by
      obtain rfl | hi := i.eq_zero_or_pos
      · rw [pow_zero, mul_one, ENNReal.coe_mul]
        exact (h0 fun y hy => (h1 y hy).2).trans
          (mul_le_mul' le_rfl (by push_cast; exact le_add_self))
      · rw [hJ _ _ (F'.eqOn_orderSize_smul hχ1 i (a k)) hx]
        have h4 := (J.mono (fun y => le_add_self) x).trans (h i hi him)
        rw [congrFun (J.smul Q⁻¹ (m2 i k)) x] at h4
        have h5 := mul_le_mul' (le_refl (Q : ℝ≥0∞)) h4
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hQ, ENNReal.coe_one, one_mul] at h5
        exact h5.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_mul_of_one_le_right' le_self_add))
          le_rfl)
    have h4 := mul_le_mul' (le_refl ((Q⁻¹ : ℝ≥0) : ℝ≥0∞)) (hC k x hx R _ hR h2 h3)
    refine h4.trans_eq ?_
    rw [← ENNReal.coe_pow]
    norm_cast
    field_simp
  obtain ⟨D, hD⟩ := J.exists_eLpNorm_le hK.measure_ne_top
    (fun i z => (m1 i _).add ((m2 i _).const_mul _)) h1 h2
  refine ⟨D, fun k Q hQ h1 h2 h3 => ?_⟩
  have h4 := hD ⟨(k, Q), hQ, h1, h2, h3⟩
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := Q) ((ae_restrict_iff'
    hK.measurableSet).2 (ae_of_all _ fun x hx => ?_)) 2).trans
      ((mul_le_mul' le_rfl h4).trans_eq (mul_comm _ _))
  rw [indicator_of_mem hx, enorm_eq_self, enorm_eq_self, ← mul_assoc, ← ENNReal.coe_mul,
    mul_inv_cancel₀ hQ, ENNReal.coe_one, one_mul]

end FurtherProofs.InstantonKnot.MetricBundle
