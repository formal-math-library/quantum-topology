/-
Series of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series

/-!
# Series of perturbations

Perturbations of the equation of anti-self-duality which depend on the connection on one compact set
can be summed if their bounds are summable, and the sum is a perturbation.  With small enough
factors this holds for any sequence of them.  In this way countably many perturbations are
directions in a Banach space of perturbations.

## Main definitions

* `FurtherProofs.PropertyP.Majorant.series`: series of averages.
* `FurtherProofs.InstantonKnot.Perturbation.IsSummable Q L`: summable bounds.
* `FurtherProofs.InstantonKnot.Perturbation.series`: the sum.

## Main results

* `FurtherProofs.PropertyP.eLpNorm_tsum_le`: Minkowski's inequality for series.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isSummable`: small factors.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs

namespace PropertyP

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- **Minkowski's inequality** for series. -/
theorem eLpNorm_tsum_le {ι : Type*} [Countable ι] {f : ι → M → ℝ≥0∞} {p : ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.2 fun i => ae_le_eLpNormEssSup (f := f i) (μ := μ)] with x hx
    exact ENNReal.tsum_le_tsum hx
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have h1 (g : M → ℝ≥0∞) : eLpNorm g p μ ^ p.toReal = ∫⁻ x, g x ^ p.toReal ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp', ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
    simp only [enorm_eq_self]
  have hs (s : Finset ι) : Measurable fun x => ∑ i ∈ s, f i x := by fun_prop
  have h2 (x : M) : (∑' i, f i x) ^ p.toReal = ⨆ s : Finset ι, (∑ i ∈ s, f i x) ^ p.toReal := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow p.toReal hr).map_iSup _
  rw [← ENNReal.rpow_le_rpow_iff hr, h1]
  simp only [h2]
  rw [lintegral_iSup_directed (fun s => ((hs s).pow_const _).aemeasurable)
    (Monotone.directed_le fun s t hst x => ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset hst) hr.le)]
  refine iSup_le fun s => ?_
  have h3 := eLpNorm_sum_le (μ := μ) (s := s) (fun i _ => (hf i).aestronglyMeasurable) hp
  rw [Finset.sum_fn] at h3
  exact (h1 _).symm.trans_le (ENNReal.rpow_le_rpow (h3.trans (ENNReal.sum_le_tsum s)) hr.le)

/-- **Series of majorants.** -/
def Majorant.series (J : ℕ → Majorant μ) (h : Summable fun i => (J i).bound) : Majorant μ where
  toFun f x := ∑' i, (J i).toFun f x
  bound := ∑' i, (J i).bound
  mono h x := ENNReal.tsum_le_tsum fun i => (J i).mono h x
  add_le hf hh x := (ENNReal.tsum_le_tsum fun i => (J i).add_le hf hh x).trans_eq ENNReal.tsum_add
  smul c {f} hf := funext fun x => by
    simp only [(J _).smul c hf, ENNReal.tsum_mul_left]
  measurable hf := Measurable.tsum fun i => (J i).measurable hf
  eLpNorm_le hf hp := by
    refine (eLpNorm_tsum_le (fun i => (J i).measurable hf) hp).trans ?_
    rw [ENNReal.coe_tsum h, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (J i).eLpNorm_le hf hp

/-- Averages of bounded functions are bounded. -/
theorem Majorant.ae_le (J : Majorant μ) {C : ℝ≥0} :
    ∀ᵐ x ∂μ, J.toFun (fun _ => C) x ≤ J.bound * C := by
  filter_upwards [ae_le_eLpNormEssSup (f := J.toFun fun _ => C) (μ := μ)] with x hx
  refine hx.trans ((J.eLpNorm_le measurable_const le_top).trans (mul_le_mul' le_rfl ?_))
  exact essSup_le_of_ae_le _ (ae_of_all _ fun _ => le_rfl)

end PropertyP

namespace InstantonKnot

/-- Countably many series converge with the same factors. -/
theorem exists_forall_summable_mul (D : ℕ → ℕ → ℝ≥0) : ∃ s : ℕ → ℝ≥0, (∀ i, 0 < s i) ∧
    (∀ i, s i ≤ 1) ∧ ∀ m, Summable fun i => s i * D i m := by
  have h0 (i : ℕ) : 1 ≤ 1 + ∑ m ∈ Finset.range (i + 1), D i m := le_self_add
  refine ⟨fun i => (1 / 2) ^ i / (1 + ∑ m ∈ Finset.range (i + 1), D i m), fun i => by positivity,
    fun i => ?_, fun m => (NNReal.summable_nat_add_iff m).1 ?_⟩
  · exact (div_le_one (by positivity)).2 ((pow_le_one₀ zero_le (by norm_num)).trans (h0 i))
  · refine NNReal.summable_of_le (fun i => ?_)
      (NNReal.summable_geometric (r := 1 / 2) (by norm_num))
    have h1 : D (i + m) m ≤ 1 + ∑ l ∈ Finset.range (i + m + 1), D (i + m) l :=
      (Finset.single_le_sum (f := D (i + m)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (show m < i + m + 1 by omega))).trans le_add_self
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul' (pow_le_pow_of_le_one zero_le (by norm_num) (by omega)) h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {L : Set M}

namespace Perturbation

/-- The perturbations `Q i` depend on the connection on the compact set `L` only, and their bounds
are summable. -/
structure IsSummable (Q : ℕ → Perturbation F) (L : Set M) : Prop where
  isCompact : IsCompact L
  support_subset (i : ℕ) : (Q i).support ⊆ L
  majorant_congr (i : ℕ) {f h : M → ℝ≥0∞} :
    EqOn f h L → (Q i).majorant.toFun f = (Q i).majorant.toFun h
  summable_majorant : Summable fun i => (Q i).majorant.bound
  summable_bound : Summable fun i => (Q i).bound
  exists_isOrderBound (m : ℕ) : ∃ C : ℕ → ℝ≥0, Summable C ∧
    ∀ i, IsOrderBound F (Q i).majorant (Q i).toFun (Q i).deriv m (C i)

variable {Q : ℕ → Perturbation F} (hQ : IsSummable Q L) {A a : M → FormSpace}

include hQ

/-- Multiples with bounded factors. -/
theorem IsSummable.rescale {w : ℕ → ℝ} {t : ℝ≥0} (ht : 0 < t) (h1 : ∀ i, ‖w i‖₊ ≤ t)
    (h3 : ∀ i, ‖w i‖₊ ≤ t ^ 3) :
    IsSummable (fun i => (Q i).rescale (w i) ht (h1 i) (h3 i)) L where
  isCompact := hQ.isCompact
  support_subset := hQ.support_subset
  majorant_congr i _ _ h := funext fun x => congrArg (_ * ·) (congrFun (hQ.majorant_congr i h) x)
  summable_majorant := hQ.summable_majorant.mul_left t
  summable_bound := hQ.summable_bound.mul_left t
  exists_isOrderBound m := by
    obtain ⟨C, hC, hle⟩ := hQ.exists_isOrderBound m
    exact ⟨_, NNReal.summable_of_le (fun i => mul_le_mul' (mul_le_mul' (h1 i) le_rfl) le_rfl)
      ((hC.mul_left t).mul_right _), fun i => (hle i).smul (w i) ht⟩

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem exists_ae_le (hA : F.IsConnection A) (m : ℕ) : ∃ R : ℝ≥0, ∀ i, ∀ᵐ x ∂T.volume,
    ∀ j ≤ m, (Q i).majorant.toFun (F.forms.orderSize j A) x ≤ R := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, ∀ y ∈ L, F.forms.orderSize m A y ≤ S := by
    rcases L.eq_empty_or_nonempty with rfl | hL
    · exact ⟨0, by simp⟩
    obtain ⟨y, -, hy⟩ := hQ.isCompact.exists_isMaxOn hL (hA.1.continuous_orderSize m).continuousOn
    obtain ⟨S, hS⟩ := ENNReal.canLift.prf _ (F.forms.orderSize_ne_top A m y)
    exact ⟨S, fun z hz => (hy hz).trans_eq hS.symm⟩
  refine ⟨(∑' i, (Q i).majorant.bound) * S, fun i => ?_⟩
  filter_upwards [(Q i).majorant.ae_le (C := S)] with x hx j hj
  rw [hQ.majorant_congr i (f := F.forms.orderSize j A) (h := L.indicator (F.forms.orderSize j A))
    fun y hy => (indicator_of_mem hy _).symm]
  refine ((Q i).majorant.mono (h := fun _ => S) (fun y => ?_) x).trans (hx.trans ?_)
  · exact indicator_apply_le' (a := y) (s := L) (f := F.forms.orderSize j A) (y := (S : ℝ≥0∞))
      (fun hy => (MetricBundle.orderSize_le_orderSize hj).trans (hS y hy)) fun _ => zero_le
  · rw [ENNReal.coe_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (hQ.summable_majorant.le_tsum i fun _ _ => zero_le))
      le_rfl

omit hQ in
private theorem forall_le_of_ae {f : M → FormSpace} (hf : F.values.IsSmooth f) {m : ℕ} {c : ℝ≥0∞}
    (h : ∀ᵐ x ∂T.volume, F.values.orderSize m f x ≤ c) (x : M) : F.values.orderSize m f x ≤ c := by
  have h1 := T.volume.dense_of_ae h
  have h2 : IsClosed {x | F.values.orderSize m f x ≤ c} :=
    isClosed_le (hf.continuous_orderSize m) continuous_const
  exact (h2.closure_eq ▸ h1.closure_eq ▸ mem_univ x :)

private theorem exists_orderSize_toFun_le (hA : F.IsConnection A) (m : ℕ) :
    ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i x, F.values.orderSize m ((Q i).toFun A) x ≤ c i := by
  obtain ⟨C, hC, hle⟩ := hQ.exists_isOrderBound m
  obtain ⟨R, hR⟩ := exists_ae_le hQ hA m
  refine ⟨fun i => (C i * (1 + R) ^ m : ℝ≥0), ENNReal.tsum_coe_ne_top_iff_summable.2
    (hC.mul_right _), fun i => forall_le_of_ae ((Q i).isSmooth hA) ?_⟩
  filter_upwards [hR i] with x hx
  refine ((hle i).orderSize_le (R := 1 + R) hA le_self_add fun j h1 hj =>
    (hx j hj).trans ?_).trans ?_
  · exact_mod_cast (le_add_self (a := R)).trans (le_self_pow₀ (a := 1 + R) le_self_add (by omega))
  · exact_mod_cast le_rfl

private theorem exists_orderSize_deriv_le (hA : F.IsConnection A) (ha : F.IsConnection a) (m : ℕ) :
    ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i x, F.values.orderSize m ((Q i).deriv A a) x ≤ c i := by
  obtain ⟨C, hC, hle⟩ := hQ.exists_isOrderBound m
  obtain ⟨R, hR⟩ := exists_ae_le hQ hA m
  obtain ⟨B, hB⟩ := exists_ae_le hQ ha m
  refine ⟨fun i => (C i * (B * (1 + R) ^ m) : ℝ≥0), ENNReal.tsum_coe_ne_top_iff_summable.2
    (hC.mul_right _), fun i => forall_le_of_ae ((Q i).isSmooth_deriv hA ha) ?_⟩
  filter_upwards [hR i, hB i] with x hx hx'
  refine ((hle i).orderSize_deriv_le (R := 1 + R) (B := B) hA ha le_self_add
    (fun j h1 hj => (hx j hj).trans ?_) fun j hj => (hx' j hj).trans ?_).trans ?_
  · exact_mod_cast (le_add_self (a := R)).trans (le_self_pow₀ (a := 1 + R) le_self_add (by omega))
  · exact_mod_cast le_mul_of_one_le_right' (one_le_pow₀ (le_self_add (a := 1) (b := R)))
  · rw [← mul_assoc]
    exact_mod_cast le_rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] hQ in
private theorem hasSum_of_orderSize {v : ℕ → M → FormSpace} {x : M} {c : ℕ → ℝ≥0∞}
    (hc : ∑' i, c i ≠ ⊤) (h : ∀ i x, F.values.orderSize 0 (v i) x ≤ c i) :
    HasSum (fun i => v i x) (∑' i, v i x) := by
  have h1 : ∑' i, ‖v i x‖ₑ ≠ ⊤ := ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum fun i => h i x)
  exact (Summable.of_norm (by simpa using ENNReal.summable_toReal h1)).hasSum

theorem hasSum_toFun (hA : F.IsConnection A) (x : M) :
    HasSum (fun i => (Q i).toFun A x) (∑' i, (Q i).toFun A x) :=
  let ⟨_, hc, h⟩ := exists_orderSize_toFun_le hQ hA 0
  hasSum_of_orderSize hc h

theorem hasSum_deriv (hA : F.IsConnection A) (ha : F.IsConnection a) (x : M) :
    HasSum (fun i => (Q i).deriv A a x) (∑' i, (Q i).deriv A a x) :=
  let ⟨_, hc, h⟩ := exists_orderSize_deriv_le hQ hA ha 0
  hasSum_of_orderSize hc h

omit hQ in
private theorem enorm_le_tsum {v : ℕ → FormSpace} {s : FormSpace} (h : HasSum v s) {c : ℕ → ℝ≥0∞}
    (hc : ∀ i, ‖v i‖ₑ ≤ c i) : ‖s‖ₑ ≤ ∑' i, c i :=
  h.tsum_eq ▸ enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hc)

omit hQ in
private theorem tsum_mul_le (x y : ℕ → ℝ≥0∞) : ∑' i, x i * y i ≤ (∑' i, x i) * ∑' i, y i := by
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ENNReal.le_tsum i)

/-- **Series of perturbations.** -/
def series : Perturbation F :=
  have h1 {A : M → FormSpace} (hA : F.IsConnection A) (m : ℕ) (K : Set M) (_ : IsCompact K) :
      ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
        ∀ i, ∀ x ∈ K, F.values.orderSize m ((Q i).toFun A) x ≤ c i :=
    let ⟨c, hc, h⟩ := exists_orderSize_toFun_le hQ hA m
    ⟨c, hc, fun i x _ => h i x⟩
  have h2 {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) (m : ℕ) (K : Set M)
      (_ : IsCompact K) : ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
        ∀ i, ∀ x ∈ K, F.values.orderSize m ((Q i).deriv A a) x ≤ c i :=
    let ⟨c, hc, h⟩ := exists_orderSize_deriv_le hQ hA ha m
    ⟨c, hc, fun i x _ => h i x⟩
  {
  toFun A x := ∑' i, (Q i).toFun A x
  deriv A a x := ∑' i, (Q i).deriv A a x
  majorant := .series (fun i => (Q i).majorant) hQ.summable_majorant
  bound := ∑' i, (Q i).bound
  support := L
  isSmooth hA := MetricBundle.isSmooth_tsum (fun i => (Q i).isSmooth hA) (h1 hA)
  apply_zero x hA := by
    refine ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 : FormSpace →L[ℝ] ℍ[ℝ]).hasSum
      (hasSum_toFun hQ hA x)).unique ?_
    simp [(Q _).apply_zero x hA]
  re_eq_zero x i hA := by
    have h (p : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) p = p.re := by simp [Quaternion.inner_def]
    refine (h _).symm.trans (((innerSL ℝ 1 ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).hasSum
      (hasSum_toFun hQ hA x)).unique ?_)
    simp [h, (Q _).re_eq_zero x i hA]
  eq_zero {A x} hx :=
    (tsum_congr fun i => (Q i).eq_zero fun h => hx (hQ.support_subset i h)).trans tsum_zero
  enorm_mul_sub_le {A B f} x hA hB hf := by
    let l : FormSpace × FormSpace →ₗ[ℝ] FormSpace :=
      { toFun := fun p => WithLp.toLp 2 fun i => f x * p.1 i - p.2 i * f x
        map_add' := fun p q => by
          ext i : 1
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
          noncomm_ring
        map_smul' := fun c p => by
          ext i : 1
          simp [smul_sub] }
    exact enorm_le_tsum (l.toContinuousLinearMap.hasSum ((hasSum_toFun hQ hB x).prodMk
      (hasSum_toFun hQ hA x))) fun i => (Q i).enorm_mul_sub_le x hA hB hf
  enorm_le x hA := by
    rw [ENNReal.coe_tsum hQ.summable_bound]
    exact enorm_le_tsum (hasSum_toFun hQ hA x) fun i => (Q i).enorm_le x hA
  enorm_gradient_le {A} x hA := by
    rw [MetricBundle.gradient_tsum (fun i => (Q i).isSmooth hA) (h1 hA), ENNReal.coe_tsum
      hQ.summable_bound]
    refine enorm_tsum_le_tsum_enorm.trans ?_
    exact (ENNReal.tsum_le_tsum fun i => (Q i).enorm_gradient_le x hA).trans_eq ENNReal.tsum_add
  isSmooth_deriv hA ha :=
    MetricBundle.isSmooth_tsum (fun i => (Q i).isSmooth_deriv hA ha) (h2 hA ha)
  deriv_add hA ha hb := funext fun x => by
    refine (hasSum_deriv hQ hA (ha.add hb) x).unique ?_
    simp only [(Q _).deriv_add hA ha hb]
    exact (hasSum_deriv hQ hA ha x).add (hasSum_deriv hQ hA hb x)
  deriv_smul c hA ha := funext fun x => by
    refine (hasSum_deriv hQ hA (ha.const_smul c) x).unique ?_
    simp only [(Q _).deriv_smul c hA ha]
    exact (hasSum_deriv hQ hA ha x).const_smul c
  enorm_deriv_le x hA ha :=
    enorm_le_tsum (hasSum_deriv hQ hA ha x) fun i => (Q i).enorm_deriv_le x hA ha
  enorm_sub_le {A a} x hA ha := by
    refine (enorm_le_tsum (((hasSum_toFun hQ (hA.add ha) x).sub (hasSum_toFun hQ hA x)).sub
      (hasSum_deriv hQ hA ha x)) fun i => (Q i).enorm_sub_le x hA ha).trans ?_
    simp only [sq]
    exact tsum_mul_le _ _
  enorm_deriv_sub_le {A a b} x hA ha hb := by
    exact (enorm_le_tsum ((hasSum_deriv hQ (hA.add hb) ha x).sub (hasSum_deriv hQ hA ha x))
      fun i => (Q i).enorm_deriv_sub_le x hA ha hb).trans (tsum_mul_le _ _)
  enorm_gradient_deriv_le {A a} x hA ha := by
    rw [MetricBundle.gradient_tsum (fun i => (Q i).isSmooth_deriv hA ha) (h2 hA ha)]
    refine enorm_tsum_le_tsum_enorm.trans ?_
    refine (ENNReal.tsum_le_tsum fun i => (Q i).enorm_gradient_deriv_le x hA ha).trans ?_
    rw [ENNReal.tsum_add]
    exact add_le_add le_rfl (tsum_mul_le _ _)
  enorm_secondDifference_le {A a b d} x hA ha hb hd := by
    refine (enorm_le_tsum ((((hasSum_deriv hQ ((hA.add hb).add hd) ha x).sub
      (hasSum_deriv hQ (hA.add hb) ha x)).sub (hasSum_deriv hQ (hA.add hd) ha x)).add
        (hasSum_deriv hQ hA ha x)) fun i =>
          (Q i).enorm_secondDifference_le x hA ha hb hd).trans ?_
    exact (tsum_mul_le _ _).trans (mul_le_mul' (tsum_mul_le _ _) le_rfl)
  exists_isCompact _ := ⟨L, hQ.isCompact, fun f h hfh x _ =>
    tsum_congr fun i => congrFun (hQ.majorant_congr i hfh) x⟩
  eLpNorm_six_le {a} ha := by
    have h3 : Measurable fun y => ‖a y‖ₑ := (ha.1.continuous_orderSize 0).measurable
    refine (PropertyP.eLpNorm_tsum_le (fun i => (Q i).majorant.measurable h3)
      (by norm_num)).trans ?_
    rw [ENNReal.coe_tsum hQ.summable_bound, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (Q i).eLpNorm_six_le ha
  orderSize_le m := by
    obtain ⟨C, hC, hle⟩ := hQ.exists_isOrderBound m
    refine ⟨∑' i, C i, fun A x R hA hR h => ?_⟩
    refine (MetricBundle.orderSize_tsum_le (fun i => (Q i).isSmooth hA) (h1 hA) m x).trans ?_
    rw [ENNReal.coe_tsum hC, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (hle i).orderSize_le hA hR fun j h1 hj =>
      (ENNReal.le_tsum i).trans (h j h1 hj)
  orderSize_deriv_le m := by
    obtain ⟨C, hC, hle⟩ := hQ.exists_isOrderBound m
    refine ⟨∑' i, C i, fun A a x R B hA ha hR h h' => ?_⟩
    refine (MetricBundle.orderSize_tsum_le (fun i => (Q i).isSmooth_deriv hA ha) (h2 hA ha) m
      x).trans ?_
    rw [ENNReal.coe_tsum hC, mul_assoc, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => ((hle i).orderSize_deriv_le hA ha hR (fun j h1 hj =>
      (ENNReal.le_tsum i).trans (h j h1 hj)) fun j hj =>
        (ENNReal.le_tsum i).trans (h' j hj)).trans_eq (mul_assoc _ _ _)
  }

omit [BoundarylessManifold I M] hQ in
/-- **Small factors.**  Perturbations which depend on the connection on a compact set only become
summable if they are multiplied by small positive numbers.  The factors may be so small that their
products with given numbers are summable, too. -/
theorem exists_isSummable (Q : ℕ → Perturbation F) (hL : IsCompact L)
    (hs : ∀ i, (Q i).support ⊆ L)
    (hQ : ∀ i f h, EqOn f h L → (Q i).majorant.toFun f = (Q i).majorant.toFun h) (B : ℕ → ℝ≥0) :
    ∃ (s t : ℕ → ℝ≥0) (ht : ∀ i, 0 < t i) (h1 : ∀ i, ‖(s i : ℝ)‖₊ ≤ t i)
      (h3 : ∀ i, ‖(s i : ℝ)‖₊ ≤ t i ^ 3), (∀ i, 0 < s i) ∧ (Summable fun i => s i * B i) ∧
        IsSummable (fun i => (Q i).rescale (s i) (ht i) (h1 i) (h3 i)) L := by
  choose C hC using fun i m => (Q i).exists_isOrderBound m
  -- the weights of the averages
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0,
      ∀ i, τ i = (1 / 2) ^ i / (1 + (Q i).majorant.bound + (Q i).bound) := ⟨_, fun _ => rfl⟩
  have hτ0 (i : ℕ) : 0 < τ i := by rw [hτ]; positivity
  have hτ1 (i : ℕ) : τ i ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    exact (pow_le_one₀ zero_le (by norm_num)).trans (le_self_add.trans le_self_add)
  have hτb {i : ℕ} {y : ℝ≥0} (hy : y ≤ 1 + (Q i).majorant.bound + (Q i).bound) :
      τ i * y ≤ (1 / 2) ^ i := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul' le_rfl hy
  have hg : Summable fun i : ℕ => (1 / 2 : ℝ≥0) ^ i := NNReal.summable_geometric (by norm_num)
  obtain ⟨σ, hσ0, hσ1, hσ⟩ :=
    exists_forall_summable_mul fun i m => C i m * (1 + (τ i)⁻¹) ^ (m + 1) + B i
  have h3 (i : ℕ) : ‖((τ i ^ 3 * σ i : ℝ≥0) : ℝ)‖₊ ≤ τ i ^ 3 := by
    rw [NNReal.nnnorm_eq]
    exact mul_le_of_le_one_right' (hσ1 i)
  refine ⟨fun i => τ i ^ 3 * σ i, τ, hτ0,
    fun i => (h3 i).trans (pow_le_of_le_one zero_le (hτ1 i) three_ne_zero), h3,
    fun i => mul_pos (pow_pos (hτ0 i) 3) (hσ0 i),
    NNReal.summable_of_le (fun i => mul_le_mul' (mul_le_of_le_one_left' (pow_le_one₀ zero_le
      (hτ1 i))) le_add_self) (hσ 0), ?_⟩
  exact
    { isCompact := hL
      support_subset := hs
      majorant_congr := fun i f h hfh => funext fun x =>
        congrArg (_ * ·) (congrFun (hQ i f h hfh) x)
      summable_majorant :=
        NNReal.summable_of_le (fun i => hτb (le_add_self.trans le_self_add)) hg
      summable_bound := NNReal.summable_of_le (fun i => hτb le_add_self) hg
      exists_isOrderBound := fun m => by
        refine ⟨_, NNReal.summable_of_le (fun i => ?_) (hσ m), fun i => (hC i m).smul _ (hτ0 i)⟩
        rw [NNReal.nnnorm_eq, mul_assoc]
        exact mul_le_mul' (mul_le_of_le_one_left' (pow_le_one₀ zero_le (hτ1 i))) le_self_add }

end Perturbation

end InstantonKnot

end FurtherProofs
