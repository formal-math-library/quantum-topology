/-
Perturbations of the equation of anti-self-duality, carried from one manifold to another.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfPerturbation

/-!
# Carried perturbations

Open sets of two four-manifolds with bundles are identified.  A perturbation on one of them, which
depends on the connection on a closed set in the open set and vanishes outside of this set, is a
perturbation on the other one, too.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.exists_perturbation`: the carried
  perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Where the cut-off is one, sections are not changed. -/
private theorem smul_comp_eventuallyEq {M N V : Type*} [TopologicalSpace N] [AddCommGroup V]
    [Module ℝ V] {χ : N → ℝ} {x : N} (hχ : χ =ᶠ[𝓝 x] 1) (j : N → M) (f : M → V) :
    (fun x => χ x • f (j x)) =ᶠ[𝓝 x] f ∘ j := by
  filter_upwards [hχ] with z hz
  rw [hz, Pi.one_apply, one_smul, Function.comp_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {C : Set N}

section Vanishing

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] (P : Perturbation F)
  {A a : M → FormSpace}

/-- The averages of a smooth form are finite almost everywhere. -/
theorem Perturbation.ae_majorant_ne_top_of_isConnection (ha : F.IsConnection a) :
    ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤ := by
  have h1 (n : ℕ) : ∀ᵐ x ∂T.volume, x ∈ compactCovering M n →
      P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤ := by
    obtain ⟨L, hL, hL'⟩ := P.exists_isCompact (isCompact_compactCovering M n)
    have h2 := (P.majorant.eLpNorm_le (ha.1.stronglyMeasurable.enorm.indicator hL.measurableSet)
      one_le_two).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by
        have h3 := (ha.1.memLp_restrict 2 hL).eLpNorm_lt_top
        rwa [← eLpNorm_enorm, ← eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet] at h3))
    have h3 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h2
    filter_upwards [ae_lt_top ((P.majorant.measurable (ha.1.stronglyMeasurable.enorm.indicator
      hL.measurableSet)).enorm.pow_const _) h3.ne] with x hx hxn hx'
    rw [hL' _ (L.indicator fun y => ‖a y‖ₑ) (fun y hy => (indicator_of_mem hy _).symm) hxn] at hx'
    simp [hx'] at hx
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_mem_compactCovering x
  exact hx n hn

/-- The derivative of a perturbation vanishes where the perturbation does. -/
theorem Perturbation.deriv_eq_zero_of_isOpen (hA : F.IsConnection A) (ha : F.IsConnection a)
    {U : Set M} (hU : IsOpen U) (h : ∀ B, F.IsConnection B → ∀ x ∈ U, P.toFun B x = 0) {x : M}
    (hx : x ∈ U) : P.deriv A a x = 0 := by
  by_contra h1
  have h2 : IsOpen (U ∩ {x | ‖P.deriv A a x‖ ≠ 0}) :=
    hU.inter (isOpen_ne_fun (P.isSmooth_deriv hA ha).continuous_norm continuous_const)
  refine (h2.measure_pos T.volume ⟨x, hx, norm_ne_zero_iff.2 h1⟩).ne' (measure_mono_null ?_
    (ae_iff.1 (P.ae_majorant_ne_top_of_isConnection ha)))
  refine fun y hy hy' => hy.2 (norm_eq_zero.2 ?_)
  exact Perturbation.apply_deriv_eq_zero hA ha y (ContinuousLinearMap.id ℝ FormSpace)
    (fun B hB => h B hB y hy.1) hy'

end Vanishing

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Terms which vanish near a point satisfy the estimates of a perturbation there. -/
private theorem isPerturbationAt_of_eventuallyEq_zero {P : (M → FormSpace) → M → FormSpace}
    {D : (M → FormSpace) → (M → FormSpace) → M → FormSpace} {J : (M → ℝ≥0∞) → M → ℝ≥0∞} {b : ℝ≥0}
    {c : ℕ → ℝ≥0} {y : M} (hP : ∀ A, F.IsConnection A → P A =ᶠ[𝓝 y] 0)
    (hD : ∀ A a, F.IsConnection A → F.IsConnection a → D A a =ᶠ[𝓝 y] 0) :
    IsPerturbationAt F P D J b c y := by
  have h1 {A} (hA : F.IsConnection A) : P A y = 0 := (hP A hA).eq_of_nhds
  have h2 {A a} (hA : F.IsConnection A) (ha : F.IsConnection a) : D A a y = 0 :=
    (hD A a hA ha).eq_of_nhds
  have h3 {f : M → FormSpace} (hf : f =ᶠ[𝓝 y] 0) : y ∉ tsupport f :=
    notMem_tsupport_iff_eventuallyEq.2 hf
  refine ⟨fun {A B f} hA hB _ => ?_, fun {A} hA => ?_, fun {A} hA => ?_, fun {A a} hA ha => ?_,
    fun {A a} hA ha => ?_, fun {A a b} hA ha hb => ?_, fun {A a} hA ha => ?_,
    fun {A a b c} hA ha hb hc => ?_, fun m {A R} hA _ _ => ?_, fun m {A a R B} hA ha _ _ _ => ?_⟩
  · have h : (WithLp.toLp 2 fun i : Fin 4 => f y * P B y i - P A y i * f y) = (0 : FormSpace) :=
      PiLp.ext fun i => by simp [h1 hA, h1 hB]
    exact (congrArg enorm h).trans_le (by simp)
  · simp [h1 hA]
  · rw [F.values.gradient_eq_zero_of_notMem_tsupport (h3 (hP A hA))]
    simp
  · simp [h2 hA ha]
  · simp [h1 hA, h1 (hA.add ha), h2 hA ha]
  · simp [h2 hA ha, h2 (hA.add hb) ha]
  · rw [F.values.gradient_eq_zero_of_notMem_tsupport (h3 (hD A a hA ha))]
    simp
  · simp [h2 hA ha, h2 (hA.add hb) ha, h2 (hA.add hc) ha, h2 ((hA.add hb).add hc) ha]
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h3 (hP A hA))]
    exact zero_le
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h3 (hD A a hA ha))]
    exact zero_le

namespace MetricFrame.IsSharedCutoff

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- First derivatives of sections which are cut off. -/
private theorem orderSize_one_smul_comp_le (h : T'.IsSharedCutoff T j δ χ χ') {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
    {G' : MetricBundle T' V} (hG : G'.IsIdentification G j) {f : M → V} (hf : G.IsSmooth f)
    (x : N) : G'.orderSize 1 (fun x => χ x • f (j x)) x ≤
      ((1 + (√(4 : ℕ) * δ).toNNReal : ℝ≥0) : ℝ≥0∞) *
        j.source.indicator (G.orderSize 1 f ∘ j) x := by
  by_cases hx : x ∈ j.source
  · have hc : ‖χ x‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact h.abs_le_left x
    have hd : ‖T'.tensorDeriv V χ x (f (j x))‖ₑ ≤ (√(4 : ℕ) * δ).toNNReal * ‖f (j x)‖ₑ := by
      refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left ?_ _)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (T'.norm_tensorDeriv_le h.nonneg fun i => ?_)
      refine abs_le_of_sq_le_sq ?_ h.nonneg
      exact (Finset.single_le_sum (f := fun i => frameDeriv T'.frame i χ x ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (h.sum_sq_frameDeriv_left_le x)
    rw [indicator_of_mem hx, Function.comp_apply, MetricBundle.orderSize_succ,
      MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, MetricBundle.orderSize_zero,
      h.gradient_smul_comp hG hf, enorm_smul]
    calc _ ≤ ‖f (j x)‖ₑ + (‖G.gradient f (j x)‖ₑ +
          (√(4 : ℕ) * δ).toNNReal * ‖f (j x)‖ₑ) := by
          refine add_le_add (mul_le_of_le_one_left' hc) ((enorm_add_le _ _).trans ?_)
          rw [enorm_smul]
          exact add_le_add (mul_le_of_le_one_left' hc) hd
      _ ≤ _ := by
        rw [← add_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_mul_right le_self_add _)
  · have h1 : x ∉ tsupport fun x => χ x • f (j x) := fun h' =>
      hx (h.tsupport_subset (tsupport_smul_subset_left χ _ h'))
    rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 h1]
    exact zero_le

variable (h : T'.IsSharedCutoff T j δ χ χ') (hχ : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1)
include h hχ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] in
/-- The set where the cut-off is one lies in the source. -/
theorem mem_source {x : N} (hx : x ∈ C) : x ∈ j.source := by
  by_contra h1
  exact zero_ne_one ((h.eq_zero h1).symm.trans (hχ x hx).eq_of_nhds)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] in
/-- Closed sets where the cut-off is one are closed on both manifolds. -/
theorem isClosed_image (hC : IsClosed C) : IsClosed (j '' C) := by
  have h1 : j '' C ⊆ tsupport χ' := image_subset_iff.2 fun x hx => subset_tsupport _ (by
    rw [Function.mem_support, h.apply_eq x (h.mem_source hχ hx), (hχ x hx).eq_of_nhds]
    exact one_ne_zero)
  refine isClosed_of_closure_subset fun y hy => ?_
  have h2 : y ∈ j.target :=
    h.tsupport_subset' (closure_minimal h1 (isClosed_tsupport χ') hy)
  refine ⟨j.symm y, hC.closure_subset ?_, j.right_inv h2⟩
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have h3 : ∀ᶠ z in 𝓝 y, j.symm z ∈ U := (j.continuousAt_symm h2) hU
  obtain ⟨_, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hy _ h3
  exact ⟨x, by rwa [mem_ofPred_eq, j.left_inv (h.mem_source hχ hx)] at hz, hx⟩

variable (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {Q : Perturbation F'}
  (hQ : ∀ f g, EqOn f g C → EqOn (Q.majorant.toFun f) (Q.majorant.toFun g) C)
include hj hQ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The estimates of a perturbation** hold on the other manifold. -/
private theorem isPerturbationAt {P : (M → FormSpace) → M → FormSpace}
    {D : (M → FormSpace) → (M → FormSpace) → M → FormSpace} {J : (M → ℝ≥0∞) → M → ℝ≥0∞} {b : ℝ≥0}
    {c : ℕ → ℝ≥0} {x : N} (hx : x ∈ C)
    (hP : ∀ A, ∀ y ∈ j.target, P A y = Q.toFun (fun x => χ x • A (j x)) (j.symm y))
    (hD : ∀ A a, ∀ y ∈ j.target,
      D A a y = Q.deriv (fun x => χ x • A (j x)) (fun x => χ x • a (j x)) (j.symm y))
    (hJ : ∀ f, J f (j x) = Q.majorant.toFun (C.indicator (f ∘ j)) x)
    (hb : Q.bound ≤ b)
    (hc : ∀ (m : ℕ) (A : N → FormSpace) (x : N) (R : ℝ≥0), F'.IsConnection A → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (F'.forms.orderSize i A) x ≤ R ^ i) →
        F'.values.orderSize m (Q.toFun A) x ≤ c m * R ^ m)
    (hc' : ∀ (m : ℕ) (A a : N → FormSpace) (x : N) (R B : ℝ≥0), F'.IsConnection A →
      F'.IsConnection a → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → Q.majorant.toFun (F'.forms.orderSize i A) x ≤ R ^ i) →
      (∀ i ≤ m, Q.majorant.toFun (F'.forms.orderSize i a) x ≤ B * R ^ i) →
        F'.values.orderSize m (Q.deriv A a) x ≤ c m * B * R ^ m) :
    IsPerturbationAt F P D J b c (j x) := by
  set t : (M → FormSpace) → N → FormSpace := fun A x => χ x • A (j x) with ht'
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection (t A) :=
    ⟨h.isSmooth_smul_comp hj.forms hA.1, fun x i => by
      show (χ x • A (j x) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]⟩
  have hxj := h.mem_source hχ hx
  have hy : j x ∈ j.target := j.map_source hxj
  have hxy : j.symm (j x) = x := j.left_inv hxj
  -- the averages
  have hJ' {f : M → ℝ≥0∞} {g : N → ℝ≥0∞} (hfg : ∀ z ∈ C, g z = f (j z)) :
      J f (j x) = Q.majorant.toFun g x := (hJ f).trans
    (hQ _ _ (fun z hz => (indicator_of_mem hz _).trans (hfg z hz).symm) hx)
  have hJo {a} (ha : F.IsConnection a) (m : ℕ) : J (F.forms.orderSize m a) (j x) =
      Q.majorant.toFun (F'.forms.orderSize m (t a)) x := hJ' fun z hz => by
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m (smul_comp_eventuallyEq (hχ z hz) j a),
      hj.forms.orderSize_comp m (h.mem_source hχ hz) (ha.1.isSmoothAt _)]
  have hJ0 {a} (ha : F.IsConnection a) : J (fun y => ‖a y‖ₑ) (j x) =
      Q.majorant.toFun (fun x => ‖t a x‖ₑ) x := hJo ha 0
  -- the values
  have hG {a : M → FormSpace} {g : N → FormSpace} (hg : F'.values.IsSmooth g)
      (hag : ∀ y ∈ j.target, a y = g (j.symm y)) :
      F.values.gradient a (j x) = F'.values.gradient g x := by
    have h1 : a =ᶠ[𝓝 (j x)] g ∘ j.symm := by
      filter_upwards [j.open_target.mem_nhds hy] with z hz using hag z hz
    have h2 := hj.values.symm.gradient_comp hy (hg.isDiffAt _)
    rw [hxy] at h2
    rw [← h2]
    exact PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h1 i
  have hO {a : M → FormSpace} {g : N → FormSpace} (hg : F'.values.IsSmooth g)
      (hag : ∀ y ∈ j.target, a y = g (j.symm y)) (m : ℕ) :
      F.values.orderSize m a (j x) = F'.values.orderSize m g x := by
    have h1 : a =ᶠ[𝓝 (j x)] g ∘ j.symm := by
      filter_upwards [j.open_target.mem_nhds hy] with z hz using hag z hz
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h1,
      hj.values.symm.orderSize_comp m hy (hg.isSmoothAt _), hxy]
  have hadd (A a : M → FormSpace) : t (A + a) = t A + t a := funext fun z => smul_add _ _ _
  have hb' : (Q.bound : ℝ≥0∞) ≤ b := ENNReal.coe_le_coe.2 hb
  have hP' (A) : P A (j x) = Q.toFun (t A) x := (hP A _ hy).trans (by rw [hxy])
  have hD' (A a) : D A a (j x) = Q.deriv (t A) (t a) x := (hD A a _ hy).trans (by rw [hxy])
  refine ⟨fun {A B f} hA hB hf => ?_, fun {A} hA => ?_, fun {A} hA => ?_, fun {A a} hA ha => ?_,
    fun {A a} hA ha => ?_, fun {A a b} hA ha hb => ?_, fun {A a} hA ha => ?_,
    fun {A a b c} hA ha hb hc => ?_, fun m {A R} hA hR hi => ?_,
    fun m {A a R B} hA ha hR hi hi' => ?_⟩
  · have h1 := Q.enorm_mul_sub_le x (ht hA) (ht hB) (h.isSmooth_smul_comp hj hf)
    have h2 {z} (hz : z ∈ C) : χ z = 1 := (hχ z hz).eq_of_nhds
    rw [h2 hx, one_smul] at h1
    rw [hP', hP']
    refine h1.trans_eq (hJ' fun z hz => ?_).symm
    have h3 (i : Fin 4) : F'.deriv i (fun x => χ x • f (j x)) z = F.deriv i f (j z) := by
      rw [MetricBundle.deriv_congr_of_eventuallyEq (smul_comp_eventuallyEq (hχ z hz) j f) i,
        hj.deriv_comp (h.mem_source hχ hz) (hf.isDiffAt _)]
    simp only [h3, ht', h2 hz, one_smul]
  · rw [hP']
    exact (Q.enorm_le x (ht hA)).trans hb'
  · rw [hG (Q.isSmooth (ht hA)) (hP A), hJo hA]
    exact (Q.enorm_gradient_le x (ht hA)).trans (add_le_add hb' le_rfl)
  · rw [hD', hJ0 ha]
    exact Q.enorm_deriv_le x (ht hA) (ht ha)
  · rw [hD', hJ0 ha, hP', hP', hadd]
    exact Q.enorm_sub_le x (ht hA) (ht ha)
  · rw [hD', hD', hJ0 ha, hJ0 hb, hadd]
    exact Q.enorm_deriv_sub_le x (ht hA) (ht ha) (ht hb)
  · rw [hG (Q.isSmooth_deriv (ht hA) (ht ha)) (hD A a), hJ0 ha, hJo ha, hJo hA]
    exact Q.enorm_gradient_deriv_le x (ht hA) (ht ha)
  · rw [hD', hD', hD', hD', hJ0 ha, hJ0 hb, hJ0 hc, hadd, hadd, hadd]
    exact Q.enorm_secondDifference_le x (ht hA) (ht ha) (ht hb) (ht hc)
  · rw [hO (Q.isSmooth (ht hA)) (hP A)]
    exact hc m _ x R (ht hA) hR fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2)
  · rw [hO (Q.isSmooth_deriv (ht hA) (ht ha)) (hD A a)]
    exact hc' m _ _ x R B (ht hA) (ht ha) hR
      (fun i h1 h2 => (hJo hA i).symm.trans_le (hi i h1 h2))
      fun i h1 => (hJo ha i).symm.trans_le (hi' i h1)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N]

/-- **Perturbations are carried along identifications**, if they vanish outside of a closed set on
which the cut-off is one, and depend there on the connection on this set only. -/
theorem exists_perturbation (hC : IsClosed C) (hs : Q.support ⊆ C) :
    ∃ P : Perturbation F, P.support = j '' C ∧
      (∀ f, P.majorant.toFun f =
        (j '' C).indicator fun y => Q.majorant.toFun (C.indicator (f ∘ j)) (j.symm y)) ∧
      ∀ A, P.toFun A =
        j.target.indicator fun y => Q.toFun (fun x => χ x • A (j x)) (j.symm y) := by
  set t : (M → FormSpace) → N → FormSpace := fun A x => χ x • A (j x) with ht'
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection (t A) :=
    ⟨h.isSmooth_smul_comp hj.forms hA.1, fun x i => by
      show (χ x • A (j x) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]⟩
  have hCj : C ⊆ j.source := fun x hx => h.mem_source hχ hx
  have hjC : IsClosed (j '' C) := h.isClosed_image hχ hC
  have hjC' : j '' C ⊆ j.target := image_subset_iff.2 fun x hx => j.map_source (hCj hx)
  set J : Majorant T.volume := h.toIsIdentification.carryMajorant Q.majorant hC.measurableSet hCj
    hjC.measurableSet hjC' with hJd
  have hJ (f) {x : N} (hx : x ∈ C) :
      J.toFun f (j x) = Q.majorant.toFun (C.indicator (f ∘ j)) x := by
    refine (indicator_of_mem (mem_image_of_mem j hx) _).trans ?_
    rw [Function.comp_apply, j.left_inv (hCj hx)]
  -- the values
  have h0 {A} (x) (hx : x ∉ C) : Q.toFun A x = 0 := Q.eq_zero fun h => hx (hs h)
  have h0' {A a} (hA : F'.IsConnection A) (ha : F'.IsConnection a) (x) (hx : x ∉ C) :
      Q.deriv A a x = 0 :=
    Q.deriv_eq_zero_of_isOpen hA ha hC.isOpen_compl (fun B _ x hx => h0 x hx) hx
  have hz {g : N → FormSpace} (hg : ∀ x ∉ C, g x = 0) {y : M} (hy : y ∉ j '' C) :
      j.target.indicator (g ∘ j.symm) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hjC.isOpen_compl.mem_nhds hy] with z hz
    refine indicator_apply_eq_zero.2 fun hz' => hg _ fun h => hz ⟨_, h, j.right_inv hz'⟩
  have hsm {g : N → FormSpace} (hg : F'.values.IsSmooth g) (hg0 : ∀ x ∉ C, g x = 0) :
      F.values.IsSmooth (j.target.indicator (g ∘ j.symm)) := by
    refine MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : y ∈ j.target
    · refine ((hj.values.symm.isSmoothAt_comp_iff hy).2 (hg.isSmoothAt _)).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    · exact (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq
        (hz hg0 fun h => hy (hjC' h))
  -- the estimates
  choose c₁ hc₁ using Q.orderSize_le
  choose c₂ hc₂ using Q.orderSize_deriv_le
  set b : ℝ≥0 := (1 + (√(4 : ℕ) * δ).toNNReal) * Q.bound
  have hb : Q.bound ≤ b := le_mul_of_one_le_left' le_self_add
  set c : ℕ → ℝ≥0 := fun m => c₁ m + c₂ m
  set P' : (M → FormSpace) → M → FormSpace := fun A =>
    j.target.indicator (Q.toFun (t A) ∘ j.symm)
  set D' : (M → FormSpace) → (M → FormSpace) → M → FormSpace := fun A a =>
    j.target.indicator (Q.deriv (t A) (t a) ∘ j.symm)
  have hat (y : M) : IsPerturbationAt F P' D' J.toFun b c y := by
    by_cases hy : y ∈ j '' C
    · obtain ⟨x, hx, rfl⟩ := hy
      exact h.isPerturbationAt hχ hj hQ hx (fun A y hy => indicator_of_mem hy _)
        (fun A a y hy => indicator_of_mem hy _) (fun f => hJ f hx) hb
        (fun m A x R hA hR hi => (hc₁ m A x R hA hR hi).trans (mul_le_mul_left
          (ENNReal.coe_le_coe.2 le_self_add) _))
        fun m A a x R B hA ha hR hi hi' => (hc₂ m A a x R B hA ha hR hi hi').trans
          (mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _) _)
    · exact isPerturbationAt_of_eventuallyEq_zero (fun A _ => hz h0 hy)
        fun A a hA ha => hz (h0' (ht hA) (ht ha)) hy
  have hadd (a b : M → FormSpace) : t (a + b) = t a + t b := funext fun x => smul_add _ _ _
  have hsmul (u : ℝ) (a : M → FormSpace) : t (u • a) = u • t a := funext fun x =>
    smul_comm (χ x) u (a (j x))
  refine ⟨
    { toFun := P'
      deriv := D'
      majorant := J
      bound := b
      support := j '' C
      isSmooth := fun hA => hsm (Q.isSmooth (ht hA)) h0
      apply_zero := fun {A} y hA => by
        by_cases hy : y ∈ j.target
        · exact (congrArg (fun a : FormSpace => a 0) (indicator_of_mem hy _)).trans
            (Q.apply_zero _ (ht hA))
        · exact congrArg (fun a : FormSpace => a 0) (indicator_of_notMem hy _)
      re_eq_zero := fun {A} y i hA => by
        by_cases hy : y ∈ j.target
        · exact (congrArg (fun a : FormSpace => (a i).re) (indicator_of_mem hy _)).trans
            (Q.re_eq_zero _ i (ht hA))
        · exact congrArg (fun a : FormSpace => (a i).re) (indicator_of_notMem hy _)
      eq_zero := fun hy => (hz h0 hy).eq_of_nhds
      enorm_mul_sub_le := fun y hA hB hf => (hat y).enorm_mul_sub_le hA hB hf
      enorm_le := fun y hA => (hat y).enorm_le hA
      enorm_gradient_le := fun y hA => (hat y).enorm_gradient_le hA
      isSmooth_deriv := fun hA ha => hsm (Q.isSmooth_deriv (ht hA) (ht ha)) (h0' (ht hA) (ht ha))
      deriv_add := fun {A a b} hA ha hb => by
        show j.target.indicator (Q.deriv (t A) (t (a + b)) ∘ j.symm) = _
        rw [hadd, Q.deriv_add (ht hA) (ht ha) (ht hb)]
        exact indicator_add' _ _ _
      deriv_smul := fun {A a} u hA ha => by
        show j.target.indicator (Q.deriv (t A) (t (u • a)) ∘ j.symm) = _
        rw [hsmul, Q.deriv_smul u (ht hA) (ht ha)]
        exact indicator_const_smul j.target u (Q.deriv (t A) (t a) ∘ j.symm)
      enorm_deriv_le := fun y hA ha => (hat y).enorm_deriv_le hA ha
      enorm_sub_le := fun y hA ha => (hat y).enorm_sub_le hA ha
      enorm_deriv_sub_le := fun y hA ha hb => (hat y).enorm_deriv_sub_le hA ha hb
      enorm_gradient_deriv_le := fun y hA ha => (hat y).enorm_gradient_deriv_le hA ha
      enorm_secondDifference_le := fun y hA ha hb hc =>
        (hat y).enorm_secondDifference_le hA ha hb hc
      exists_isCompact := fun {K} hK => by
        have h1 : IsCompact (j.symm '' (K ∩ j '' C)) := (hK.inter_right hjC).image_of_continuousOn
          (j.continuousOn_symm.mono fun y hy => hjC' hy.2)
        obtain ⟨L, hL, hL'⟩ := Q.exists_isCompact h1
        refine ⟨j '' (L ∩ C), (hL.inter_right hC).image_of_continuousOn
          (j.continuousOn.mono fun x hx => hCj hx.2), fun f g hfg y hy => ?_⟩
        by_cases hy' : y ∈ j '' C
        · refine (indicator_of_mem hy' _).trans (Eq.trans ?_ (indicator_of_mem hy' _).symm)
          refine hL' _ _ (fun x hx => ?_) (mem_image_of_mem _ ⟨hy, hy'⟩)
          by_cases hx' : x ∈ C
          · rw [indicator_of_mem hx', indicator_of_mem hx']
            exact hfg (mem_image_of_mem j ⟨hx, hx'⟩)
          · rw [indicator_of_notMem hx', indicator_of_notMem hx']
        · exact (indicator_of_notMem hy' _).trans (indicator_of_notMem hy' _).symm
      eLpNorm_six_le := fun {a} ha => by
        have hm : Measurable (F.forms.orderSize 1 a) :=
          ha.1.stronglyMeasurable.enorm.add ha.1.stronglyMeasurable_gradient.enorm
        have h1 : J.toFun (fun y => ‖a y‖ₑ) =
            (j '' C).indicator (Q.majorant.toFun (fun x => ‖t a x‖ₑ) ∘ j.symm) := by
          refine indicator_congr ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [Function.comp_apply, Function.comp_apply, j.left_inv (hCj hx)]
          refine hQ _ _ (fun z hz => (indicator_of_mem hz _).trans ?_) hx
          show ‖a (j z)‖ₑ = ‖χ z • a (j z)‖ₑ
          rw [(hχ z hz).eq_of_nhds, Pi.one_apply, one_smul]
        rw [h1]
        refine (h.toIsIdentification.symm.eLpNorm_indicator_comp_le hjC'
          (Q.majorant.measurable (ht ha).1.stronglyMeasurable.enorm) 6).trans
            ((Q.eLpNorm_six_le (ht ha)).trans ?_)
        rw [ENNReal.coe_mul, mul_comm (ENNReal.ofNNReal _) (Q.bound : ℝ≥0∞), mul_assoc]
        refine mul_le_mul_right ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
          (g := j.source.indicator (F.forms.orderSize 1 a ∘ j)) (ae_of_all _ fun x =>
            h.orderSize_one_smul_comp_le hj.forms ha.1 x) 2).trans ?_) _
        rw [ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_right
          (h.toIsIdentification.eLpNorm_indicator_comp_le subset_rfl hm 2) _
      orderSize_le := fun m => ⟨c m, fun A y R hA hR hi => (hat y).orderSize_le m hA hR hi⟩
      orderSize_deriv_le := fun m => ⟨c m, fun A a y R B hA ha hR hi hi' =>
        (hat y).orderSize_deriv_le m hA ha hR hi hi'⟩ }, rfl, fun f => rfl, fun A => rfl⟩

end MetricFrame.IsSharedCutoff

end FurtherProofs.InstantonKnot
