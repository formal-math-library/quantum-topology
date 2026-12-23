/-
Smooth spaces of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SeriesMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothSeries
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothTerm

/-!
# Smooth spaces of perturbations

The perturbations in a space depend linearly on their parameter.  If the directions are smooth and
their factors are small, then the perturbations are smooth functions of the parameter and of the
connection together.

## Main definition

* `FurtherProofs.InstantonKnot.PerturbationSpace.IsSmooth D`: smooth spaces.

## Main results

* `FurtherProofs.InstantonKnot.PerturbationSpace.IsSmooth.isSmoothTerm`: the perturbations in a
  smooth space are smooth.
* `FurtherProofs.InstantonKnot.exists_forall_isSmooth`: small factors.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

section Space

variable [BoundarylessManifold I M] [T2Space M]

/-- **Smooth spaces of perturbations.**  Near each connection with bounded first derivatives, the
perturbation `w` is a smooth function of `w` and of the form of class `L²_2` together, with values
of class `L²_1`. -/
structure PerturbationSpace.IsSmooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PerturbationSpace F X) : Prop where
  exists_contDiff {A : M → FormSpace} (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) :
    ∃ G : X × F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ G ∧
      ∀ w a, Represents (F.imaginaryValues.jetValue (G (w, F.imaginaryForms.testJet a)))
        ((D.perturbation w).toFun (A + fun x => toForm (a.1 x)))

/-- The perturbations in a smooth space are smooth. -/
theorem PerturbationSpace.IsSmooth.isSmoothTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : PerturbationSpace F X} (hD : D.IsSmooth) (w : X) : (D.perturbation w).IsSmoothTerm :=
  ⟨fun {A} hA {k C} hk hC => by
    obtain ⟨G, hG, h⟩ := hD.exists_contDiff hA hk
    have hG' : ContDiff ℝ ∞ fun J => G (w, J) - G (w, 0) :=
      (hG.comp (by fun_prop)).sub contDiff_const
    refine ⟨_, hG', fun J => F.imaginaryForms.denseRange_testJet.induction_on J (isClosed_eq
      (F.imaginaryValues.jetValue.continuous.comp hG'.continuous) (Continuous.comp
        (continuous_iff_continuousAt.2 fun J =>
          (Perturbation.hasFDerivAt_jetMap hA hC J).continuousAt)
            F.imaginaryForms.toJet.continuous)) fun a => ?_⟩
    have h0 := h w 0
    have h1 : (A + fun x => toForm ((0 : F.imaginaryForms.testSections).1 x)) = A :=
      (congrArg (A + ·) (funext fun _ => map_zero toForm)).trans (add_zero A)
    rw [map_zero, h1] at h0
    rw [map_sub]
    exact ((h w a).sub h0).eq (Perturbation.toForm_jetMap hA hC
      (MetricBundle.isSecondJet_testJet a).fst)⟩

end Space

variable [I.Boundaryless] [T2Space M]

/-- The value of a perturbation with compact support as a section of class `L²_1`. -/
private theorem exists_isJet_toFun {P : Perturbation F} {L : Set M} (hL : IsCompact L)
    (hP : P.support ⊆ L) : ∃ K : ℝ≥0 → ℝ≥0, ∀ A : M → FormSpace, F.IsConnection A →
      ∃ c : F.imaginaryValues.jets, F.imaginaryValues.IsJet c.1
        (fun x => imaginaryPart (P.toFun A x)) ∧
          ∀ k : ℝ≥0, (∀ x, F.forms.orderSize 1 A x ≤ k) → ‖c‖ ≤ K k := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, T.volume L ^ (1 / (2 : ℝ≥0∞).toReal) = V :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      hL.measure_lt_top.ne)).symm⟩
  refine ⟨fun k => 2 * (V * (2 * P.bound + P.majorant.bound * k)), fun A hA => ?_⟩
  have hp := MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)
  have hs := P.isSmooth hA
  have hu : F.imaginaryValues.IsSmooth fun x => imaginaryPart (P.toFun A x) := hp.isSmooth hs
  have h0 : ∀ x ∉ L, imaginaryPart (P.toFun A x) = 0 := fun x hx => by
    rw [P.eq_zero fun h => hx (hP h), map_zero]
  obtain ⟨c, hc⟩ := hu.exists_isJet (HasCompactSupport.intro hL h0)
  refine ⟨c, hc, fun k hk => ?_⟩
  have hs' : tsupport (fun x => imaginaryPart (P.toFun A x)) ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hL.isClosed
  have h1 : eLpNorm (F.imaginaryValues.orderSize 1 fun x => imaginaryPart (P.toFun A x)) 2
      T.volume ≤ (V * (2 * P.bound + P.majorant.bound * k) : ℝ≥0) := by
    refine (eLpNorm_mono_enorm_ae (g := L.indicator fun _ =>
      ((2 * P.bound + P.majorant.bound * k : ℝ≥0) : ℝ≥0∞)) ?_).trans_eq ?_
    · filter_upwards [P.majorant.ae_le (C := k)] with x hx
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL, enorm_eq_self, enorm_eq_self]
        refine (hp.orderSize_le norm_imaginaryPart_le 1 hs x).trans ?_
        rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
        refine (add_le_add (P.enorm_le x hA) ((P.enorm_gradient_le x hA).trans
          (add_le_add_right ((P.majorant.mono hk x).trans hx) _))).trans_eq ?_
        push_cast
        ring
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 fun h => hxL (hs' h)]
        simp
    · rw [eLpNorm_indicator_const hL.measurableSet two_ne_zero ENNReal.ofNat_ne_top, hV,
        enorm_eq_self, mul_comm, ENNReal.coe_mul]
  have h2 := MetricBundle.norm_le_of_eLpNorm_orderSize_le hc zero_le_one
    (by rwa [ENNReal.ofReal_one, mul_one])
  rwa [mul_one] at h2

omit [I.Boundaryless] [T2Space M] in
/-- The value at a connection and the variation there make up the value at a sum. -/
private theorem represents_jetValue_add {P : Perturbation F} {A : M → FormSpace}
    (hA : F.IsConnection A) {a : M → ImaginaryForm 4} (ha : F.imaginaryForms.IsSmooth a)
    {c v : F.imaginaryValues.jets}
    (hc : F.imaginaryValues.IsJet c.1 fun x => imaginaryPart (P.toFun A x))
    (hv : F.imaginaryValues.IsJet v.1 (P.variation A a)) :
    Represents (F.imaginaryValues.jetValue (c + v)) (P.toFun (A + fun x => toForm (a x))) := by
  filter_upwards [(hc.add hv).fst_ae_eq] with x hx
  refine (congrArg toForm hx).trans ?_
  rw [map_add, Perturbation.variation_eq hA ha, toForm_imaginaryPart fun i => P.re_eq_zero x i hA,
    add_sub_cancel]

/-- Bounded products. -/
private theorem exists_forall_mul_le {s B : ℕ → ℝ≥0} (hB : Summable fun i => s i * B i)
    {b : ℕ → ℝ≥0} (n : ℕ) (hb : ∀ i, n ≤ i → b i ≤ B i) : ∃ C, ∀ i, s i * b i ≤ C := by
  have h1 : Summable fun i => s i * b i := (NNReal.summable_nat_add_iff n).1
    (NNReal.summable_of_le (fun i => mul_le_mul' le_rfl (hb (i + n) le_add_self))
      ((NNReal.summable_nat_add_iff n).2 hB))
  exact ⟨∑' i, s i * b i, fun i => h1.le_tsum i fun _ _ => zero_le⟩

/-- **Small factors.**  There are numbers for smooth directions such that a space is smooth if the
products of the factors of the directions and of these numbers are summable. -/
theorem exists_forall_isSmooth {L : Set M} (hL : IsCompact L) {Q : ℕ → Perturbation F}
    (hs : ∀ i, (Q i).support ⊆ L) (hQ : ∀ i, (Q i).HasSmoothBounds) :
    ∃ B : ℕ → ℝ≥0, ∀ (D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1)) (s : ℕ → ℝ≥0),
      (∀ i w, D.coordinate i w = w i) → (∀ i A, (D.term i).toFun A = (s i : ℝ) • (Q i).toFun A) →
        (Summable fun i => s i * B i) → D.IsSmooth := by
  choose K₀ hK₀ using fun i => exists_isJet_toFun hL (hs i)
  choose K hK using fun i => (hQ i).exists_variationJets
  refine ⟨fun i => ∑ n ∈ Finset.range (i + 1),
    (K₀ i n + ∑ m ∈ Finset.range (n + 1), K i n m n),
    fun D s hD hDs hB => ⟨fun {A} hA {k} hk => ?_⟩⟩
  have hle (i n : ℕ) (h : n ≤ i) : K₀ i n + ∑ m ∈ Finset.range (n + 1), K i n m n ≤
      ∑ n ∈ Finset.range (i + 1), (K₀ i n + ∑ m ∈ Finset.range (n + 1), K i n m n) :=
    Finset.single_le_sum (f := fun n : ℕ => K₀ i n + ∑ m ∈ Finset.range (n + 1), K i n m n)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hs0 (n : ℕ) : ∃ C, ∀ i, s i * K₀ i n ≤ C :=
    exists_forall_mul_le hB n fun i hi => le_self_add.trans (hle i n hi)
  have hsK (n m : ℕ) (h : m ≤ n) : ∃ C, ∀ i, s i * K i n m n ≤ C :=
    exists_forall_mul_le hB n fun i hi => (Finset.single_le_sum (f := fun m => K i n m n)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans
        (le_add_self.trans (hle i n hi))
  choose c hc hcK using fun i => hK₀ i A hA
  choose v hv hvs hvK using fun i => hK i A hA
  have hv0 (i : ℕ) : v i 0 = 0 := by
    have h1 : (Q i).variation A (0 : F.imaginaryForms.testSections).1 = 0 := funext fun x => by
      have h2 : (A + fun y => toForm ((0 : F.imaginaryForms.testSections).1 y)) = A :=
        (congrArg (A + ·) (funext fun _ => map_zero toForm)).trans (add_zero A)
      rw [Perturbation.variation, h2, sub_self, map_zero, Pi.zero_apply]
    exact Subtype.ext ((h1 ▸ hv i 0).eq .zero)
  -- a natural number which is larger than all bounds
  let n (m : ℕ) (R : ℝ≥0) : ℕ := max ⌈k⌉₊ (max m ⌈R⌉₊)
  have hk' (m : ℕ) (R : ℝ≥0) (x : M) : F.forms.orderSize 1 A x ≤ (n m R : ℝ≥0) :=
    (hk x).trans (ENNReal.coe_le_coe.2 ((Nat.le_ceil k).trans (Nat.cast_le.2 (le_max_left _ _))))
  have hR (m : ℕ) (R : ℝ≥0) : (R : ℝ) ≤ (n m R : ℝ≥0) :=
    NNReal.coe_le_coe.2 ((Nat.le_ceil R).trans
      (Nat.cast_le.2 ((le_max_right m _).trans (le_max_right _ _))))
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_hasSum_smul F.imaginaryForms.denseRange_testJet hvs hv0
    (fun i => hcK i (n 0 0) (hk' 0 0)) (fun i m R a b ha hb => hvK i (n m R) (hk' m R) m (n m R) a b
      (ha.trans (hR m R)) (hb.trans (hR m R))) (hs0 (n 0 0))
        fun m R => hsK (n m R) m ((le_max_left m _).trans (le_max_right _ _))
  refine ⟨G, hG, fun w a => ae_eq_of_hasSum (F.imaginaryValues.jetValue.hasSum (hGf w a))
    toForm.toContinuousLinearMap ?_⟩
  have ha := hA.add (QuaternionBundle.isConnection_toForm (F := F) a.2.1)
  filter_upwards [ae_all_iff.2 fun i => ((represents_jetValue_add hA a.2.1 (hc i) (hv i a)).smul
    (s i)).smul (w i)] with x hx
  have h1 := D.hasSum_toFun ha w x
  simp only [hD, hDs] at h1
  refine h1.congr_fun fun i => ?_
  rw [map_smul, map_smul]
  exact hx i

end FurtherProofs.InstantonKnot
