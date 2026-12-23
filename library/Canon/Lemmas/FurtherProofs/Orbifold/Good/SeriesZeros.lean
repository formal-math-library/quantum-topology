/-
The equation of anti-self-duality with a series of terms near a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SeriesMap
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SingularZeros
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothSeries
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SmoothTerm

/-!
# Series of terms near a connection

A series of terms with summable coefficients is added to the perturbed equation of
anti-self-duality.  Near a connection at which the linearised equation is onto together with these
terms, the coefficients with a small solution at which the linearised equation is not onto form a
closed set without interior.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.IsGenericSeries R s`: small factors for the terms.

## Main results

* `ContinuousLinearMap.IsFredholm.surjective_coprod`: Fredholm operators with parameters.
* `FurtherProofs.Orbifold.exists_contDiff_one_hasSum`: series of maps of class `C¹`.
* `FurtherProofs.Orbifold.Perturbation.exists_forall_isGenericSeries`: the coefficients of
  the singular solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace formBracket)

set_option maxSynthPendingDepth 3

noncomputable section

/-- A Fredholm operator to a Hilbert space is onto together with an operator `L`, if no vector is
orthogonal to the values of both. -/
theorem ContinuousLinearMap.IsFredholm.surjective_coprod {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : X →L[ℝ] Y} (hD : D.IsFredholm)
    {L : Z →L[ℝ] Y} (h : ∀ p, (∀ x, ⟪p, D x⟫ = 0) → (∀ c, ⟪p, L c⟫ = 0) → p = 0) :
    Surjective (L.coprod D) := by
  have := hD.finite_coker
  have : IsClosed (D.range : Set Y) := hD.isClosed_range
  have hle : D.range ≤ (L.coprod D).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(0, x), by simp⟩
  have h1 : IsClosed ((L.coprod D).range : Set Y) := by
    have h2 : (L.coprod D).range = ((L.coprod D).range.map D.range.mkQ).comap D.range.mkQ := by
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 hle]
    rw [h2]
    exact ((L.coprod D).range.map D.range.mkQ).closed_of_finiteDimensional.preimage
      D.range.mkQL.continuous
  have : CompleteSpace (L.coprod D).range := h1.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
  have hp' (c : Z) (x : X) : ⟪p, L.coprod D (c, x)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hp
  exact h p (fun x => by simpa using hp' 0 x) fun c => by simpa using hp' c 0

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Represents ae_eq_of_hasSum exists_contDiff_hasSum_smul
  imaginaryPart toForm)

/-- Series of maps of class `C¹` with summable bounds for the derivatives. -/
private theorem contDiff_one_tsum {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℕ → X → Y}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ b i) (h0 : Summable fun i => f i 0) :
    (∀ x, Summable fun i => f i x) ∧ ContDiff ℝ 1 fun x => ∑' i, f i x := by
  have h1 (i : ℕ) (x : X) : HasFDerivAt (f i) (fderiv ℝ (f i) x) x :=
    ((hf i).differentiable one_ne_zero x).hasFDerivAt
  exact ⟨summable_of_summable_hasFDerivAt hb h1 h h0, contDiff_one_iff_hasFDerivAt.2
    ⟨_, continuous_tsum (fun i => (hf i).continuous_fderiv one_ne_zero) hb h,
      hasFDerivAt_tsum hb h1 h h0⟩⟩

/-- **Series of maps of class `C¹`** with variable coefficients. -/
theorem exists_contDiff_one_hasSum {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {f : ℕ → X → Y} (hf : ∀ i, ContDiff ℝ 1 (f i)) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ b i) (h0 : ∀ i, ‖f i 0‖ ≤ b i) {e : ℕ → Z →L[ℝ] ℝ}
    (he : ∀ i, ‖e i‖ ≤ 1) :
    ∃ g : Z × X → Y, ContDiff ℝ 1 g ∧ ∀ c x, HasSum (fun i => e i c • f i x) (g (c, x)) := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℕ → Y →L[ℝ] Z →L[ℝ] Y, (∀ i, ‖L i‖ ≤ 1) ∧
      ∀ i y c, L i y c = e i c • y :=
    ⟨fun i => ContinuousLinearMap.smulRightL ℝ Z Y (e i), fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
        (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
          (mul_le_mul_of_nonneg_right (he i) (norm_nonneg y)), fun i y c => rfl⟩
  have h1 (i : ℕ) (x : X) : HasFDerivAt (fun x => L i (f i x)) (L i ∘L fderiv ℝ (f i) x) x :=
    (L i).hasFDerivAt.comp x ((hf i).differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨h2, h3⟩ := contDiff_one_tsum (f := fun i x => L i (f i x))
    (fun i => (L i).contDiff.comp (hf i)) hb (fun i x => by
      rw [(h1 i x).fderiv]
      exact ((L i).opNorm_comp_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hL i)).trans (h i x))) (.of_norm_bounded hb
          fun i => ((L i).le_of_opNorm_le (hL i) _).trans ((one_mul _).trans_le (h0 i)))
  refine ⟨fun z => (∑' i, L i (f i z.2)) z.1, (h3.comp contDiff_snd).clm_apply contDiff_fst,
    fun c x => ?_⟩
  exact ((h2 x).hasSum.mapL (ContinuousLinearMap.apply ℝ Y c)).congr_fun fun i => (hLe i _ c).symm

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {R : ℕ → Perturbation F} {s : ℕ → ℝ≥0} {Q : lp (fun _ : ℕ => ℝ) 1 → Perturbation F}
  {r : ℕ → F.imaginaryValues.jets} {A : M → FormSpace} {C : ℝ≥0} {J : F.imaginaryForms.jets}
  {w : M → ImaginaryForm 4} (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C)

omit [I.Boundaryless] in
/-- The values at the connection itself. -/
theorem jetMap_zero : P.jetMap hA hC 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [P.toForm_jetMap hA hC (J := 0) .zero,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
  have h3 : (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A :=
    (congrArg (A + ·) (funext fun y => map_zero toForm)).trans (add_zero A)
  rw [h3, sub_self] at h1
  rw [h2]
  exact toForm.injective (h1.trans (map_zero _).symm)

/-- The terms with their coefficients, on forms of class `L²_1`. -/
private theorem exists_contDiff_one_series
    (hs : Summable fun i => s i * ((R i).majorant.bound + ‖r i‖₊)) :
    ∃ f : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume,
      ContDiff ℝ 1 f ∧ ∀ c J, HasSum (fun i => c i • (s i : ℝ) •
        ((R i).jetMap hA hC J + F.imaginaryValues.jetValue (r i))) (f (c, J)) := by
  have h2 (i : ℕ) (J : F.imaginaryForms.jets) : HasFDerivAt (fun J => (s i : ℝ) •
      ((R i).jetMap hA hC J + F.imaginaryValues.jetValue (r i)))
        ((s i : ℝ) • (R i).jetDeriv hA hC J) J :=
    ((hasFDerivAt_jetMap hA hC J).add_const _).fun_const_smul (s i : ℝ)
  refine exists_contDiff_one_hasSum (fun i => (((contDiff_two_jetMap hA hC).of_le
    one_le_two).add contDiff_const).const_smul (s i : ℝ)) (NNReal.summable_coe.2 hs)
      (fun i J => ?_) (fun i => ?_) (e := fun i => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i) fun i =>
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
          (lp.norm_apply_le_norm one_ne_zero w i).trans_eq (one_mul _).symm
  · rw [(h2 i J).fderiv, norm_smul, NNReal.norm_eq, NNReal.coe_mul]
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
      fun K => (norm_jetDeriv_apply_le hA hC J K).trans ?_) (NNReal.coe_nonneg _)
    exact mul_le_mul (NNReal.coe_le_coe.2 le_self_add) (MetricBundle.norm_jetValue_le K)
      (norm_nonneg _) (NNReal.coe_nonneg _)
  · rw [jetMap_zero, zero_add, norm_smul, NNReal.norm_eq, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left ((MetricBundle.norm_jetValue_le (r i)).trans
      (NNReal.coe_le_coe.2 (le_add_self (a := ‖r i‖₊)))) (NNReal.coe_nonneg _)

section Series

variable (hQ : ∀ (c) {B : M → FormSpace} (x), F.IsConnection B →
    HasSum (fun i => c i • (s i : ℝ) • (R i).toFun B x) ((Q c).toFun B x))
  (hr : ∀ i, Represents (F.imaginaryValues.jetValue (r i)) ((R i).toFun A))
  {f : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume}
  (hf : ∀ c J, HasSum (fun i => c i • (s i : ℝ) •
    ((R i).jetMap hA hC J + F.imaginaryValues.jetValue (r i))) (f (c, J)))
include hQ hr hf

omit [I.Boundaryless] in
/-- The values of the series at smooth forms. -/
private theorem represents_series (c : lp (fun _ : ℕ => ℝ) 1) (hJ : F.imaginaryForms.IsJet J.1 w) :
    Represents (f (c, J)) ((Q c).toFun (A + fun y => toForm (w y))) := by
  refine ae_eq_of_hasSum (hf c J) toForm.toContinuousLinearMap ?_
  have h1 (i : ℕ) : Represents ((R i).jetMap hA hC J)
      ((R i).toFun (A + fun y => toForm (w y)) - (R i).toFun A) := toForm_jetMap hA hC hJ
  filter_upwards [ae_all_iff.2 fun i => (((h1 i).add (hr i)).smul (s i)).smul (c i)] with x hx
  refine (hQ c x (hA.add (QuaternionBundle.isConnection_toForm hJ.isSmooth))).congr_fun
    fun i => (hx i).trans ?_
  simp only [Pi.smul_apply, sub_add_cancel]

/-- The equation for fixed coefficients. -/
private theorem sliceMap_add_series (hfc : Continuous f) (c : lp (fun _ : ℕ => ℝ) 1)
    (J : F.imaginaryForms.jets) :
    P.sliceMap hA hb hC J + f (c, J) = (P + Q c).sliceMap hA hb hC J + f (c, 0) := by
  have hc (P : Perturbation F) : Continuous (P.sliceMap hA hb hC) :=
    (contDiff_two_sliceMap hA hC hb).continuous
  refine F.imaginaryForms.denseRange_smoothJet.induction_on J (isClosed_eq
    ((hc _).add (hfc.comp (by fun_prop))) ((hc _).add continuous_const)) fun w => ?_
  have hJ := MetricBundle.isJet_smoothJet w
  have h1 (P : Perturbation F) : Represents (P.sliceMap hA hb hC (F.imaginaryForms.smoothJet w))
      fun x => F.deformation A (fun y => toForm (w.1 y)) x +
        (1 / 2 : ℝ) • formBracket (toForm (w.1 x)) (toForm (w.1 x)) +
          (P.toFun (A + fun y => toForm (w.1 y)) x - P.toFun A x) := toForm_sliceMap hA hb hC hJ
  have h2 : (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A :=
    (congrArg (A + ·) (funext fun y => map_zero toForm)).trans (add_zero A)
  have h3 := represents_series hA hC hQ hr hf c (J := 0) .zero
  rw [h2] at h3
  refine ((h1 P).add (represents_series hA hC hQ hr hf c hJ)).eq
    (((h1 (P + Q c)).add h3).mono fun x hx => hx.trans ?_)
  simp only [Pi.add_apply, add_toFun]
  abel

end Series

/-- Bounded products. -/
private theorem exists_forall_mul_le {s B : ℕ → ℝ≥0} (hB : Summable fun i => s i * B i)
    {b : ℕ → ℝ≥0} (n : ℕ) (hb : ∀ i, n ≤ i → b i ≤ B i) : ∃ C, ∀ i, s i * b i ≤ C := by
  have h1 : Summable fun i => s i * b i := (NNReal.summable_nat_add_iff n).1
    (NNReal.summable_of_le (fun i => mul_le_mul' le_rfl (hb (i + n) le_add_self))
      ((NNReal.summable_nat_add_iff n).2 hB))
  exact ⟨∑' i, s i * b i, fun i => h1.le_tsum i fun _ _ => zero_le⟩

variable (R s) in
/-- The factors `s i` are so small that the following holds for the series of the terms `R i` with
coefficients `s i * c i`.  If no obstruction at a connection is orthogonal to all terms, then the
coefficients of the solutions nearby at which the linearised equation is not onto form a closed set
without interior. -/
structure IsGenericSeries : Prop where
  exists_isClosed {P : Perturbation F} {Q : lp (fun _ : ℕ => ℝ) 1 → Perturbation F}
    {A : M → FormSpace} {k C : ℝ≥0} {r : ℕ → F.imaginaryValues.jets} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) : P.IsSmoothTerm →
    (∀ x, F.forms.orderSize 1 A x ≤ k) → (∀ (c) {B : M → FormSpace} (x), F.IsConnection B →
      HasSum (fun i => c i • (s i : ℝ) • (R i).toFun B x) ((Q c).toFun B x)) →
    (∀ i, Represents (F.imaginaryValues.jetValue (r i)) ((R i).toFun A)) →
    (Summable fun i => s i * ‖r i‖₊) → (P.sliceDeriv hA hb hC 0).IsFredholm →
    (∀ p, (∀ J, ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0) →
      (∀ i, ⟪p, F.imaginaryValues.jetValue (r i)⟫ = 0) → p = 0) →
    ∃ f : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume,
      Continuous f ∧ (∀ (c) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4},
        F.imaginaryForms.IsJet J.1 w → Represents (f (c, J)) fun x =>
          F.deformation A (fun y => toForm (w y)) x +
            (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
              (P.toFun (A + fun y => toForm (w y)) x - P.toFun A x) +
                (Q c).toFun (A + fun y => toForm (w y)) x) ∧
      ∃ Z, IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ z in 𝓝 0, f z = 0 → z.1 ∉ Z →
        DenseRange ((P + Q z.1).sliceDeriv hA hb hC z.2)

/-- **Small factors.**  There are numbers for smooth terms such that the coefficients of the singular
solutions form small sets if the products of the factors and of these numbers are summable. -/
theorem exists_forall_isGenericSeries [T2Space M]
    (hR : ∀ i, (R i).HasSmoothBounds) {τ : M → ℝ} (hτ : IsSecondExhaustion T τ) {N N' : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hN' : F.imaginaryForms.forms.IsCurvatureBound N')
    {D : ℝ≥0} (hD : T.IsSobolevPiece univ D) : ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0,
      (∀ i, 0 < s i) → (Summable fun i => s i * B i) → IsGenericSeries R s := by
  choose K hK using fun i => (hR i).exists_variationJets
  refine ⟨fun i => (R i).majorant.bound + ∑ n ∈ Finset.range (i + 1),
    ∑ m ∈ Finset.range (n + 1), K i n m n,
    fun s hs0 hB => ⟨fun {P Q A k C r} hA hb hC hP hk hQ hr hrs hF hpr => ?_⟩⟩
  have hle (i n : ℕ) (h : n ≤ i) : ∑ m ∈ Finset.range (n + 1), K i n m n ≤
      (R i).majorant.bound + ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (n + 1), K i n m n :=
    (Finset.single_le_sum (f := fun n : ℕ => ∑ m ∈ Finset.range (n + 1), K i n m n)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans le_add_self
  have hsK (n m : ℕ) (h : m ≤ n) : ∃ C, ∀ i, s i * K i n m n ≤ C :=
    exists_forall_mul_le hB n fun i hi => (Finset.single_le_sum (f := fun m => K i n m n)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (hle i n hi)
  have hsR : Summable fun i => s i * (R i).majorant.bound :=
    NNReal.summable_of_le (fun i => mul_le_mul' le_rfl le_self_add) hB
  obtain ⟨g, hg, hgs⟩ := exists_contDiff_one_series (r := r) hA hC (by
    simpa only [mul_add] using hsR.add hrs)
  let f (z : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets) : Lp (ImaginaryForm 4) 2 T.volume :=
    P.sliceMap hA hb hC z.2 + g z
  have hf : ContDiff ℝ 1 f :=
    (((contDiff_two_sliceMap hA hC hb).of_le one_le_two).comp contDiff_snd).add hg
  refine ⟨f, hf.continuous, fun c J w hJ => Represents.add (toForm_sliceMap hA hb hC hJ)
    (represents_series hA hC hQ hr hgs c hJ), ?_⟩
  -- the equation on forms of class `L²_2`
  choose v hv hvs hvK using fun i => hK i A hA
  have hv0 (i : ℕ) : v i 0 = 0 := by
    have h1 : (R i).variation A (0 : F.imaginaryForms.testSections).1 = 0 := funext fun x => by
      have h2 : (A + fun y => toForm ((0 : F.imaginaryForms.testSections).1 y)) = A :=
        (congrArg (A + ·) (funext fun _ => map_zero toForm)).trans (add_zero A)
      rw [variation, h2, sub_self, map_zero, Pi.zero_apply]
    exact Subtype.ext ((h1 ▸ hv i 0).eq .zero)
  let n (m : ℕ) (R : ℝ≥0) : ℕ := max ⌈k⌉₊ (max m ⌈R⌉₊)
  have hk' (m : ℕ) (R : ℝ≥0) (x : M) : F.forms.orderSize 1 A x ≤ (n m R : ℝ≥0) :=
    (hk x).trans (ENNReal.coe_le_coe.2 ((Nat.le_ceil k).trans (Nat.cast_le.2 (le_max_left _ _))))
  have hn (m : ℕ) (R : ℝ≥0) : (R : ℝ) ≤ (n m R : ℝ≥0) :=
    NNReal.coe_le_coe.2 ((Nat.le_ceil R).trans
      (Nat.cast_le.2 ((le_max_right m _).trans (le_max_right _ _))))
  obtain ⟨G, hG, hGs⟩ := exists_contDiff_hasSum_smul F.imaginaryForms.denseRange_testJet hvs hv0
    (fun i => le_refl ‖r i‖) (fun i m R a b ha hb => hvK i (n m R) (hk' m R) m (n m R) a b
      (ha.trans (hn m R)) (hb.trans (hn m R))) ⟨_, fun i => hrs.le_tsum i fun _ _ => zero_le⟩
        fun m R => hsK (n m R) m ((le_max_left m _).trans (le_max_right _ _))
  have hGg (z : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.secondJets) :
      F.imaginaryValues.jetValue (G z) = g (z.1, F.imaginaryForms.toJet z.2) := by
    refine F.imaginaryForms.denseRange_testJet.induction_on (p := fun J =>
      F.imaginaryValues.jetValue (G (z.1, J)) = g (z.1, F.imaginaryForms.toJet J)) z.2
        (isClosed_eq (F.imaginaryValues.jetValue.continuous.comp (hG.continuous.comp (by fun_prop)))
          (hg.continuous.comp (by fun_prop))) fun a => ?_
    refine (F.imaginaryValues.jetValue.hasSum (hGs z.1 a)).unique ((hgs _ _).congr_fun fun i => ?_)
    simp only [map_smul, map_add]
    rw [add_comm ((R i).jetMap hA hC _)]
    congr 3
    refine Lp.ext ((hv i a).fst_ae_eq.trans ?_)
    filter_upwards [toForm_jetMap (P := R i) hA hC (J := F.imaginaryForms.toJet
      (F.imaginaryForms.testJet a)) (MetricBundle.isSecondJet_testJet a).fst] with x hx
    exact toForm.injective ((variation_eq hA a.2.1 x).trans hx.symm)
  obtain ⟨Φ, hΦ, hΦ'⟩ := hP.exists_contDiff_sliceMap hA hk hb hC hD
  -- the derivatives
  have hf' (z : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets) : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable one_ne_zero z).hasFDerivAt
  have hd (z : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets) :
      fderiv ℝ f z ∘L .inr ℝ _ _ = (P + Q z.1).sliceDeriv hA hb hC z.2 :=
    HasFDerivAt.unique (HasFDerivAt.comp (f := fun J => (z.1, J)) z.2 (hf' z)
      (hasFDerivAt_prodMk_right z.1 z.2)) (((hasFDerivAt_sliceMap hA hb hC z.2).add_const
        (g (z.1, 0))).congr_of_eventuallyEq (.of_forall fun J =>
          sliceMap_add_series hA hb hC hQ hr hgs hg.continuous z.1 J))
  have hg0 (J : F.imaginaryForms.jets) : g (0, J) = 0 := (hgs 0 J).unique (by simp [hasSum_zero])
  have hd0 : HasFDerivAt (fun J => f (0, J)) (P.sliceDeriv hA hb hC 0) 0 := by
    simpa only [f, hg0, add_zero] using hasFDerivAt_sliceMap (P := P) hA hb hC 0
  have hd1 : fderiv ℝ f 0 ∘L .inr ℝ _ _ = P.sliceDeriv hA hb hC 0 :=
    HasFDerivAt.unique (HasFDerivAt.comp (f := fun J => ((0 : lp (fun _ : ℕ => ℝ) 1), J)) 0
      (hf' 0) (hasFDerivAt_prodMk_right 0 0)) hd0
  have hd2 (i : ℕ) : fderiv ℝ f 0 (lp.single 1 i 1, 0) =
      (s i : ℝ) • F.imaginaryValues.jetValue (r i) := by
    have h1 (t : ℝ) : f (0 + t • (lp.single 1 i 1, 0)) =
        P.sliceMap hA hb hC 0 + t • (s i : ℝ) • F.imaginaryValues.jetValue (r i) := by
      rw [zero_add, Prod.smul_mk, smul_zero]
      refine congrArg (_ + ·) ((hgs _ 0).unique ?_)
      convert hasSum_single i fun j hj => ?_ using 1
      · simp [jetMap_zero]
      · simp [Pi.single_eq_of_ne hj]
    refine HasDerivAt.unique ((hf' 0).hasLineDerivAt (lp.single 1 i 1, 0)) ?_
    simp only [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((s i : ℝ) • F.imaginaryValues.jetValue (r i))).const_add (P.sliceMap hA hb hC 0)
  have hs : Surjective (fderiv ℝ f 0) := by
    rw [← ContinuousLinearMap.coprod_comp_inl_inr (fderiv ℝ f 0), hd1]
    refine hF.surjective_coprod fun p hp hpL => hpr p hp fun i => ?_
    have h1 := hpL (lp.single 1 i 1)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hd2, inner_smul_right] at h1
    exact (mul_eq_zero.1 h1).resolve_left (NNReal.coe_ne_zero.2 (hs0 i).ne')
  obtain ⟨Z, hZ, hZ', h1⟩ := (isRegularRestriction hτ hN hN' hA hk hb hC
    (hΦ.differentiable (by simp) 0) hΦ').exists_isClosed_of_hasFDerivAt hf
      ((hΦ.comp contDiff_snd).add hG) (fun z => by
        simp only [f, map_add, comp_apply, hΦ', hGg]) hd0 hF hs
  exact ⟨Z, hZ, hZ', by simpa only [hd] using h1⟩

end Perturbation

end FurtherProofs.Orbifold
