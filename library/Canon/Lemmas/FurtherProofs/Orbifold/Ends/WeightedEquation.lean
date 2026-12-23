/-
The linearised equation over four-orbifolds with cylindrical ends and with weights.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Exponents
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise

/-!
# The linearised equation with weights

Over a four-orbifold with cylindrical ends let a connection tend exponentially to non-degenerate
connections of the slices.  On the one-forms whose products with `exp φ` are of class `L²_1` the
linearised equation of anti-self-duality is the sum of its operator on the forms of class `L²_1` and
a term of order zero.  For a small weight it has the same index, and it is onto with the weight
exactly if it is onto without it.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.weightedDeriv`: the operator.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.toForm_weightedDeriv`: products with `exp φ`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isFredholm_weightedDeriv`: **small
  weights.**
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Filter Set MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart imaginarySymbol
  norm_imaginaryPart_le toForm toForm_imaginaryPart toForm_imaginarySymbol valueSymbol)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

/-- **Small changes of a Fredholm operator** which do not make the kernel smaller do not change
whether it is onto. -/
private theorem eventually_surjective_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (hL : L.IsFredholm) : ∀ᶠ L' : X →L[ℝ] Y in 𝓝 L, L'.IsFredholm ∧
      L'.toLinearMap.index = L.toLinearMap.index ∧ (finrank ℝ L.ker ≤ finrank ℝ L'.ker →
        (Function.Surjective L' ↔ Function.Surjective L)) := by
  have h0 : ∀ᶠ L' : X →L[ℝ] Y in 𝓝 L, Function.Surjective L → Function.Surjective L' := by
    by_cases h : Function.Surjective L
    · have := hL.finite_ker
      filter_upwards [FloerAnalysis.eventually_surjective_of_closedComplemented h
        (Submodule.ClosedComplemented.of_finiteDimensional _)] with L' h' _ using h'
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [FloerAnalysis.eventually_isFredholm_index_eq hL, h0] with L' ⟨h1, h2⟩ h3
  refine ⟨h1, h2, fun h4 => ⟨fun h => ?_, h3⟩⟩
  have := hL.finite_coker
  have h5 : finrank ℝ (Y ⧸ L'.range) = 0 := by
    rw [LinearMap.range_eq_top.2 h]
    exact finrank_zero_of_subsingleton
  simp only [LinearMap.index] at h2
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1
    (show finrank ℝ (Y ⧸ L.range) = 0 by omega)))

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {φ : M → ℝ}

/-- The exponential of an exponent. -/
private theorem isSmoothFunction_exp (hφ : T.IsExponent φ) :
    IsSmoothFunction I fun x => Real.exp (φ x) :=
  Real.contDiff_exp.comp_contMDiff hφ.contMDiff

private theorem frameDeriv_exp (hφ : T.IsExponent φ) (x : M) (i : Fin 4) :
    T.frameDeriv i (fun x => Real.exp (φ x)) x = Real.exp (φ x) * T.frameDeriv i φ x := by
  rw [T.frameDeriv_fun_comp hφ.contMDiff Real.differentiable_exp.differentiableAt, Real.deriv_exp]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [I.Boundaryless] {P : Perturbation F} {A : M → FormSpace} (hA : F.IsConnection A)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)

variable (P) in
/-- **The linearised equation** on the products with `exp φ`. -/
def weightedDeriv (hφ : T.IsExponent φ) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  P.sliceDeriv hA hb hC 0 - T.weightTerm imaginarySymbol hφ ∘L F.imaginaryForms.jetValue

/-- **The equation at a product** with `exp φ`. -/
theorem toForm_weightedDeriv (hφ : T.IsExponent φ) {w : M → FormSpace} (hw : F.IsConnection w)
    (hP : P.deriv A (fun x => Real.exp (φ x) • w x) = fun x => Real.exp (φ x) • P.deriv A w x)
    {K : F.imaginaryForms.jets}
    (hK : F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (Real.exp (φ x) • w x)) :
    ∀ᵐ x ∂T.volume, toForm (weightedDeriv P hA hb hC hφ K x) =
      Real.exp (φ x) • (F.deformation A w x + P.deriv A w x) := by
  have h0 (x : M) : toForm (imaginaryPart (Real.exp (φ x) • w x)) = Real.exp (φ x) • w x := by
    rw [map_smul, map_smul, toForm_imaginaryPart (hw.2 x)]
  have h1 := P.toForm_sliceDeriv hA hb hC hK
  simp only [h0, hP] at h1
  filter_upwards [h1, T.coeFn_weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K),
    hK.fst_ae_eq, Lp.coeFn_sub (P.sliceDeriv hA hb hC 0 K)
      (T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K))] with x h1 h2 h3 h4
  have h3 : F.imaginaryForms.jetValue K x = imaginaryPart (Real.exp (φ x) • w x) := h3
  refine (congrArg toForm h4).trans ?_
  rw [Pi.sub_apply, map_sub, h1, h2, h3, map_sum,
    deformation_smul A (isSmoothFunction_exp hφ) (hw.1.isDiffAt x)]
  have h5 (i : Fin 4) : toForm (T.frameDeriv i φ x • imaginarySymbol i
      (imaginaryPart (Real.exp (φ x) • w x))) =
        T.frameDeriv i (fun x => Real.exp (φ x)) x • valueSymbol ℍ[ℝ] i (w x) := by
    rw [map_smul, toForm_imaginarySymbol, h0, map_smul, smul_smul, frameDeriv_exp hφ, mul_comm]
  simp only [h5, smul_add]
  abel

omit [T2Space M] [I.Boundaryless] in
/-- The operator with a small weight is near the operator without a weight. -/
private theorem norm_weightedDeriv_sub_le (hφ : T.IsExponent φ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ x i, |T.frameDeriv i φ x| ≤ r) :
    ‖weightedDeriv P hA hb hC hφ - P.sliceDeriv hA hb hC 0‖ ≤
      r * ∑ i, ‖(imaginarySymbol i : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ := by
  have h1 (x : M) : ‖T.symbolAt imaginarySymbol φ x‖ ≤
      r * ∑ i, ‖(imaginarySymbol i : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hr x i) (norm_nonneg _)
  have h2 : ‖T.weightTerm imaginarySymbol hφ‖ ≤
      r * ∑ i, ‖(imaginarySymbol i : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
      norm_fieldMulL_apply_le (hφ.memLp_symbolAt imaginarySymbol) f (.of_forall fun x _ => h1 x)
  rw [weightedDeriv, sub_sub_cancel_left]
  refine (norm_neg (T.weightTerm imaginarySymbol hφ ∘L F.imaginaryForms.jetValue)).trans_le
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun K => ?_)
  exact (T.weightTerm imaginarySymbol hφ).le_of_opNorm_le_of_le h2
    (MetricBundle.norm_jetValue_le K)

variable [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Products of a form which decays with a weight which grows less are of class `L²_1`. -/
private theorem exists_isJet_exp (hφ : T.IsExponent φ) {w : M → FormSpace} (hw : F.IsConnection w)
    {δ r c : ℝ} (hr : r < δ) {D : ℝ≥0}
    (hwD : ∀ x, F.forms.orderSize 1 w x ≤ D * ENNReal.ofReal (Real.exp (-δ * W.time x)))
    (hc : ∀ x, φ x ≤ c + r * W.time x) :
    ∃ K : F.imaginaryForms.jets,
      F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (Real.exp (φ x) • w x) := by
  obtain ⟨B, hB⟩ := hφ.exists_bound
  have hz : F.IsConnection fun x => Real.exp (φ x) • w x :=
    ⟨hw.1.smul (isSmoothFunction_exp hφ), fun x i => by simp [hw.2 x i]⟩
  have h1 (x : M) : F.forms.orderSize 1 (fun x => Real.exp (φ x) • w x) x ≤
      (1 + ‖√(4 : ℕ) * B‖ₑ) * (‖Real.exp (φ x)‖ₑ * F.forms.orderSize 1 w x) := by
    have h2 : ‖T.tensorDeriv FormSpace (fun x => Real.exp (φ x)) x‖ₑ ≤
        ‖√(4 : ℕ) * B‖ₑ * ‖Real.exp (φ x)‖ₑ := by
      rw [← enorm_mul, enorm_le_iff_norm_le, mul_assoc, norm_mul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine T.norm_tensorDeriv_le (norm_nonneg _) fun i => ?_
      rw [frameDeriv_exp hφ, mul_comm, norm_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hB x i).trans (le_abs_self B)) (abs_nonneg _)
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_succ, MetricBundle.orderSize_zero,
      MetricBundle.orderSize_zero, MetricBundle.gradient_smul
        ((isSmoothFunction_exp hφ).isDiffFunctionAt _) (hw.1.isDiffAt x), enorm_smul]
    refine (add_le_add_right ((enorm_add_le _ _).trans (add_le_add (enorm_smul _ _).le
      ((ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left h2 _)))) _).trans
        (le_self_add.trans_eq
          (b := _ + ‖√(4 : ℕ) * B‖ₑ * (‖Real.exp (φ x)‖ₑ * ‖F.forms.gradient w x‖ₑ)) ?_)
    ring
  refine (exists_isJet_of_exp (W := W) hz.isSmooth_imaginaryPart (sub_pos.2 hr)
    (C := (1 + ‖√(4 : ℕ) * B‖₊) * (Real.exp c).toNNReal * D) fun x =>
      ((isParallel_imaginaryPart (F := F)).orderSize_le norm_imaginaryPart_le 1 hz.1
        x).trans ((h1 x).trans ?_)).2
  have h2 : ‖Real.exp (φ x)‖ₑ ≤
      (Real.exp c).toNNReal * ENNReal.ofReal (Real.exp (r * W.time x)) := by
    rw [Real.enorm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal, ← ENNReal.ofReal_mul
      (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hc x))
  refine (mul_le_mul_right (mul_le_mul' h2 (hwD x)) _).trans_eq ?_
  rw [show -(δ - r) * W.time x = r * W.time x + -δ * W.time x by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_add]
  simp only [enorm_eq_nnnorm, ENNReal.coe_one]
  ring

variable {R : ℝ} {A₁ : M → FormSpace} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (hB : ∀ k, (N k).term.IsCritical (B k)) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hd : A - A₁ ∈ W.decayingForms)
include hN hP hB hA₁ hA₁B hd

/-- **Small weights** do not change the index of the linearised equation, nor whether it is onto. -/
theorem exists_isFredholm_weightedDeriv : ∃ r > 0, ∀ φ (hφ : W.IsExponent r φ),
    (∀ w, F.IsConnection w → P.deriv A (fun x => Real.exp (φ x) • w x) =
      fun x => Real.exp (φ x) • P.deriv A w x) →
    (weightedDeriv P hA hb hC hφ.toIsExponent).IsFredholm ∧
      (weightedDeriv P hA hb hC hφ.toIsExponent).toLinearMap.index =
        (P.sliceDeriv hA hb hC 0).toLinearMap.index ∧
      (Function.Surjective (weightedDeriv P hA hb hC hφ.toIsExponent) ↔
        Function.Surjective (P.sliceDeriv hA hb hC 0)) := by
  have hL := isFredholm_of_mem_decayingForms hN hP hB hA₁ hA₁B hA hd hb hC
  have := hL.finite_ker
  let b := finBasis ℝ (P.sliceDeriv hA hb hC 0).ker
  have h0 (i) : P.sliceDeriv hA hb hC 0 (b i) = W.valueClass 0 := (b i).2.trans (map_zero _).symm
  choose w hw using fun i => exists_formJet_eq hN hP hB hA₁ hA₁B hA hd hb hC (h0 i)
  choose δ hδ hwδ using fun i => (w i).2.2
  choose D hD using fun i => hwδ i 1
  obtain ⟨r₀, hr₀, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_surjective_iff hL)
  obtain ⟨r, ⟨h2, h3⟩, hr⟩ : ∃ r : ℝ, (r * ∑ i,
      ‖(imaginarySymbol i : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)‖ < r₀ ∧ ∀ i, r < δ i) ∧ 0 < r :=
    (((((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).eventually_lt_const
      hr₀).and (eventually_all.2 fun i => eventually_lt_nhds (hδ i))).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  refine ⟨r, hr, fun φ hφ hPφ => ?_⟩
  obtain ⟨c, hc⟩ := hφ.exists_le
  obtain ⟨h4, h5, h6⟩ := h1 ((dist_eq_norm _ _).trans_lt ((norm_weightedDeriv_sub_le (P := P) hA hb
    hC hφ.toIsExponent hr.le hφ.abs_frameDeriv_le).trans_lt h2))
  refine ⟨h4, h5, h6 ?_⟩
  choose K hK using fun i => exists_isJet_exp hφ.toIsExponent (w i).2.1 (h3 i) (hD i) hc
  have hK0 (i) : weightedDeriv P hA hb hC hφ.toIsExponent (K i) = 0 := by
    have h7 := (equation_iff hA hb hC (w i).2.1 (W.isJet_formJet (w i)) 0).2
      ((congrArg _ (hw i)).trans (h0 i))
    refine Lp.ext ?_
    filter_upwards [toForm_weightedDeriv hA hb hC hφ.toIsExponent (w i).2.1 (hPφ _ (w i).2.1)
      (hK i), Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h8 h9
    rw [show F.deformation A (w i).1 x + P.deriv A (w i).1 x = 0 from congrFun h7 x,
      smul_zero] at h8
    exact (toForm.injective (h8.trans (map_zero _).symm)).trans h9.symm
  have hw1 : LinearIndependent ℝ w := .of_comp W.formJet (by
    rw [show W.formJet ∘ w = Submodule.subtype _ ∘ b from funext hw]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _))
  have hK1 : LinearIndependent ℝ fun i =>
      (⟨K i, hK0 i⟩ : (weightedDeriv P hA hb hC hφ.toIsExponent).ker) := by
    refine .of_comp (Submodule.subtype _) (Fintype.linearIndependent_iff.2 fun a ha =>
      Fintype.linearIndependent_iff.1 hw1 a (Subtype.ext (funext fun x => ?_)))
    let s (i) : F.imaginaryForms.smoothSections := ⟨_, K i, hK i⟩
    have hs (i) : F.imaginaryForms.smoothJet (s i) = K i :=
      Subtype.ext ((MetricBundle.isJet_smoothJet (s i)).eq (hK i))
    have h7 := MetricBundle.isJet_smoothJet (∑ i, a i • s i)
    have h8 : F.imaginaryForms.smoothJet (∑ i, a i • s i) = 0 := by
      simp only [map_sum, map_smul, hs]
      exact ha
    rw [h8] at h7
    have h9 := MetricBundle.eqOn_of_ae_eq (f := (∑ i, a i • s i).1) (g := 0) isOpen_univ
      (fun x _ => h7.isSmooth.isSmoothAt x)
      (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)
    · have h10 : toForm ((∑ i, a i • s i).1 x) = Real.exp (φ x) • (∑ i, a i • w i).1 x := by
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul,
          Pi.smul_apply, map_sum, map_smul, Finset.smul_sum, s, smul_comm (a _),
          toForm_imaginaryPart ((w _).2.1.2 x)]
      rw [h9, Pi.zero_apply, map_zero, eq_comm, smul_eq_zero_iff_right (Real.exp_pos _).ne'] at h10
      exact h10
    · filter_upwards [h7.fst_ae_eq, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h8 h9 _
      exact h8.symm.trans h9
  have := h4.finite_ker
  exact (finrank_eq_card_basis b).trans_le hK1.fintype_card_le_finrank

end FurtherProofs.Orbifold.QuaternionBundle.Ends
