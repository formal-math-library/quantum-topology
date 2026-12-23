/-
The alternative of Fredholm for operators of Dirac type with exponential weights.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointFredholm

/-!
# The alternative of Fredholm with weights

Let an operator of Dirac type on a complete four-manifold be Fredholm for an exponential weight.
Then the equation `D a = w` has a smooth solution `a` which is square integrable for the weight if
`w` is orthogonal to the solutions `b` of the adjoint equation which are square integrable for the
opposite weight, and the index is the difference of the dimensions of the two spaces of smooth
solutions.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.solutions F γ φ`: the solutions.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isSmooth_of_orthogonal`: the equation with
  a right side.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.index_eq_finrank_sub_finrank`: the index.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {φ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {a : M → V} {w : M → W}

/-- The smooth solutions of `γ(∇a) = 0` whose products with the exponential of `-φ` are square
integrable. -/
def MetricBundle.solutions (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] W) (φ : M → ℝ) :
    Submodule ℝ (M → V) where
  carrier := {a | F.IsSmooth a ∧ (∀ x, ∑ i, γ i (F.deriv i a x) = 0) ∧
    MemLp (fun x => Real.exp (-φ x) • a x) 2 T.volume}
  add_mem' := fun {a b} ⟨ha, ha', haφ⟩ ⟨hb, hb', hbφ⟩ => by
    refine ⟨ha.add hb, fun x => ?_, ?_⟩
    · have h (i : Fin n) : F.deriv i (a + b) x = F.deriv i a x + F.deriv i b x :=
        MetricBundle.deriv_add (ha.isDiffAt x) (hb.isDiffAt x)
      simp only [h, map_add, Finset.sum_add_distrib, ha', hb', add_zero]
    · simp only [Pi.add_apply, smul_add]
      exact haφ.add hbφ
  zero_mem' := by
    refine ⟨MetricBundle.isSmooth_zero, fun x => ?_, by simp⟩
    have h (i : Fin n) : F.deriv i 0 x = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
    simp only [h, map_zero, Finset.sum_const_zero]
  smul_mem' := fun c a ⟨ha, ha', haφ⟩ => by
    refine ⟨ha.const_smul c, fun x => ?_, ?_⟩
    · have h (i : Fin n) : F.deriv i (c • a) x = c • F.deriv i a x :=
        MetricBundle.deriv_const_smul (ha.isDiffAt x) c
      simp only [h, map_smul, ← Finset.smul_sum, ha', smul_zero]
    · simp only [Pi.smul_apply, smul_comm _ c]
      exact haφ.const_smul c

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The derivative of the product with the exponential. -/
private theorem deriv_exp_smul (hφ : T.IsExponent φ) (ha : F.IsSmooth a) (x : M) (i : Fin n) :
    F.deriv i (fun x => Real.exp (-φ x) • a x) x +
      frameDeriv T.frame i φ x • Real.exp (-φ x) • a x = Real.exp (-φ x) • F.deriv i a x := by
  have h1 := hφ.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-φ x)) (φ x) := by
    simpa using (hasDerivAt_neg (φ x)).exp
  have h3 := PropertyP.frameDeriv_comp_real (e := T.frame) (i := i) h2.differentiableAt h1
  rw [h2.deriv] at h3
  have h4 : ContMDiff I 𝓘(ℝ) ∞ fun x => Real.exp (-φ x) :=
    Real.contDiff_exp.comp_contMDiff hφ.contMDiff.neg
  rw [MetricBundle.deriv_smul (F := F) (h4.mdifferentiableAt (x := x) (by simp)) (ha.isDiffAt x),
    h3]
  module

omit [FiniteDimensional ℝ W] in
/-- The operator with a weight, on the product with the exponential. -/
private theorem coeFn_diracOperator_exp (hφ : T.IsExponent φ) (ha : F.IsSmooth a) {K : F.jets}
    (hK : F.IsJet K.1 fun x => Real.exp (-φ x) • a x) :
    F.diracOperator γ (T.weightTerm γ hφ) K =ᵐ[T.volume]
      fun x => Real.exp (-φ x) • ∑ i, γ i (F.deriv i a x) := by
  rw [MetricBundle.diracOperator_eq_add]
  filter_upwards [hK.coeFn_diracOperator γ, T.coeFn_weightTerm γ hφ (F.jetValue K),
    Lp.coeFn_add (F.diracOperator γ 0 K) (T.weightTerm γ hφ (F.jetValue K)), hK.fst_ae_eq]
    with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h1, h2, show F.jetValue K x = _ from h4, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul, ← map_add, deriv_exp_smul hφ ha, map_smul]

/-- The covariant derivative is square integrable for the weight. -/
private theorem memLp_exp_smul_gradient (hφ : T.IsExponent φ) (ha : F.IsSmooth a) {K : F.jets}
    (hK : F.IsJet K.1 fun x => Real.exp (-φ x) • a x) :
    MemLp (fun x => Real.exp (-φ x) • F.gradient a x) 2 T.volume := by
  refine MemLp.of_eval_piLp fun i => ?_
  set δ : Fin n → V →L[ℝ] V := Pi.single i (ContinuousLinearMap.id ℝ V)
  refine (((Lp.memLp (F.jetGradient K)).eval_piLp i).add
    (Lp.memLp (T.weightTerm δ hφ (F.jetValue K)))).ae_eq ?_
  filter_upwards [hK.fst_ae_eq, hK.snd_ae_eq, T.coeFn_weightTerm δ hφ (F.jetValue K)]
    with x h1 h2 h3
  rw [Pi.add_apply, h3, show F.jetValue K x = _ from h1, show F.jetGradient K x = _ from h2,
    MetricBundle.gradient_apply, PiLp.smul_apply, MetricBundle.gradient_apply,
    ← deriv_exp_smul hφ ha, Finset.sum_eq_single i (fun j _ hj => by simp [δ, hj]) (by simp)]
  simp [δ]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- Sections of class `L²_1` which agree with a smooth section. -/
private theorem isJet_of_ae_eq {K : F.jets} (ha : F.IsSmooth a)
    (h : F.jetValue K =ᵐ[T.volume] a) : F.IsJet K.1 a :=
  ⟨ha, h, ((MetricBundle.isLocalJet_jet K).congr h (ae_eq_refl _)).ae_eq ha.isLocalJet⟩

namespace IsParallelSymbol

variable (hE : finrank ℝ E = 4) (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ) {τ : M → ℝ}
  (hτ : IsExhaustion T.frame τ) {N N' : ℝ} (hN : F.IsCurvatureBound N)
  (hN' : F'.IsCurvatureBound N') (hφ : T.IsExponent φ)

include hγ hγ' hτ hN in
/-- The product of a solution with the exponential is of class `L²_1`. -/
private theorem exists_isJet_of_mem_solutions (ha : a ∈ F.solutions γ φ) :
    ∃ K : F.jets, F.IsJet K.1 (fun x => Real.exp (-φ x) • a x) ∧
      F.diracOperator γ (T.weightTerm γ hφ) K = 0 := by
  obtain ⟨ha, ha0, haφ⟩ := ha
  have hb : F.IsSmooth fun x => Real.exp (-φ x) • a x :=
    ha.smul (Real.contDiff_exp.comp_contMDiff hφ.contMDiff.neg)
  have h1 : MemLp (fun x => ∑ i, γ i (F.deriv i (fun x => Real.exp (-φ x) • a x) x)) 2
      T.volume := by
    refine (Lp.memLp (T.weightTerm γ hφ haφ.toLp)).neg.ae_eq ?_
    filter_upwards [T.coeFn_weightTerm γ hφ haφ.toLp, haφ.coeFn_toLp] with x h1 h2
    rw [Pi.neg_apply, h1, h2, neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.smul_sum ..).symm.trans
      ((congrArg (Real.exp (-φ x) • ·) (ha0 x)).trans (smul_zero _)))
    rw [← map_smul, ← map_add, add_comm, deriv_exp_smul hφ ha, map_smul]
  obtain ⟨K, hK, -⟩ := (hγ.isWeakSolution hb).exists_jet hγ hγ' hτ hN haφ h1
  have hK' := isJet_of_ae_eq hb (hK ▸ haφ.coeFn_toLp)
  refine ⟨K, hK', Lp.ext ?_⟩
  filter_upwards [coeFn_diracOperator_exp (γ := γ) hφ ha hK', Lp.coeFn_zero W 2 T.volume]
    with x h1 h2
  rw [h1, h2, ha0, smul_zero, Pi.zero_apply]

include hE hγ hγ' in
/-- Solutions of class `L²_1` of the equation with a weight and a smooth right side. -/
private theorem exists_isSmooth_of_diracOperator {K : F.jets} (hw : F'.IsSmooth w)
    (hK : F.diracOperator γ (T.weightTerm γ hφ) K =ᵐ[T.volume] fun x => Real.exp (-φ x) • w x) :
    ∃ a, F.IsSmooth a ∧ (∀ x, ∑ i, γ i (F.deriv i a x) = w x) ∧
      F.IsJet K.1 fun x => Real.exp (-φ x) • a x := by
  have h0 (x : M) (v : W) : Real.exp (φ x) • Real.exp (-φ x) • v = v := by
    rw [Real.exp_neg, smul_inv_smul₀ (Real.exp_ne_zero _)]
  have hd (x : M) (i : Fin n) : frameDeriv T.frame i (fun x => Real.exp (φ x)) x =
      Real.exp (φ x) * frameDeriv T.frame i φ x := by
    rw [PropertyP.frameDeriv_comp_real (p := Real.exp) Real.differentiable_exp.differentiableAt
      (hφ.contMDiff.mdifferentiableAt (by simp)), Real.deriv_exp]
  obtain ⟨a, ha, hfa⟩ := ((MetricBundle.isLocalJet_jet K).smul
    (Real.contDiff_exp.comp_contMDiff hφ.contMDiff)).exists_isSmooth hE hγ hγ' (Z := 0)
      (fun x u _ => MetricBundle.isSmooth_zero.isSmoothAt x) (q := 0)
      ⟨fun _ _ _ => map_zero _, fun _ _ _ _ => by simp⟩ (κ := w) (by
        rw [MetricBundle.diracOperator_eq_add] at hK
        filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := γ) K,
          T.coeFn_weightTerm γ hφ (F.jetValue K), Lp.coeFn_add (F.diracOperator γ 0 K)
            (T.weightTerm γ hφ (F.jetValue K)), hK] with x h1 h2 h3 h4
        refine (add_zero _).trans ((add_zero _).trans ?_)
        rw [← h0 x (w x), ← h4, h3, Pi.add_apply, h1, h2, ← Finset.sum_add_distrib,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => (congrArg (γ i) (congrArg
          (· • F.jetValue K x + Real.exp (φ x) • F.jetGradient K x i) (hd x i))).trans ?_
        rw [map_add, map_smul, map_smul, mul_smul, smul_add, add_comm]) fun m _ => hw.memLoc _
  have hb : F.IsSmooth fun x => Real.exp (-φ x) • a x :=
    ha.smul (Real.contDiff_exp.comp_contMDiff hφ.contMDiff.neg)
  have hKb : F.IsJet K.1 fun x => Real.exp (-φ x) • a x := isJet_of_ae_eq hb <| by
    filter_upwards [hfa] with x hx
    rw [← hx, Real.exp_neg, Function.comp_apply, inv_smul_smul₀ (Real.exp_ne_zero _)]
  refine ⟨a, ha, fun x => ?_, hKb⟩
  have h7 := (isParallelSymbol_iff.1 hγ).isSmooth (MetricBundle.isSmooth_gradient ha)
  refine (symbolMap_apply γ _).symm.trans (MetricBundle.eqOn_of_ae_eq (F := F') isOpen_univ
    (fun x _ => h7.isSmoothAt x) (fun x _ => hw.isSmoothAt x) ?_ (mem_univ x))
  filter_upwards [hK, coeFn_diracOperator_exp (γ := γ) hφ ha hKb] with x h1 h2 _
  rw [← h0 x (w x), ← h1, h2, h0]
  exact symbolMap_apply γ _

include hE hγ hγ' in
/-- The kernel of the operator with a weight. -/
private theorem exists_isSmooth_of_diracOperator_eq_zero {K : F.jets}
    (hK : F.diracOperator γ (T.weightTerm γ hφ) K = 0) : ∃ a, F.IsSmooth a ∧
      (∀ x, ∑ i, γ i (F.deriv i a x) = 0) ∧ F.IsJet K.1 fun x => Real.exp (-φ x) • a x :=
  hγ.exists_isSmooth_of_diracOperator hE hγ' hφ (w := 0) MetricBundle.isSmooth_zero (by
    rw [hK]
    filter_upwards [Lp.coeFn_zero W 2 T.volume] with x hx
    rw [hx, Pi.zero_apply, smul_zero])

include hγ hγ' hτ hN hφ in
/-- The derivatives of a solution are square integrable for the weight, too. -/
theorem memLp_gradient_of_mem_solutions (ha : a ∈ F.solutions γ φ) :
    MemLp (fun x => Real.exp (-φ x) • F.gradient a x) 2 T.volume := by
  obtain ⟨K, hK, -⟩ := hγ.exists_isJet_of_mem_solutions hγ' hτ hN hφ ha
  exact memLp_exp_smul_gradient hφ ha.1 hK

include hE hγ hγ' hτ hN in
/-- The solutions are the kernel of the operator with the weight. -/
private theorem nonempty_equiv_ker :
    Nonempty (F.solutions γ φ ≃ₗ[ℝ] (F.diracOperator γ (T.weightTerm γ hφ)).ker) := by
  choose K hK hK0 using fun a : F.solutions γ φ =>
    hγ.exists_isJet_of_mem_solutions hγ' hτ hN hφ a.2
  let L : F.solutions γ φ →ₗ[ℝ] (F.diracOperator γ (T.weightTerm γ hφ)).ker :=
    { toFun a := ⟨K a, hK0 a⟩
      map_add' a b := Subtype.ext (Subtype.ext ((hK (a + b)).eq (by
        simpa [smul_add] using (hK a).add (hK b))))
      map_smul' c a := Subtype.ext (Subtype.ext ((hK (c • a)).eq (by
        simpa [smul_comm c] using (hK a).smul c))) }
  refine ⟨.ofBijective L ⟨fun a b hab => Subtype.ext (funext fun x => ?_), fun J => ?_⟩⟩
  · have h1 : K a = K b := congrArg Subtype.val hab
    have h2 := (hK a).section_eq (h1 ▸ hK b)
    exact smul_right_injective V (Real.exp_ne_zero (-φ x)) (congrFun h2 x)
  · obtain ⟨a, ha, ha0, hJ⟩ := hγ.exists_isSmooth_of_diracOperator_eq_zero hE hγ' hφ J.2
    exact ⟨⟨a, ha, ha0, (Lp.memLp (F.jetValue J)).ae_eq hJ.fst_ae_eq⟩,
      Subtype.ext (Subtype.ext ((hK _).eq hJ))⟩

variable (hL : IsFredholm (F.diracOperator γ (T.weightTerm γ hφ)))
include hγ hγ' hτ hN' hL

/-- **The adjoint operator** with the opposite weight is Fredholm, too. -/
theorem isFredholm_adjoint (hφ' : T.IsExponent fun x => -φ x) :
    IsFredholm (F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i))
      (T.weightTerm (fun i => -ContinuousLinearMap.adjoint (γ i)) hφ')) := by
  rw [← F'.formalAdjoint_weightTerm hφ γ hφ']
  exact ((hγ.isAdjointPair hγ' hτ hN' _).isFredholm_adjoint hL).1

include hE

/-- **The equation with a right side** has a solution which is square integrable for the weight if
the right side is orthogonal to the solutions of the adjoint equation for the opposite weight. -/
theorem exists_isSmooth_of_orthogonal (hw : F'.IsSmooth w)
    (hwφ : MemLp (fun x => Real.exp (-φ x) • w x) 2 T.volume)
    (h0 : ∀ b ∈ F'.solutions (fun i => -ContinuousLinearMap.adjoint (γ i)) (fun x => -φ x),
      ∫ x, ⟪w x, b x⟫ ∂T.volume = 0) :
    ∃ a, F.IsSmooth a ∧ (∀ x, ∑ i, γ i (F.deriv i a x) = w x) ∧
      MemLp (fun x => Real.exp (-φ x) • a x) 2 T.volume ∧
      MemLp (fun x => Real.exp (-φ x) • F.gradient a x) 2 T.volume := by
  have hφ' : T.IsExponent fun x => -φ x := by simpa using hφ.const_mul (-1)
  obtain ⟨K, hK⟩ : hwφ.toLp ∈ (F.diracOperator γ (T.weightTerm γ hφ)).range := by
    have := hL.isClosed_range.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal (F.diracOperator γ (T.weightTerm γ hφ)).range,
      (hγ.isAdjointPair hγ' hτ hN' _).orthogonal_range, Submodule.mem_orthogonal]
    rintro _ ⟨J, hJ, rfl⟩
    rw [F'.formalAdjoint_weightTerm hφ γ hφ'] at hJ
    obtain ⟨b, hb, hb0, hJb⟩ :=
      hγ.adjoint.exists_isSmooth_of_diracOperator_eq_zero hE hγ'.adjoint hφ' hJ
    refine (L2.inner_def (F'.jetValue J) _).trans ((integral_congr_ae ?_).trans
      (h0 b ⟨hb, hb0, (Lp.memLp (F'.jetValue J)).ae_eq hJb.fst_ae_eq⟩))
    filter_upwards [hJb.fst_ae_eq, hwφ.coeFn_toLp] with x h1 h2
    rw [h2, show F'.jetValue J x = _ from h1, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← Real.exp_add, neg_neg, add_neg_cancel, Real.exp_zero, one_mul, real_inner_comm]
  obtain ⟨a, ha, haw, hKa⟩ :=
    hγ.exists_isSmooth_of_diracOperator hE hγ' hφ hw (hK ▸ hwφ.coeFn_toLp)
  exact ⟨a, ha, haw, (Lp.memLp (F.jetValue K)).ae_eq hKa.fst_ae_eq,
    memLp_exp_smul_gradient hφ ha hKa⟩

include hN in
/-- **The index** of an operator with a weight is the difference of the dimensions of the spaces of
smooth solutions. -/
theorem index_eq_finrank_sub_finrank : FiniteDimensional ℝ (F.solutions γ φ) ∧
    FiniteDimensional ℝ
      (F'.solutions (fun i => -ContinuousLinearMap.adjoint (γ i)) fun x => -φ x) ∧
    (F.diracOperator γ (T.weightTerm γ hφ)).toLinearMap.index = (finrank ℝ (F.solutions γ φ) : ℤ) -
      finrank ℝ (F'.solutions (fun i => -ContinuousLinearMap.adjoint (γ i)) fun x => -φ x) := by
  have hφ' : T.IsExponent fun x => -φ x := by simpa using hφ.const_mul (-1)
  obtain ⟨h1, h2⟩ := (hγ.isAdjointPair hγ' hτ hN' _).isFredholm_adjoint hL
  rw [F'.formalAdjoint_weightTerm hφ γ hφ'] at h1 h2
  obtain ⟨e⟩ := hγ.nonempty_equiv_ker hE hγ' hτ hN hφ
  obtain ⟨e'⟩ := hγ.adjoint.nonempty_equiv_ker hE hγ'.adjoint hτ hN' hφ'
  have := hL.finite_ker
  have := h1.finite_ker
  exact ⟨e.symm.finiteDimensional, e'.symm.finiteDimensional,
    by rw [h2, e.finrank_eq, e'.finrank_eq]⟩

end IsParallelSymbol

end FurtherProofs.InstantonKnot
