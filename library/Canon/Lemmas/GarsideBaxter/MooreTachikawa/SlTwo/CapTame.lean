/-
The cap for `SL₂` is tame.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Cap
import Canon.Lemmas.InvariantTheory.Comodule.Integral

/-!
# Tameness of the cap

The fibres of the moment map of `SL₂` times the slice are the translates of the centralisers of
the slice points, the groups of matrices `!![a, b; t b, a]` of determinant one, and a tangent
vector killing all comoments is tangent to them.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.toForm_eq_zero_of_centraliser`: the centraliser is reduced
  along its tangent line.
* `GarsideBaxter.MooreTachikawa.SlTwo.IsCapCoordinates.isTame`: the cap is tame.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup Polynomial WithConv
open SlTwo (Lie mat mat_eta mat_one_one mat_lie mat_e mat_h mat_f mat_injective tangentE tangentH
  tangentF smooth_functions)
open HopfAlgebra.SpecialLinearFunctions (entry)

namespace GarsideBaxter.MooreTachikawa.SlTwo

/-- A function vanishing on the centraliser of a slice point is killed by its tangent line. -/
theorem toForm_eq_zero_of_centraliser {t : ℂ} {ζ : Lie} (hζ : mat ζ = !![0, 1; t, 0])
    {q : (specialLinear 2).functions}
    (hq : ∀ h : (specialLinear 2).Point, h.mapMatrix (SpecialLinearFunctions.generic ℂ 2) =
      !![h (entry ℂ 2 0 0), h (entry ℂ 2 0 1); t * h (entry ℂ 2 0 1), h (entry ℂ 2 0 0)] →
        h q = 0) :
    PointDerivation.toForm ℂ (specialLinear 2).functions ζ q = 0 := by
  let ζ' : PointDerivation ℂ (SpecialLinearFunctions ℂ 2) := ζ
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ q
  let χ : MvPolynomial (Fin 2 × Fin 2) ℂ →ₐ[ℂ] ℂ :=
    (SpecialLinearFunctions.counitAlg ℂ 2).comp (SpecialLinearFunctions.mk ℂ 2)
  let v : MvPolynomial (Fin 2 × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ 2) ζ' ∘ₗ
      (SpecialLinearFunctions.mk ℂ 2).toLinearMap
  have hv : IsTangentAt χ v := fun a b ↦ by
    simp only [v, χ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_mul,
      PointDerivation.toForm_mul]
    rfl
  let x : Fin 2 × Fin 2 → ℂ := fun u ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) u.1 u.2
  let y : Fin 2 × Fin 2 → ℂ := fun u ↦ (!![0, 1; t, 0] : Matrix (Fin 2) (Fin 2) ℂ) u.1 u.2
  have hχ : χ = MvPolynomial.aeval x := MvPolynomial.algHom_ext fun u ↦ by
    rw [MvPolynomial.aeval_X]
    exact SpecialLinearFunctions.counitAlg_entry ℂ 2 u.1 u.2
  have hy : ∀ u, v (MvPolynomial.X u) = y u := fun u ↦ congrFun (congrFun hζ u.1) u.2
  change v P = 0
  rw [hv.eq_sum_mul_pderiv]
  simp only [hy, hχ, MvPolynomial.aeval_eq_eval]
  refine sum_mul_pderiv_eq_zero_of_conic (τ := t) fun c s hc ↦ ?_
  have hd : (!![c, s; t * s, c] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination hc
  let L : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ :=
    SpecialLinearFunctions.lift !![c, s; t * s, c] hd
  have hL : L.comp (SpecialLinearFunctions.mk ℂ 2) = MvPolynomial.aeval (c • x + s • y) :=
    MvPolynomial.algHom_ext fun u ↦ by
      rw [MvPolynomial.aeval_X]
      refine (SpecialLinearFunctions.lift_entry _ hd u.1 u.2).trans ?_
      obtain ⟨i, j⟩ := u
      fin_cases i <;> fin_cases j <;> simp [x, y, mul_comm]
  rw [← MvPolynomial.aeval_eq_eval, ← hL]
  refine hq L (Matrix.ext fun i j ↦ ?_)
  change L (entry ℂ 2 i j) = !![L (entry ℂ 2 0 0), L (entry ℂ 2 0 1);
    t * L (entry ℂ 2 0 1), L (entry ℂ 2 0 0)] i j
  fin_cases i <;> fin_cases j <;> simp [L, SpecialLinearFunctions.lift_entry]

/-- The centraliser of a slice point fixes its values. -/
theorem capForm_adjoint_of_centraliser {t : ℂ} {h : (specialLinear 2).Point}
    (hh : h.mapMatrix (SpecialLinearFunctions.generic ℂ 2) =
      !![h (entry ℂ 2 0 0), h (entry ℂ 2 0 1); t * h (entry ℂ 2 0 1), h (entry ℂ 2 0 0)])
    (ξ : Lie) : capForm t (PointDerivation.adjoint h ξ) = capForm t ξ := by
  have hdet := (AlgHom.map_det h _).trans (congrArg Matrix.det hh)
  replace hdet :=
    ((congrArg h (SpecialLinearFunctions.det_generic ℂ 2)).trans (map_one h)).symm.trans hdet
  rw [Matrix.det_fin_two_of] at hdet
  rw [capForm_apply, capForm_apply,
    show mat (PointDerivation.adjoint h ξ) = _ from
      (SpecialLinearFunctions.tangentMatrix_adjoint_point h ξ).trans
        (congrArg (fun M ↦ M * mat ξ * M.adjugate) hh), Matrix.adjugate_fin_two_of]
  conv_lhs => rw [mat_eta ξ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(mat ξ 1 0 + t * mat ξ 0 1) * hdet

/-- The cap is tame. -/
theorem IsCapCoordinates.isTame {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
    {ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions} (hZ : IsCapCoordinates Z ε) :
    IsTame Z := by
  have := smooth_functions
  let a := Z.action ()
  -- it suffices to treat the points over the unit
  suffices key : ∀ t (χ : Z.carrier →ₐ[ℂ] ℂ) (v : Z.carrier →ₗ[ℂ] ℂ),
      (∀ f, χ (ε.symm (C f)) = Coalgebra.counit f) → χ (ε.symm X) = t → IsTangentAt χ v →
      (∀ ξ, v (a.comoment ξ) = 0) → ∀ f, (∀ χ' : Z.carrier →ₐ[ℂ] ℂ,
        (∀ ξ, χ' (a.comoment ξ) = χ (a.comoment ξ)) → χ' f = 0) → v f = 0 by
    intro χ v hv hcom f hf
    let g : (specialLinear 2).Point := (χ.comp ε.symm.toAlgHom).comp Polynomial.CAlgHom
    have hbase : ∀ f, χ (a.act g (ε.symm (C f))) = Coalgebra.counit f := fun f ↦ by
      rw [← ε.symm_apply_apply (a.act g _), hZ.act_base,
        show χ (ε.symm (C (leftShift (pointInv g) f))) = g (leftShift (pointInv g) f) from rfl,
        apply_leftShift, toConv_pointInv, inv_mul_cancel]
      rfl
    have h := key (χ (ε.symm X)) (χ.comp (a.act g)) (v ∘ₗ (a.act g).toLinearMap) hbase
      (congrArg χ (hZ.act_param g)) (fun x y ↦ ?_) (fun ξ ↦ ?_) (a.act (pointInv g) f)
      (fun χ' hχ' ↦ hf (χ'.comp (a.act (pointInv g))) fun _ ξ ↦ ?_)
    · simpa [a.act_act_pointInv] using h
    · simpa using hv (a.act g x) (a.act g y)
    · simpa [a.act_comoment_adjoint] using hcom () (PointDerivation.adjoint g ξ)
    · rw [AlgHom.comp_apply, a.act_comoment_adjoint, hχ', AlgHom.comp_apply,
        ← a.act_comoment_adjoint, a.act_act_pointInv]
  intro t χ v hχ hχt hv hcom f hf
  -- the functions on the group through which the orbit map of the point factors
  let q : Z.carrier → (specialLinear 2).functions := fun z ↦
    TensorProduct.lid ℂ _ (χ.toLinearMap.rTensor _ (a.coaction.coact z))
  have hq : ∀ (φ : (specialLinear 2).functions →ₗ[ℂ] ℂ) z,
      φ (q z) = χ (a.coaction.formAction φ z) := fun φ z ↦ by
    simp only [q, RightComodule.formAction_apply]
    induction a.coaction.coact z using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul x y => simp [mul_comm]
  have hqa : ∀ (h : (specialLinear 2).Point) z, h (q z) = χ (a.act h z) := fun h z ↦ by
    rw [a.act_apply]
    exact hq h.toLinearMap z
  have hinf : ∀ ξ z, χ (Z.poisson.bracket (a.comoment ξ) z) =
      PointDerivation.toForm ℂ (specialLinear 2).functions ξ (q z) := fun ξ z ↦ by
    rw [a.bracket_comoment, hq]
  have hqC : ∀ f, q (ε.symm (C f)) = antipode ℂ f := fun f ↦ eq_of_forall_point fun h ↦ by
    rw [hqa, ← ε.symm_apply_apply (a.act h _), hZ.act_base, hχ]
    exact (apply_leftShift (pointInv h) (Bialgebra.counitAlgHom ℂ _) f).trans
      (DFunLike.congr_fun (congrArg ofConv (mul_one (toConv (pointInv h)))) f)
  have hqX : q (ε.symm X) = t • 1 := eq_of_forall_point fun h ↦ by
    simp [hqa, a, hZ.act_param, hχt]
  -- the tangent vector is that of a tangent vector of the group and one of the parameter
  let v₀ : (specialLinear 2).functions →ₗ[ℂ] ℂ :=
    v ∘ₗ ε.symm.toLinearMap ∘ₗ Polynomial.CAlgHom.toLinearMap ∘ₗ antipode ℂ
  let ξ₀ : Lie := PointDerivation.mk v₀ fun x y ↦ by
    have hS : ∀ x, χ (ε.symm (C (antipode ℂ x))) = Coalgebra.counit x := fun x ↦ by
      rw [hχ, counit_antipode]
    simpa [v₀, hS, antipode_mul_antidistrib, mul_comm] using
      hv (ε.symm (C (antipode ℂ x))) (ε.symm (C (antipode ℂ y)))
  let δ : ℂ := v (ε.symm X)
  let D : Polynomial (specialLinear 2).functions → ℂ := fun p ↦
    (p.map (Bialgebra.counitAlgHom ℂ (specialLinear 2).functions : _ →+* ℂ)).derivative.eval t
  have hdec : ∀ p, v (ε.symm p) =
      χ (Z.poisson.bracket (a.comoment ξ₀) (ε.symm p)) + δ * D p := fun p ↦ by
    have hC : ∀ f, v (ε.symm (C f)) =
        χ (Z.poisson.bracket (a.comoment ξ₀) (ε.symm (C f))) + δ * D (C f) := fun f ↦ by
      simp [hinf, hqC, ξ₀, v₀, D, RightComodule.antipode_antipode_of_commRing]
    have hX : v (ε.symm X) = χ (Z.poisson.bracket (a.comoment ξ₀) (ε.symm X)) + δ * D X := by
      simp [hinf, hqX, PointDerivation.toForm_one, D, δ]
    have hval : ∀ p, χ (ε.symm p) =
        (p.map (Bialgebra.counitAlgHom ℂ (specialLinear 2).functions : _ →+* ℂ)).eval t := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n f => simp [← C_mul_X_pow_eq_monomial, hχ, hχt]
    induction p using Polynomial.induction_on with
    | C f => exact hC f
    | add p q hp hq => simp only [map_add, hp, hq, D, Polynomial.map_add, eval_add]; ring
    | monomial n f hn =>
      rw [pow_succ, ← mul_assoc]
      generalize C f * X ^ n = q at hn ⊢
      simp only [map_mul, hv _ _, hX, hn, Z.poisson.leibniz, map_add]
      simp only [D, hval, Polynomial.map_mul, derivative_mul, eval_add, eval_mul]
      ring
  have hvalue : ∀ η, χ (a.comoment η) = capForm t η := fun η ↦ by
    have h := hZ.capEval_comoment (1 : WithConv (specialLinear 2).Point).ofConv t η
    rw [pointInv_one, PointDerivation.adjoint_one] at h
    refine Eq.trans ?_ h
    rw [← ε.symm_apply_apply (a.comoment η)]
    generalize ε (a.comoment η) = p
    rw [AlgEquiv.apply_symm_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n f => simp [← C_mul_X_pow_eq_monomial, hχ, hχt]
  have hder : ∀ η, D (ε (a.comoment η)) = mat η 0 1 := fun η ↦ by
    have h : (ε (a.comoment η)).map
        (Bialgebra.counitAlgHom ℂ (specialLinear 2).functions : _ →+* ℂ) =
        C (mat η 1 0) + C (mat η 0 1) * X := Polynomial.funext fun s ↦ by
      have h := hZ.capEval_comoment (1 : WithConv (specialLinear 2).Point).ofConv s η
      rw [pointInv_one, PointDerivation.adjoint_one, capForm_apply] at h
      simp [capEval, mul_comm s] at h ⊢
      exact h
    simp only [D, h]
    simp
  have heq : ∀ η, capForm t ⁅ξ₀, η⁆ + δ * mat η 0 1 = 0 := fun η ↦ by
    rw [← hder, ← hvalue, a.comoment_lie, ← hcom η, ← ε.symm_apply_apply (a.comoment η), hdec,
      AlgEquiv.symm_apply_apply]
  obtain ⟨h₁, h₂, h₃⟩ : mat ξ₀ 1 0 = t * mat ξ₀ 0 1 ∧ mat ξ₀ 0 0 = 0 ∧ δ = 0 := by
    have hE := heq tangentE
    have hH := heq tangentH
    have hF := heq tangentF
    simp only [capForm_apply, mat_lie, mat_e, mat_h, mat_f] at hE hH hF
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mat_one_one]
      at hE hH hF
    have ha : mat ξ₀ 0 0 = 0 := by linear_combination (-1 / 2 : ℂ) * hF
    refine ⟨by linear_combination (1 / 2 : ℂ) * hH, ha, ?_⟩
    linear_combination hE - 2 * t * ha
  have hξ : ξ₀ = mat ξ₀ 0 1 • (tangentE + t • tangentF) := by
    refine mat_injective ?_
    rw [map_smul, map_add, map_smul, mat_e, mat_f]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat_one_one, h₁, h₂, mul_comm]
  rw [← ε.symm_apply_apply f, hdec, h₃, zero_mul, add_zero, AlgEquiv.symm_apply_apply,
    hinf, hξ, map_smul, LinearMap.smul_apply,
    toForm_eq_zero_of_centraliser (t := t) (by
      rw [map_add, map_smul, mat_e, mat_f]
      ext i j
      fin_cases i <;> fin_cases j <;> simp) fun h hh ↦ ?_, smul_zero]
  rw [hqa]
  refine hf (χ.comp (a.act h)) fun ξ ↦ ?_
  rw [AlgHom.comp_apply, a.act_comoment_adjoint, hvalue, hvalue,
    capForm_adjoint_of_centraliser hh]

end GarsideBaxter.MooreTachikawa.SlTwo
