/-
Small modules over the Borel algebra of quantum affine sl(2), with the values of the Drinfeld
Cartan elements.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalJet

/-!
# Examples of modules over the Borel algebra of quantum affine `sl(2)`

* `GarsideBaxter.SlTwoModels.evalHom`: the two-dimensional evaluation module, on which the
  `φ^+_m` are diagonal with two different series.
* `GarsideBaxter.SlTwoModels.jetHom`: its self-extension by the derivative in the point, on which
  the `φ^+_m` are not semisimple.
* The values of the `φ^+_m` on the evaluation Verma modules.
-/

namespace GarsideBaxter

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine

/-- A representation of the quantum affine algebra with `c^{1/2} = 1`, on the Borel algebra. -/
noncomputable def restrictHom {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {W : Type} [AddCommGroup W] [Module ℂ W] (σ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ W)
    (hσ : σ (cHalf C q 1) = 1) : borel C q →ₐ[ℂ] Module.End ℂ W :=
  (RingQuot.liftAlgHom ℂ ⟨σ, by rintro _ _ ⟨rfl, rfl⟩; rw [hσ, map_one]⟩).comp (borel C q).val

/-- Its values. -/
theorem restrictHom_apply {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {W : Type} [AddCommGroup W] [Module ℂ W] (σ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ W)
    (hσ : σ (cHalf C q 1) = 1) (u : QuantumAffine C q) (h : toLoop C q u ∈ borel C q) :
    restrictHom σ hσ ⟨_, h⟩ = σ u :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u

variable {q : ℂˣ}
  (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0) (a : ℂˣ)

/-- The central generator acts as `1` on the evaluation module. -/
theorem evalEnd_cHalf : evalEnd CartanDatum.slTwo q a hv (cHalf CartanDatum.slTwo q 1) = 1 := by
  refine LinearMap.ext fun w => funext fun p => ?_
  fin_cases p <;> simp [evalEnd_apply, evalRep, cHalf, freeC, evalGen]

/-- The evaluation module at `a`, restricted to the Borel algebra. -/
noncomputable def evalHom : borel CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  restrictHom (evalEnd CartanDatum.slTwo q a hv) (evalEnd_cHalf hv a)

/-- The coefficient of `z^m` of the series of `φ^+` on the `p`-th vector of the evaluation
module: `q (1 - a q⁻² z) / (1 - a z)` and `q⁻¹ (1 - a q² z) / (1 - a z)`. -/
noncomputable def evalCoeff (q a : ℂˣ) (p : Fin 2) (m : ℕ) : ℂ :=
  if m = 0 then ![(q : ℂ), (q⁻¹ : ℂˣ)] p
  else ((q : ℂ) - (q⁻¹ : ℂˣ)) * (a : ℂ) ^ m * ![1, -1] p

/-- The number `q_1` of `sl(2)` is `q`. -/
theorem qPow_slTwo : qPow CartanDatum.slTwo q 0 = q := by
  simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The matrix of `φ^+_m` on the evaluation module. -/
theorem evalRep_phi (i : Fin 1) (m : ℕ) :
    evalRep CartanDatum.slTwo q a hv (phi CartanDatum.slTwo q 1 i m) =
      Matrix.diagonal fun p => evalCoeff q a p m := by
  rw [Fin.eq_zero i, evalRep, phi, QuantumAffine.lift_mk, eval_freePhi, if_neg (by simp)]
  ext s t
  rcases eq_or_ne m 0 with rfl | hm
  · fin_cases s <;> fin_cases t <;> simp [evalGen, evalCoeff, qPow_slTwo]
  · rw [if_neg (by exact_mod_cast hm)]
    fin_cases s <;> fin_cases t <;> simp [evalCoeff, qPow_slTwo, hm, zpow_natCast]

/-- The values of `φ^+_m` on the evaluation module. -/
theorem evalHom_phi (i : Fin 1) (m : ℕ)
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q)
    (w : Fin 2 → ℂ) :
    evalHom hv a ⟨_, h⟩ w = fun p => evalCoeff q a p m * w p := by
  rw [evalHom, restrictHom_apply, evalEnd_apply, evalRep_phi]
  exact funext fun p => Matrix.mulVec_diagonal ..

/-- The central generator acts as `1` on the self-extension. -/
theorem evalJetEnd_cHalf :
    evalJetEnd CartanDatum.slTwo q a hv (cHalf CartanDatum.slTwo q 1) = 1 := by
  have h : ∀ b : ℂˣ, evalRep CartanDatum.slTwo q b hv (cHalf CartanDatum.slTwo q 1) = 1 :=
    fun b => by simp [evalRep, cHalf, freeC, evalGen]
  have hd : evalDeriv a hv (cHalf CartanDatum.slTwo q 1) = 0 := by
    ext i j
    rw [evalDeriv, Matrix.of_apply, (evalEntry_eventuallyEq a hv _ i j
      (f := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) fun b => by rw [h]).deriv_eq]
    simp
  have h1 : evalJet CartanDatum.slTwo q a hv (cHalf CartanDatum.slTwo q 1) = 1 :=
    show Matrix.fromBlocks _ _ _ _ = _ by rw [h, hd, Matrix.fromBlocks_one]
  simp [evalJetEnd, h1, Module.End.one_eq_id]

/-- The self-extension of the evaluation module, restricted to the Borel algebra. -/
noncomputable def jetHom : borel CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (Fin 2 ⊕ Fin 2 → ℂ) :=
  restrictHom (evalJetEnd CartanDatum.slTwo q a hv) (evalJetEnd_cHalf hv a)

/-- The derivative in `a` of `evalCoeff`. -/
noncomputable def jetCoeff (q a : ℂˣ) (p : Fin 2) (m : ℕ) : ℂ :=
  ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((m : ℂ) * (a : ℂ) ^ (m - 1)) * ![1, -1] p

/-- The derivative of the matrix of `φ^+_m`. -/
theorem evalDeriv_phi (i : Fin 1) (m : ℕ) :
    evalDeriv a hv (phi CartanDatum.slTwo q 1 i m) =
      Matrix.diagonal fun p => jetCoeff q a p m := by
  ext s t
  rw [evalDeriv, Matrix.of_apply, (evalEntry_eventuallyEq a hv _ s t
    (f := fun b => if m = 0 then Matrix.diagonal ![(q : ℂ), (q⁻¹ : ℂˣ)] s t
      else ((q : ℂ) - (q⁻¹ : ℂˣ)) * b ^ m * Matrix.diagonal ![(1 : ℂ), -1] s t) fun b => by
        rw [evalRep_phi]
        fin_cases s <;> fin_cases t <;> simp [evalCoeff]).deriv_eq]
  rcases eq_or_ne m 0 with rfl | hm
  · fin_cases s <;> fin_cases t <;> simp [jetCoeff]
  · simp only [if_neg hm, deriv_mul_const_field, deriv_const_mul_field, deriv_pow_field]
    fin_cases s <;> fin_cases t <;> simp [jetCoeff]

/-- The values of `φ^+_m` on the self-extension: upper triangular with the series of the
evaluation module on the diagonal and their derivatives above it. -/
theorem jetHom_phi (i : Fin 1) (m : ℕ)
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q)
    (w : Fin 2 ⊕ Fin 2 → ℂ) :
    jetHom hv a ⟨_, h⟩ w = Sum.elim
      (fun p => evalCoeff q a p m * w (.inl p) + jetCoeff q a p m * w (.inr p))
      (fun p => evalCoeff q a p m * w (.inr p)) := by
  rw [jetHom, restrictHom_apply]
  change (Matrix.fromBlocks _ _ _ _).mulVec w = _
  rw [evalRep_phi, evalDeriv_phi, Matrix.fromBlocks_mulVec]
  simp [Matrix.mulVec_diagonal, Function.comp_def, funext_iff]

/-- The values of `φ^+_m` on the evaluation Verma module: the `j`-th coordinate is multiplied by
a scalar, `μ q^{-2j}` in degree `0`. -/
theorem vermaBorel_phi (μ : ℂˣ) (i : Fin 1) (m : ℕ)
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q)
    (f : ℕ → ℂ) :
    (⟨_, h⟩ : borel CartanDatum.slTwo q) • RepModule.toCat (vermaBorel hv μ a) f =
      RepModule.toCat (vermaBorel hv μ a) fun j => (if m = 0 then
          (vermaWeight CartanDatum.slTwo q μ j : ℂ)
        else ((qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ)) *
          (vermaCoeff CartanDatum.slTwo q μ j *
              (vermaPoint CartanDatum.slTwo q a j : ℂ) ^ m -
            vermaCoeff CartanDatum.slTwo q μ ((j : ℤ) - 1) *
              (vermaPoint CartanDatum.slTwo q a ((j : ℤ) - 1) : ℂ) ^ m)) * f j := by
  rw [vermaBorel_smul, vermaRep, phi, QuantumAffine.lift_mk, Fin.eq_zero i, verma_freePhi hv]
  congr 1
  funext j
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm, zpow_natCast]

end SlTwoModels

end GarsideBaxter
