/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.HyperExactness
import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# The product of a complex with the dual tautological bundle of two strands

An exact sequence of representations gives short exact sequences of the products with the bundles of
these fibres.  On two strands the dual of the tautological bundle is an extension of two lines.

## Main results

* `FurtherNotions.OblomkovRozansky.isShortExact_tensorFibreMap`: products with an exact sequence.
* `FurtherNotions.OblomkovRozansky.isShortExact_dualBundle`: the dual tautological bundle.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky OblomkovRozansky.PeriodicComplex
open OblomkovRozansky.FreeTriple (functions matrixPart)
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

section Bundles

variable {n : ℕ} (P : PeriodicComplex n) {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) U} {σ : Representation ℂ (EquivGroup Unit n 1) V}
  {τ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)
  (hσ : IsRationalRep unitFunctions σ) (hτ : IsRationalRep unitFunctions τ)

/-- The map of the products with two vector spaces. -/
abbrev fibreMap (g : U →ₗ[ℂ] V) : P.carrier ⊗[ℂ] U →ₗ[functions n] P.carrier ⊗[ℂ] V :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id g

/-- The map of the products with two bundles, given by an equivariant map of the fibres. -/
def tensorFibreMap (g : U →ₗ[ℂ] V) (hg : ∀ h u, g (ρ h u) = σ h (g u)) :
    P.tensorRep ρ hρ ⟶ P.tensorRep σ hσ where
  linear := fibreMap P g
  map_rep h := LinearMap.congr_fun (f := (fibreMap P g).restrictScalars ℂ ∘ₗ P.rep.tprod ρ h)
    (g := P.rep.tprod σ h ∘ₗ (fibreMap P g).restrictScalars ℂ)
    (TensorProduct.ext' fun m u => congrArg (P.rep h m ⊗ₜ[ℂ] ·) (hg h u))
  map_sign := LinearMap.congr_fun
    (f := fibreMap P g ∘ₗ TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id)
    (g := TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id ∘ₗ fibreMap P g)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)
  map_differential := LinearMap.congr_fun
    (f := fibreMap P g ∘ₗ TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id)
    (g := TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id ∘ₗ fibreMap P g)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)

theorem isShortExact_tensorFibreMap {g : U →ₗ[ℂ] V} {g' : V →ₗ[ℂ] W}
    (hg : ∀ h u, g (ρ h u) = σ h (g u)) (hg' : ∀ h u, g' (σ h u) = τ h (g' u))
    (h₁ : Function.Injective g) (h₂ : Function.Exact g g') (h₃ : Function.Surjective g') :
    IsShortExact (tensorFibreMap P hρ hσ g hg) (tensorFibreMap P hσ hτ g' hg') where
  injective := Module.Flat.lTensor_preserves_injective_linearMap (M := P.carrier) g h₁
  exact := lTensor_exact P.carrier h₂ h₃
  surjective := LinearMap.lTensor_surjective P.carrier h₃

/-- The action on `ℂ` by a character. -/
def characterRep (χ : EquivGroup Unit n 1 →* ℂˣ) : Representation ℂ (EquivGroup Unit n 1) ℂ where
  toFun h := (χ h : ℂ) • 1
  map_one' := by simp
  map_mul' g h := by ext; simp [mul_comm]

theorem isRationalRep_characterRep {χ : EquivGroup Unit n 1 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 1) :
    IsRationalRep unitFunctions (characterRep χ) := fun w =>
  smul_vec_mem_regularMaps hχ w

end Bundles

/-! ### Two strands -/

/-- The character `λ bᵢᵢ`. -/
def diagonalFactor (i : Fin 2) : EquivGroup Unit 2 1 →* ℂˣ where
  toFun h := h.2.2.1 * MatrixFactorization.borelEntry i (h.2.1 0)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem diagonalFactor_apply (i : Fin 2) (h : EquivGroup Unit 2 1) :
    diagonalFactor i h = h.2.2.1 * MatrixFactorization.borelEntry i (h.2.1 0) :=
  rfl

theorem inv_diagonalFactor_mem (i : Fin 2) :
    (fun h => ((diagonalFactor i)⁻¹ h : ℂ)) ∈ equivGroupRing unitFunctions 2 1 := by
  have hl : (fun h : EquivGroup Unit 2 1 => (h.2.2.1 : ℂ)⁻¹) ∈ equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hb : (fun h : EquivGroup Unit 2 1 =>
      ((MatrixFactorization.borelEntry i (h.2.1 0) : ℂˣ) : ℂ)⁻¹) ∈
        equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, i), rfl⟩))
  convert mul_mem hl hb using 1
  funext h
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, diagonalFactor_apply, Units.val_mul, mul_inv]
  rfl

/-- The forms as the first exterior power. -/
abbrev formEquiv : ⋀[ℂ]^1 (Module.Dual ℂ (Fin 2 → ℂ)) ≃ₗ[ℂ] Module.Dual ℂ (Fin 2 → ℂ) :=
  exteriorPower.oneEquiv ℂ _

theorem formEquiv_exteriorDualRep (h : EquivGroup Unit 2 1)
    (x : ⋀[ℂ]^1 (Module.Dual ℂ (Fin 2 → ℂ))) :
    formEquiv (exteriorDualRep 2 1 h x) = (tautologicalRep 2).dual h (formEquiv x) :=
  LinearMap.congr_fun (exteriorPower.oneEquiv_naturality ((tautologicalRep 2).dual h)) x

/-- The multiples of the last coordinate form. -/
def lastForm : ℂ →ₗ[ℂ] ⋀[ℂ]^1 (Module.Dual ℂ (Fin 2 → ℂ)) :=
  LinearMap.toSpanSingleton ℂ _ (formEquiv.symm (LinearMap.proj 1))

/-- The value of a form at the first basis vector. -/
def firstValue : ⋀[ℂ]^1 (Module.Dual ℂ (Fin 2 → ℂ)) →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ _ (Pi.single 0 1) ∘ₗ formEquiv.toLinearMap

theorem formEquiv_lastForm (c : ℂ) : formEquiv (lastForm c) = c • LinearMap.proj 1 := by
  rw [lastForm, LinearMap.toSpanSingleton_apply, map_smul, LinearEquiv.apply_symm_apply]

theorem tautologicalRep_apply (h : EquivGroup Unit 2 1) (v : Fin 2 → ℂ) :
    tautologicalRep 2 h v 1 = (diagonalFactor 1 h : ℂ) * v 1 := by
  have h0 : (matrixPart h).val 1 0 = 0 := FreeTriple.blockTriangular_matrixPart h (by decide)
  simp [tautologicalRep, Matrix.mulVec, dotProduct, h0, diagonalFactor_apply, mul_assoc]

theorem tautologicalRep_single (h : EquivGroup Unit 2 1) :
    tautologicalRep 2 h (Pi.single 0 1) = (diagonalFactor 0 h : ℂ) • Pi.single 0 1 := by
  have h0 : (matrixPart h).val 1 0 = 0 := FreeTriple.blockTriangular_matrixPart h (by decide)
  ext i
  fin_cases i <;> simp [tautologicalRep, h0, diagonalFactor_apply]

theorem lastForm_characterRep (h : EquivGroup Unit 2 1) (c : ℂ) :
    lastForm (characterRep (diagonalFactor 1)⁻¹ h c) = exteriorDualRep 2 1 h (lastForm c) := by
  refine formEquiv.injective (LinearMap.ext fun v => ?_)
  rw [formEquiv_exteriorDualRep, formEquiv_lastForm, formEquiv_lastForm]
  show ((((diagonalFactor 1)⁻¹ h : ℂˣ) : ℂ) * c) * v 1 = c * tautologicalRep 2 h⁻¹ v 1
  rw [tautologicalRep_apply, map_inv, MonoidHom.inv_apply]
  ring

theorem firstValue_exteriorDualRep (h : EquivGroup Unit 2 1)
    (x : ⋀[ℂ]^1 (Module.Dual ℂ (Fin 2 → ℂ))) :
    firstValue (exteriorDualRep 2 1 h x) = characterRep (diagonalFactor 0)⁻¹ h (firstValue x) := by
  show formEquiv (exteriorDualRep 2 1 h x) (Pi.single 0 1) =
    (((diagonalFactor 0)⁻¹ h : ℂˣ) : ℂ) • formEquiv x (Pi.single 0 1)
  rw [formEquiv_exteriorDualRep]
  refine (congrArg (formEquiv x) (tautologicalRep_single h⁻¹)).trans ?_
  rw [map_smul, map_inv]
  rfl

theorem lastForm_injective : Function.Injective lastForm := fun c c' e => by
  have h := congrArg formEquiv e
  rw [formEquiv_lastForm, formEquiv_lastForm] at h
  simpa using LinearMap.congr_fun h fun _ => 1

theorem exact_lastForm_firstValue : Function.Exact lastForm firstValue := fun x => by
  refine ⟨fun (h : formEquiv x (Pi.single 0 1) = 0) => ⟨formEquiv x (Pi.single 1 1), formEquiv.injective ?_⟩, ?_⟩
  · rw [formEquiv_lastForm]
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i
    · simpa using h.symm
    · simp
  · rintro ⟨c, rfl⟩
    show formEquiv (lastForm c) (Pi.single 0 1) = 0
    simp [formEquiv_lastForm]

theorem firstValue_surjective : Function.Surjective firstValue := fun c =>
  ⟨formEquiv.symm (c • LinearMap.proj 0), by simp [firstValue]⟩

/-- **The product with the dual of the tautological bundle**, between the products with two
lines. -/
theorem isShortExact_dualBundle (P : PeriodicComplex 2) : IsShortExact
    (tensorFibreMap P (isRationalRep_characterRep (inv_diagonalFactor_mem 1))
      (isRationalRep_exteriorDualRep 1) lastForm lastForm_characterRep)
    (tensorFibreMap P (isRationalRep_exteriorDualRep 1)
      (isRationalRep_characterRep (inv_diagonalFactor_mem 0)) firstValue
        firstValue_exteriorDualRep) :=
  isShortExact_tensorFibreMap P _ _ _ _ _ lastForm_injective exact_lastForm_firstValue
    firstValue_surjective

end FurtherNotions.OblomkovRozansky
