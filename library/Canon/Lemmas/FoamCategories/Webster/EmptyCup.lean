import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# A cup below the empty sequence

The blocks of the empty sequence of red strands have nothing but scalars, so the derived tensor
products with the bimodules of a coevaluation into them are computed termwise. With a shift, and
zero in the blocks without enough strands, they form a functor below the empty sequence.

## Main results

* `FoamCat.Webster.isDerivedTensor_emptyCupBlock`: the derived tensor products exist.
* `FoamCat.Webster.emptyCup_comp_eval`, `FoamCat.Webster.isZero_emptyCup`: the blocks of the
  functor that they form.
-/

universe u v

open CategoryTheory Limits
open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

section Finite

open MulOpposite

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- A cyclic left module over the tensor product of two algebras of finite dimension has finite
dimension as a bimodule. -/
theorem finite_bimoduleOfLeft [Module.Finite k A] [Module.Finite k B] (ψ : B →ₐ[k] Bᵐᵒᵖ)
    (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (f : A ⊗[k] B →ₗ[A ⊗[k] B] N) (hf : Function.Surjective f) :
    Module.Finite k (RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier) :=
  Module.Finite.of_surjective
    ({ toFun := fun x : A ⊗[k] B => f x
       map_add' := map_add f
       map_smul' := fun (r : k) (x : A ⊗[k] B) =>
        (congrArg f (Algebra.smul_def r x)).trans (f.map_smul (algebraMap k (A ⊗[k] B) r) x) } :
      A ⊗[k] B →ₗ[k] RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier) hf

end Finite

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) {k : Type v}
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
  (w : List I)

omit [Fintype I] in
/-- The bimodule of a cup has finite dimension. -/
theorem finite_cupBimodule {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier) := by
  have h₁ : Module.Finite k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  have h₂ : Module.Finite k (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  let T := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)
  let S : Submodule T T := Submodule.span T (capKilled C Q D w lamPlus j ν : Set T)
  exact finite_bimoduleOfLeft _ _ _ S.mkQ S.mkQ_surjective

variable (lamPlus : Fin 2 → I → ℕ)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A block of the empty sequence has nothing but scalars. -/
theorem surjective_algebraMap_empty (ls : Fin 0 → I → ℕ) (ν : Multiset I) :
    Function.Surjective (algebraMap k (TensorProductAlgebra Q ls ν)) := by
  by_cases hν : ν = 0
  · subst hν
    exact (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2
  · have := TensorProductAlgebra.subsingleton_of_no_red Q ls hν
    exact fun a => ⟨0, Subsingleton.elim _ _⟩

/-- The derived tensor product with the bimodule of a cup into the block `ν` of the empty
sequence. -/
noncomputable def emptyCupBlock (ν : Multiset I) :
    ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) ν ⥤
      ScaledDerivedCategory C Q D lamPlus (ν + capContent C w lamPlus (0 : Fin 1)) :=
  haveI := finite_cupBimodule C D Q w lamPlus (0 : Fin 1) ν
  scalarTensor (cupBimodule C Q D w lamPlus (0 : Fin 1) ν) (surjective_algebraMap_empty Q _ ν)

omit [Fintype I] in
/-- It is the derived tensor product. -/
theorem isDerivedTensor_emptyCupBlock (ν : Multiset I) :
    IsDerivedTensor (cupBimodule C Q D w lamPlus (0 : Fin 1) ν) (emptyCupBlock C D Q w lamPlus ν) :=
  haveI := finite_cupBimodule C D Q w lamPlus (0 : Fin 1) ν
  isDerivedTensor_scalarTensor _ _

variable (a t : ℤ)

/-- The block `ν + g` of the tensor products with a shift. -/
noncomputable def emptyCupValue (ν : Multiset I) :
    Cat C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) ⥤
      ScaledDerivedCategory C Q D lamPlus (ν + capContent C w lamPlus (0 : Fin 1)) :=
  Pi.eval _ ν ⋙ emptyCupBlock C D Q w lamPlus ν ⋙ shift C Q D lamPlus _ a t

/-- A block written as a block above the strands of the cup. -/
noncomputable def emptyCupAt (μ : Multiset I) :
    Cat C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) ⥤ ScaledDerivedCategory C Q D lamPlus μ :=
  if h : capContent C w lamPlus (0 : Fin 1) ≤ μ then
    (tsub_add_cancel_of_le h) ▸ emptyCupValue C D Q w lamPlus a t (μ - capContent C w lamPlus 0)
  else (Functor.const _).obj (zeroObj C Q D lamPlus μ)

/-- The tensor products shifted by `(a)[t]`, and zero in the other blocks. -/
noncomputable def emptyCup :
    Cat C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D lamPlus :=
  Functor.pi' (emptyCupAt C D Q w lamPlus a t)

omit [Fintype I] in
/-- In a block above the strands of the cup it is the tensor product, shifted. -/
theorem emptyCup_comp_eval (ν : Multiset I) :
    emptyCup C D Q w lamPlus a t ⋙ Pi.eval _ (ν + capContent C w lamPlus (0 : Fin 1)) =
      emptyCupValue C D Q w lamPlus a t ν := by
  have key : ∀ (ν' : Multiset I) (e : ν' + capContent C w lamPlus (0 : Fin 1) =
      ν + capContent C w lamPlus (0 : Fin 1)),
      e ▸ emptyCupValue C D Q w lamPlus a t ν' = emptyCupValue C D Q w lamPlus a t ν :=
    fun ν' e => by
      obtain rfl := add_right_cancel e
      rfl
  show emptyCupAt C D Q w lamPlus a t _ = _
  rw [emptyCupAt, dif_pos (Multiset.le_add_left _ _)]
  exact key _ _

omit [Fintype I] in
/-- In the other blocks it is zero. -/
theorem isZero_emptyCup {μ : Multiset I} (hμ : ¬ capContent C w lamPlus (0 : Fin 1) ≤ μ)
    (X : Cat C Q D (lamPlus ∘ gapSkip (0 : Fin 1))) :
    IsZero (((emptyCup C D Q w lamPlus a t).obj X) μ) := by
  show IsZero ((emptyCupAt C D Q w lamPlus a t μ).obj X)
  rw [emptyCupAt, dif_neg hμ]
  exact isZero_zeroObj C Q D lamPlus μ

end FoamCat.Webster
