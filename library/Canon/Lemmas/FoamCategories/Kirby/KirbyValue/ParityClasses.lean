/-
From classes in a free abelian group to their parities: the classes that the Kirby colour sees.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Classes and parities

An isomorphism of `ℤⁿ` with `ℤⁿ'` induces a bijection of the classes with entries `0` and `1`,
each going to the class congruent modulo `2` to its image.  So sums over these classes of spaces
that only depend on the class modulo `2` are carried to one another, and a quadratic form changes
on a congruence class by multiples of `4`.

## Main results

* `FoamCat.KirbyColour.exists_parityEquiv`: the bijection of parities.
* `FoamCat.KirbyColour.nonempty_parityPi_iso`: sums over parities are carried to one another.
* `FoamCat.KirbyColour.quadratic_add_two_smul`: the form modulo `4`.
* `FoamCat.KirbyColour.eq_of_linearEquiv`: the ranks agree.
-/

noncomputable section

open CategoryTheory Matrix

namespace FoamCat.KirbyColour

variable {n n' : ℕ}

/-- The class with entries `0` and `1` of a tuple of parities. -/
abbrev parityClass (a : Fin n → Fin 2) : Fin n → ℤ := fun i => ((a i).val : ℤ)

/-- The parities of a class. -/
def parityOf (v : Fin n → ℤ) : Fin n → Fin 2 := fun i => ⟨(v i % 2).toNat, by omega⟩

/-- A class is congruent to the class of its parities. -/
theorem exists_eq_parityClass_add (v : Fin n → ℤ) :
    ∃ y, v = parityClass (parityOf v) + (2 : ℤ) • y :=
  ⟨fun i => v i / 2, funext fun i => by
    simp [parityOf, parityClass]
    omega⟩

/-- Congruent classes have the same parities. -/
theorem parityOf_add_two_smul (v y : Fin n → ℤ) : parityOf (v + (2 : ℤ) • y) = parityOf v :=
  funext fun i => Fin.ext (by simp [parityOf])

/-- The parities of the class of a tuple of parities. -/
theorem parityOf_parityClass (a : Fin n → Fin 2) : parityOf (parityClass a) = a :=
  funext fun i => Fin.ext (by simp [parityOf, parityClass]; omega)

/-- Parities of a class and of its image determine one another. -/
theorem parityOf_symm_parityOf (M : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n' → ℤ)) (a : Fin n → Fin 2) :
    parityOf (M.symm (parityClass (parityOf (M (parityClass a))))) = a := by
  obtain ⟨y, hy⟩ := exists_eq_parityClass_add (M (parityClass a))
  rw [← parityOf_add_two_smul _ (M.symm y), ← map_smul, ← map_add, ← hy,
    LinearEquiv.symm_apply_apply, parityOf_parityClass]

/-- **The bijection of parities** of an isomorphism of lattices. -/
theorem exists_parityEquiv (M : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n' → ℤ)) :
    ∃ σ : (Fin n → Fin 2) ≃ (Fin n' → Fin 2),
      ∀ a, ∃ y, M (parityClass a) = parityClass (σ a) + (2 : ℤ) • y :=
  ⟨⟨fun a => parityOf (M (parityClass a)), fun b => parityOf (M.symm (parityClass b)),
    parityOf_symm_parityOf M, fun b => parityOf_symm_parityOf M.symm b⟩,
    fun _ => exists_eq_parityClass_add _⟩

/-- A symmetric form changes on a congruence class by multiples of `4`, so half of it changes by
twice an integer. -/
theorem quadratic_add_two_smul (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm)
    (v y : Fin n → ℤ) :
    (v + (2 : ℤ) • y) ⬝ᵥ (A *ᵥ (v + (2 : ℤ) • y)) =
      v ⬝ᵥ (A *ᵥ v) + 4 * (y ⬝ᵥ (A *ᵥ v) + y ⬝ᵥ (A *ᵥ y)) := by
  have h : v ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec y A v, ← mulVec_transpose, hA.eq]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h]
  ring

/-- **Sums over parities are carried to one another**: if the space of a class depends only on
the class modulo `2` and an isomorphism of lattices carries it, so are the sums over parities. -/
theorem nonempty_parityPi_iso {k : Type} [CommRing k] (S : (Fin n → ℤ) → ModuleCat.{0} k)
    (S' : (Fin n' → ℤ) → ModuleCat.{0} k) (M : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n' → ℤ))
    (h : ∀ v, Nonempty (S v ≅ S' (M v)))
    (hper : ∀ v y, Nonempty (S' (v + (2 : ℤ) • y) ≅ S' v)) :
    Nonempty (ModuleCat.of k (∀ a : Fin n → Fin 2, S (parityClass a)) ≅
      ModuleCat.of k (∀ b : Fin n' → Fin 2, S' (parityClass b))) := by
  obtain ⟨σ, hσ⟩ := exists_parityEquiv M
  have e : ∀ a, S (parityClass a) ≅ S' (parityClass (σ a)) := fun a =>
    (h _).some ≪≫ eqToIso (congrArg S' (hσ a).choose_spec) ≪≫ (hper _ _).some
  exact ⟨((LinearEquiv.piCongrRight fun a => (e a).toLinearEquiv).trans
    (LinearEquiv.piCongrLeft k (fun b => S' (parityClass b)) σ)).toModuleIso⟩

/-- An isomorphism of lattices keeps the rank. -/
theorem eq_of_linearEquiv (M : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n' → ℤ)) : n = n' := by
  exact (Module.finrank_fin_fun (R := ℤ)).symm.trans (M.finrank_eq.trans (Module.finrank_fin_fun (R := ℤ)))

end FoamCat.KirbyColour

end
