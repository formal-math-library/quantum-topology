/-
The tensor product of two topologically free algebras over a power series ring with
coefficients in a field is separated.
-/
import Canon.Lemmas.Hadic.TensorMapInjective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The tensor product of topologically free algebras is separated

Let `K` be a field, so that `K⟦X⟧` is a principal ideal domain, and let `A` and `B` be
`K⟦X⟧`-algebras with topological bases.  Then the tensor product `A ⊗ B` over `K⟦X⟧` is
separated for the `h`-adic topology: the canonical map from `A ⊗ B` to its completion `A ⊗̂ B`
is injective.  With `Hadic.completedTensorMap_injective` this gives the source's proof of the
first half of Proposition 2.3 of Habiro and Lê, the injectivity of `f ⊗ g`, which is the
restriction of `f ⊗̂ g` to `A ⊗ B`; `Hadic.tensorMap_injective_of_isTopologicallyFree` proves
that half by flatness.

The proof reads an element of `A ⊗ B` in coordinates.  Over a principal ideal domain an element
of a tensor product with a torsion-free right factor is a finite sum `∑ aₛ ⊗ bₛ` whose right
factors `bₛ` are linearly independent.  If the image of such a sum in the completion is zero,
then every product of a coordinate form of `A` with a coordinate form of `B` vanishes on it;
the coordinates of `B` and the independence of the `bₛ` then give that every coordinate of
every `aₛ` is zero.

## Main results

* `Hadic.exists_eq_sum_tmul_of_linearIndependent`: tensors with independent right factors.
* `Hadic.toCompletion_tensor_injective_of_isTopologicalBasis`: `A ⊗ B` embeds in `A ⊗̂ B`.
-/

open PowerSeries TensorProduct

namespace Hadic

/-- Over a principal ideal domain, every element of a tensor product `M ⊗ N` with `N`
torsion-free is a finite sum `∑ aₛ ⊗ bₛ` in which the right factors `bₛ` are linearly
independent: the element lies in `M ⊗ N'` for a finitely generated submodule `N'` of `N`, which
is free. -/
theorem exists_eq_sum_tmul_of_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.IsTorsionFree R N] (x : M ⊗[R] N) :
    ∃ (m : ℕ) (a : Fin m → M) (b : Fin m → N),
      LinearIndependent R b ∧ x = ∑ s, a s ⊗ₜ[R] b s := by
  obtain ⟨N', hfin, hx⟩ :=
    TensorProduct.exists_finite_submodule_right_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨x', rfl⟩ := hx (Set.mem_singleton x)
  obtain ⟨m, β⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := N')
  refine ⟨m, fun s => TensorProduct.equivFinsuppOfBasisRight β x' s, fun s => (β s : N), ?_, ?_⟩
  · exact β.linearIndependent.map' N'.subtype (Submodule.ker_subtype N')
  · conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisRight β).symm_apply_apply x',
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    rw [Finsupp.sum_fintype _ _ fun i => TensorProduct.zero_tmul (R := R) (M := M) (β i),
      map_sum]
    rfl

section Field

variable (K : Type*) [Field K]

variable {A B : Type*} [Ring A] [Algebra K⟦X⟧ A] [Ring B] [Algebra K⟦X⟧ B] {ι κ : Type*}

/-- For algebras `A` and `B` with topological bases over `K⟦X⟧`, `K` a field, the tensor
product `A ⊗ B` is separated: the canonical map to its completion `A ⊗̂ B` is injective. -/
theorem toCompletion_tensor_injective_of_isTopologicalBasis {e : ι → A} {d : κ → B}
    (he : IsTopologicalBasis K e) (hd : IsTopologicalBasis K d) :
    Function.Injective (toCompletion K (A ⊗[K⟦X⟧] B)) := by
  have := hd.isTorsionFree
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨m, a, b, hb, rfl⟩ := exists_eq_sum_tmul_of_linearIndependent x
  have key : ∀ (i : ι) (j : κ), ∑ s, he.coord (a s) i * hd.coord (b s) j = 0 := fun i j => by
    have h := apply_eq_of_toCompletion_eq K (A ⊗[K⟦X⟧] B)
      (TensorProduct.lift ((LinearMap.mul K⟦X⟧ K⟦X⟧).compl₁₂
        ((LinearMap.proj i).comp he.coord) ((LinearMap.proj j).comp hd.coord)))
      (hx.trans (map_zero _).symm)
    rw [map_zero, map_sum] at h
    exact h
  have h2 : ∀ i : ι, ∑ s, he.coord (a s) i • b s = 0 := fun i =>
    hd.coord_injective (funext fun j => by
      rw [map_sum, map_zero, Finset.sum_apply]
      exact (Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]).trans (key i j))
  have h3 : ∀ (i : ι) (s : Fin m), he.coord (a s) i = 0 := fun i =>
    Fintype.linearIndependent_iff.1 hb _ (h2 i)
  have h4 : ∀ s : Fin m, a s = 0 := fun s =>
    he.coord_injective (funext fun i => by rw [h3 i s, map_zero]; rfl)
  exact Finset.sum_eq_zero fun s _ => by rw [h4 s, TensorProduct.zero_tmul]

end Field

end Hadic
