import Canon.LambdaLattice.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Small.Basic

/-!
# The union of a λ-lattice is small

The union `𝔄` of a λ-lattice is the union of the finite-dimensional algebras `A 0 n`, so it has
countable dimension over `ℂ`, whatever the universe of the type `𝔄`.

## Main statements

* `LambdaLattice.small`: the union of a λ-lattice is a small type.
* `LambdaLattice.exists_starAlgEquiv_type`: the union of a λ-lattice is star-isomorphic to a
  star-algebra whose type lies in the lowest universe.
-/

universe u

namespace LambdaLattice

/-- The union of a λ-lattice is small: it is the image of the family of the coordinate spaces of
the finite-dimensional algebras `A 0 n`. -/
theorem small {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) : Small.{0} 𝔄 := by
  have hfin : ∀ n, Module.Finite ℂ (L.alg 0 n) := fun n => L.alg_finite 0 n
  let f : (Σ n : ℕ, (Fin (Module.finrank ℂ (L.alg 0 n)) → ℂ)) → 𝔄 := fun p =>
    ∑ i, p.2 i • ((Module.finBasis ℂ (L.alg 0 p.1) i : L.alg 0 p.1) : 𝔄)
  refine small_of_surjective (f := f) fun x => ?_
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  refine ⟨⟨n, (Module.finBasis ℂ (L.alg 0 n)).repr ⟨x, hn⟩⟩, ?_⟩
  have h := congrArg (Subtype.val : L.alg 0 n → 𝔄)
    ((Module.finBasis ℂ (L.alg 0 n)).sum_repr ⟨x, hn⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  exact h

/-- The union of a λ-lattice is a star-algebra of countable dimension, so it has a copy in the
lowest universe. -/
theorem exists_starAlgEquiv_type {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅),
      Nonempty (𝔄 ≃⋆ₐ[ℂ] 𝔅) := by
  have : Small.{0} 𝔄 := L.small
  let a : Shrink.{0} 𝔄 ≃ₐ[ℂ] 𝔄 := Shrink.algEquiv ℂ 𝔄
  let _ : StarRing (Shrink.{0} 𝔄) :=
    { star := fun x => a.symm (star (a x))
      star_involutive := fun x => by simp
      star_mul := fun x y => by simp
      star_add := fun x y => by simp }
  have hstar : ∀ x : Shrink.{0} 𝔄, star x = a.symm (star (a x)) := fun _ => rfl
  let _ : StarModule ℂ (Shrink.{0} 𝔄) :=
    ⟨fun c x => by rw [hstar, hstar, map_smul, star_smul, map_smul]⟩
  exact ⟨Shrink.{0} 𝔄, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨StarAlgEquiv.ofAlgEquiv a.symm fun x => by rw [hstar, AlgEquiv.apply_symm_apply]⟩⟩

end LambdaLattice
