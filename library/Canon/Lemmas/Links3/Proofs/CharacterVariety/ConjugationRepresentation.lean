/-
Conjugation of the representations of a group, as a representation and as a coaction.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.HomAlgebra
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantFree
import Canon.Published3.CharacterStack.ConjugationCoaction

/-!
# The action of an affine group on the functions on representations

An affine group `G` acts by conjugation on the homomorphisms from a group `Γ` to its points.  In the
proofs the functions on these homomorphisms form a representation of the points of `G`; officially
they are a comodule over the functions on `G`.  A point of `G` acts through the value of the
coaction at this point, so that the two actions are the same.

## Main results

* `Published3.Links.ConjugationRepresentation.exists_algEquiv_conjRep`
-/

open TensorProduct AffineGroup

universe u

namespace Published3.Links.ConjugationRepresentation

open CharacterStack

/-- **Conjugation.**  The isomorphism of the two algebras of functions that preserves the
coordinates carries the official coaction to the action of the proofs: a point `g` of the group over
`R` sends a function to the value of its coaction at `g`. -/
theorem exists_algEquiv_conjRep (k : Type u) [CommRing k] (O : Type u) [CommRing O]
    [HopfAlgebra k O] (Γ : Type u) [Group Γ] :
    ∃ e : RepAlgebra k O Γ ≃ₐ[k] Canon.HomAlgebra k O Γ,
      (∀ γ x, e (RepAlgebra.coord γ x) = Canon.HomAlgebra.coord γ x) ∧
      ∀ (R : CommAlgCat.{u} k) (g : (Canon.affineGroupPoints k O).obj R) (r : R)
        (f : RepAlgebra k O Γ), (Canon.HomAlgebra.conjRep k O Γ).action R g (r ⊗ₜ e f) =
          r • TensorProduct.comm k (Canon.HomAlgebra k O Γ) R
            (TensorProduct.map e.toLinearMap g.ofConv.toLinearMap
              ((conjCoaction k O Γ).coact f)) := by
  obtain ⟨e, he⟩ := HomAlgebra.exists_algEquiv k O Γ
  have he' (γ x) : e.symm (RepAlgebra.coord γ x) = Canon.HomAlgebra.coord γ x := by
    rw [← he, e.symm_apply_apply]
  refine ⟨e.symm, he', fun R g r f => (Canon.HomAlgebra.conjActionMap_tmul g r _).trans
    (congrArg (r • ·) ?_)⟩
  let T : RepAlgebra k O Γ ⊗[k] O →ₐ[k] R ⊗[k] Canon.HomAlgebra k O Γ :=
    (Algebra.TensorProduct.comm k (Canon.HomAlgebra k O Γ) R).toAlgHom.comp
      (Algebra.TensorProduct.map e.symm.toAlgHom g.ofConv)
  let C : Canon.HomAlgebra k O Γ →ₐ[k] R ⊗[k] Canon.HomAlgebra k O Γ := Canon.HomAlgebra.conjMap g
  change (C.comp e.symm.toAlgHom) f = (T.comp (conjHom k O Γ)) f
  refine DFunLike.congr_fun (algHom_ext_universalRep fun γ => ?_) f
  let p : Points k O R := g
  let u : Points k O (Canon.HomAlgebra k O Γ) := Canon.HomAlgebra.universal γ
  have h₀ : Points.map e.symm.toAlgHom (universalRep γ) = u := Points.ext (he' γ)
  have h₁ : Points.map C u = (Points.map Algebra.TensorProduct.includeLeft p)⁻¹ *
      Points.map Algebra.TensorProduct.includeRight u *
        Points.map Algebra.TensorProduct.includeLeft p :=
    (Canon.HomAlgebra.map_lift_universal _ γ).trans (Canon.HomAlgebra.conjugate_apply g γ)
  have h₂ : Points.map T (rightPoint k O (RepAlgebra k O Γ)) =
      Points.map Algebra.TensorProduct.includeLeft p := Points.ext fun x => by
    simp [T, rightPoint]
    rfl
  have h₃ : Points.map (T.comp Algebra.TensorProduct.includeLeft) (universalRep γ) =
      Points.map Algebra.TensorProduct.includeRight u := by
    rw [← h₀]
    refine Points.ext fun x => ?_
    simp [T]
  rw [map_comp_conjHom, Points.map_comp, h₀, h₁, h₂, h₃]

end Published3.Links.ConjugationRepresentation
