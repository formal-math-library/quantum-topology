/-
The shifts of a Γ-space by the spheres, in the proofs and in the official sense.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Smash
import Canon.Published2.GammaSpace.Shift

/-!
# The shifts of a Γ-space by the spheres

The proofs on invertible field theories make a Γ-space `A` a point at `⟨0⟩` and use the Γ-space
`⟨m⟩ ↦ A(S^n ∧ ⟨m⟩)`.  It is the official shift by the simplicial sphere `S^n`.

## Main results

* `Published2.Links.GammaSpace.smashLevel_eq`: the two Γ-spaces are equal.
-/

open CategoryTheory CobordismProgram HigherCat

namespace Published2.Links.GammaSpace

/-- The Γ-space of the `n`-th level of the proofs is the official shift of the reduced Γ-space by
the simplicial sphere `S^n`, for every Γ-space `A` and every `n`. -/
theorem smashLevel_eq (A : SegalGamma ⥤ SSet.{0}) (n : ℕ) :
    Segal.smashLevel A n = GammaSpace.shift (sphereIndex n) (reducedGamma A) := by
  refine CategoryTheory.Functor.ext
    (fun m => CategoryTheory.Functor.ext (fun k => rfl) fun k l θ => rfl) fun l m f => ?_
  refine NatTrans.ext (funext fun k => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  let X := (sphereIndex n).obj k
  change ((reducedGamma A).map (SegalGamma.smash.map ((𝟙 X, f) : (X, l) ⟶ (X, m)))).app k =
    𝟙 _ ≫ (((reducedGamma A).map (SegalGamma.smash.map
      (((sphereIndex n).map (𝟙 k), f) : (X, l) ⟶ (X, m)))).app k ≫
        ((reducedGamma A).obj _).map (𝟙 k)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Published2.Links.GammaSpace
