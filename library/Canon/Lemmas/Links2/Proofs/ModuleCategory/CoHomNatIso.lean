import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalCoHom
import Canon.Lemmas.TensorCat.Dual.CohomCompatibility
import Canon.Published2.ModuleCategory.InternalCoHom.NatIso

/-!
# Naturality of internal co-Homs in the first object

The bijections between the morphisms `⟨X, Y⟩ ⟶ Z` and the morphisms `Y ⟶ X ⊙ᵣ Z` are natural in `X`.
The two isomorphisms of functors which say so, `TensorCat.CoHom.homNatIso` and
`Published2.InternalCoHom.homNatIso`, agree.

## Main results

* `Published2.Links.CoHomNatIso.homNatIso_eq`
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.CoHomNatIso

universe v u

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M]

/-- For every choice of internal co-Homs in a category with a right action, the isomorphism
`TensorCat.CoHom.homNatIso` of functors of `X` is `Published2.InternalCoHom.homNatIso` for the same
internal co-Homs. -/
theorem homNatIso_eq (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (Y : M) (b : B) :
    TensorCat.CoHom.homNatIso ch Y b =
      InternalCoHom.homNatIso (fun X Y => Links.InternalCoHom.coHomEquiv X Y (ch X Y)) Y b :=
  rfl

end Published2.Links.CoHomNatIso
