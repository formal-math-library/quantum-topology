/-
Diagrams of spaces on `Γ × (Δ^op)^n` in the proofs and in the official notions.
-/
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Published2.GammaDiagram.Index

/-!
# Diagrams on `Γ × (Δ^op)^n`

The index category `CobordismLow.Local.Index n` of the proofs is the official category
`Published2.GammaDiagram.Index n`.  The diagrams of simplicial sets on it,
`CobordismLow.Local.Diagram n`, and the official simplicial presheaves on `Γ × Δ^n`,
`CategoryTheory.GammaMultisimplicialPresheaf`, differ in the names of the elements of the finite
pointed sets only: `{0, 1, …, m}` with base point `0` for the first, and `{1, …, m}` with an added
base point for the second.

## Main statements

* `Published2.Links.GammaDiagram.index_eq`: the index categories are equal.
* `Published2.Links.GammaDiagram.diagramEquivalence`: the categories of diagrams are equivalent, and
  the equivalence keeps the values of a diagram.
-/

open CategoryTheory
open HigherCat.SpecialGammaSanity (ofFinPointed toFinPointed ofFinPointed_comp_toFinPointed
  toFinPointed_comp_ofFinPointed)

namespace Published2.Links.GammaDiagram

/-- **The index category of the proofs is the official one**, with the same objects, morphisms,
identities and compositions. -/
theorem index_eq (n : ℕ) :
    Cat.of (CobordismLow.Local.Index n) = Cat.of (Published2.GammaDiagram.Index n) :=
  rfl

/-- The two categories of finite pointed sets are isomorphic: the element `0` corresponds to the
added base point and `i + 1` to `i`. -/
def pointedEquivalence : HigherCat.SegalGamma ≌ FinPointed :=
  .mk toFinPointed ofFinPointed (eqToIso toFinPointed_comp_ofFinPointed.symm)
    (eqToIso ofFinPointed_comp_toFinPointed)

/-- **The diagrams of the proofs are the official simplicial presheaves on `Γ × Δ^n`**, with the
elements of the pointed sets renamed. -/
def diagramEquivalence (n : ℕ) :
    CobordismLow.Local.Diagram n ≌ GammaMultisimplicialPresheaf (Fin n) :=
  (pointedEquivalence.prod .refl).congrLeft

/-- The equivalence keeps the value of a diagram at the pointed set with `m` elements besides the
base point and the multi-index `k`. -/
theorem diagramEquivalence_obj_obj (n : ℕ) (X : CobordismLow.Local.Diagram n) (m : ℕ)
    (k : Fin n → SimplexCategory) :
    ((diagramEquivalence n).functor.obj X).obj (FinPointed.of m, .op k) =
      X.obj (CobordismLow.Local.Index.mk m k) :=
  rfl

/-- The equivalence keeps the maps between these values up to the new names of the elements. -/
theorem diagramEquivalence_obj_map (n : ℕ) (X : CobordismLow.Local.Diagram n) {m m' : FinPointed}
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : m ⟶ m') (g : k ⟶ k') :
    ((diagramEquivalence n).functor.obj X).map (Prod.mkHom f g) =
      X.map (Prod.mkHom (ofFinPointed.map f) g) :=
  rfl

end Published2.Links.GammaDiagram
