import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# Values of equivariant families of transformations

## Main results

* `HigherCat.coherentNat.evalAt_curry_pair`: the values of the equivariant family of a
  transformation along a pairing.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

/-- The equivariant family of a transformation `Z` along a pairing takes a vertex `s` to the
transformation whose value at a vertex `x` is that of `Z` at the image of `(x, s)`. -/
theorem coherentNat.evalAt_curry_pair {D : Type} [SmallCategory D] {F F' C : D ⥤ SSet.{u}}
    {G S : SSet.{u}} [GrpObj G] [ModObj G S] [ModObj G (coherentNat F C)]
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (w : (coherentNat F' C).obj c) (g : G.obj c) (s : S.obj c),
      (coherentNat.pair ι hι C).app c (w, smulApp G S g s) =
        smulApp G (coherentNat F C) g ((coherentNat.pair ι hι C).app c (w, s)))
    (Z : coherentNat F' C _⦋0⦌) (s : S _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) (((equivariantHom.curry G (coherentNat.pair ι hι C)
        hp).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) s) =
      (coherentNat.evalAt d ((ι d).app (op ⦋0⦌) (x, s))).app (op ⦋0⦌) Z := by
  refine Eq.trans ?_ (coherentNat.evalAt_restrict ι hι Z s d x)
  refine congrArg (fun z => (coherentNat.evalAt d x).app (op ⦋0⦌)
    ((coherentNat.pair ι hι C).app (op ⦋0⦌) (z, s))) ?_
  exact congrArg (fun f => (coherentNat F' C).map f Z)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end HigherCat
