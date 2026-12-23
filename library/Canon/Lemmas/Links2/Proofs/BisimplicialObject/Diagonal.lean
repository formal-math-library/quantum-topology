/-
The diagonal of a bisimplicial space: the two forms agree.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.Published2.BisimplicialObject

/-!
# The diagonal of a family of bisimplicial spaces

The proofs index a bisimplicial space by families of two simplices; the official diagonal takes a
simplicial object in simplicial spaces. These are equivalent, and the simplicial spaces of squares
`FusionFieldTheory.Codiagonal.squares` of a family of bisimplicial spaces are its diagonals
`Published2.BisimplicialObject.diagonal`, for every family.

* `Published2.Links.BisimplicialObject.line`: simplicial spaces in the two forms.
* `Published2.Links.BisimplicialObject.plane`: bisimplicial spaces in the two forms.
* `Published2.Links.BisimplicialObject.squaresIso`: the comparison of the diagonals.
-/

open CategoryTheory Opposite HigherCat
open FusionFieldTheory.Codiagonal (squares)

noncomputable section

namespace Published2.Links.BisimplicialObject

/-- A family of one simplex is a simplex. -/
def single : (Fin 1 → SimplexCategory) ≌ SimplexCategory where
  functor := Pi.eval _ 0
  inverse := Functor.pi' fun _ => 𝟭 _
  unitIso := NatIso.pi' (Fin.cases (Iso.refl _) fun i => i.elim0)
  counitIso := Iso.refl _
  functor_unitIso_comp x := by simp; rfl

/-- A family of two simplices is a pair of simplices. -/
def pair : (Fin 2 → SimplexCategory) ≌ SimplexCategory × SimplexCategory where
  functor := Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1)
  inverse := Functor.pi' (Fin.cases (CategoryTheory.Prod.fst _ _) fun _ =>
    CategoryTheory.Prod.snd _ _)
  unitIso := NatIso.pi' (Fin.cases (Iso.refl _) (Fin.cases (Iso.refl _) fun i => i.elim0))
  counitIso := Iso.refl _
  functor_unitIso_comp x := by ext <;> simp <;> rfl

/-- The one-fold simplicial spaces are the simplicial objects in simplicial sets. -/
def line : NUpleSimplicialSpace.{0} 1 ≌ SimplicialObject SSet.{0} :=
  single.op.congrLeft

/-- The two-fold simplicial spaces are the simplicial objects in simplicial spaces. -/
def plane : NUpleSimplicialSpace.{0} 2 ≌ SimplicialObject (SimplicialObject SSet.{0}) :=
  (pair.op.trans (prodOpEquiv _)).congrLeft.trans Functor.currying.symm

/-- A constant family of two simplices is a pair on the diagonal. -/
def twice : (Functor.pi' fun _ : Fin 2 => 𝟭 SimplexCategory) ≅ Functor.diag _ ⋙ pair.inverse :=
  NatIso.pi' (Fin.cases (Iso.refl _) fun _ => Iso.refl _)

/-- **The two diagonals of a family of bisimplicial spaces agree.** For every functor `C` from
Segal's category to bisimplicial spaces, the simplicial spaces of its squares are the diagonals of
its values. -/
def squaresIso (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    squares C ⋙ line.functor ≅ C ⋙ plane.functor ⋙ Published2.BisimplicialObject.diagonal SSet :=
  NatIso.ofComponents
    (fun r => NatIso.ofComponents (fun m => (C.obj r).mapIso (twice.symm.app m.unop).op)
      fun {m m'} f => by
        have h : (C.map (𝟙 r)).app (op fun _ => m.unop) = 𝟙 _ := by rw [C.map_id]; rfl
        refine (congrArg (fun z => (z ≫ (C.obj r).map _) ≫ _) h).trans
          ((congrArg (· ≫ _) (Category.id_comp _)).trans (((C.obj r).map_comp _ _).symm.trans
            ((congrArg (C.obj r).map ?_).trans (((C.obj r).map_comp _ _).trans
              (congrArg (_ ≫ ·) ((C.obj r).map_comp _ _))))))
        refine Quiver.Hom.unop_inj (funext fun i => ?_)
        fin_cases i <;> rfl)
    fun {r r'} f => by
      refine NatTrans.ext (funext fun m => ?_)
      have h : (C.obj r').map (𝟙 (op fun _ : Fin 2 => m.unop)) = 𝟙 _ := (C.obj r').map_id _
      exact (congrArg (fun z => ((C.map f).app _ ≫ z) ≫ _) h).trans
        ((congrArg (· ≫ _) (Category.comp_id _)).trans ((C.map f).naturality _).symm)

end Published2.Links.BisimplicialObject
