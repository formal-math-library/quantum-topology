/-
The diagonal of a bisimplicial set as the realisation of a simplicial space.
-/
import Canon.CobordismProgram.Realisation
import Canon.TangleGeneral.Local.Proofs.Diagonal

/-!
# The diagonal of a bisimplicial set

`TangleGeneral.Local.diagonalSet` is the diagonal of a simplicial simplicial set.  A simplicial
simplicial set is a simplicial space in one direction, and its diagonal is the official geometric
realisation `CobordismProgram.realisation` of this space.

## Main definitions

* `Published2.Links.Diagonal.toSpace`: the equivalence of the simplicial simplicial sets with the
  `1`-uple simplicial spaces.
* `Published2.Links.Diagonal.diagonalIso`: the diagonal is the realisation of this space.
* `Published2.Links.Diagonal.realisationIso`: the realisation of an `n`-uple simplicial space is the
  diagonal of the simplicial simplicial set of its levels `([q], …, [q])`.
-/

open CategoryTheory

noncomputable section

namespace Published2.Links.Diagonal

open CobordismProgram HigherCat TangleGeneral.Local

/-- A simplex is the same as a family of one simplex. -/
def indexEquivalence : (Fin 1 → SimplexCategory) ≌ SimplexCategory where
  functor := Pi.eval (fun _ : Fin 1 => SimplexCategory) 0
  inverse := diagonalIndex 1
  unitIso := NatIso.ofComponents (fun k => Pi.isoMk fun | 0 => Iso.refl (k 0)) fun {k l} f => by
      funext i
      fin_cases i
      exact (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
  counitIso := Iso.refl _
  functor_unitIso_comp k := Category.comp_id (𝟙 (k 0))

/-- The equivalence of the category of simplicial simplicial sets with that of simplicial spaces in
one direction. -/
def toSpace : (SimplexCategoryᵒᵖ ⥤ SSet.{0}) ≌ NUpleSimplicialSpace.{0} 1 :=
  indexEquivalence.op.symm.congrLeft

/-- **The diagonal is the geometric realisation**: the diagonal of a simplicial simplicial set is
the official realisation of it as a simplicial space in one direction.  The isomorphism is natural
and keeps every simplex. -/
def diagonalIso : diagonalSet ≅ toSpace.functor ⋙ realisation.{0} 1 :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((X.map f).naturality f).symm) fun _ => by
      ext q x
      rfl

/-- The official realisation of an `n`-uple simplicial space is, naturally and with the same
simplices, the diagonal of the simplicial simplicial set of its levels at `([q], …, [q])`. -/
def realisationIso (n : ℕ) : realisation.{0} n ≅
    (Functor.whiskeringLeft _ _ _).obj (diagonalIndex n).op ⋙ diagonalSet :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((X.map ((diagonalIndex n).op.map f)).naturality f)) fun _ => by
      ext q x
      rfl

end Published2.Links.Diagonal
