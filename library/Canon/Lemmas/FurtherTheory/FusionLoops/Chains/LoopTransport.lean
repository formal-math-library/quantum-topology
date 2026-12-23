import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopExists
import Canon.Lemmas.FurtherTheory.FusionLoops.Fus.FusDuals
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.PartTwoHom
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopTransfer

/-!
# Double loops along maps

* `isEquivalence_loopMap_of_isWeakEquivalence`: a levelwise weak equivalence is an equivalence on
  double loops.
* `exists_loopComparisons_map`: comparisons carried forward.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion
open HigherFusion.FusEmbedding

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

section Maps

variable {n : ℕ}

/-- A levelwise weak equivalence is an equivalence on double loops. -/
theorem isEquivalence_loopMap_of_isWeakEquivalence {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X')
    (hg : ∀ M, IsWeakEquivalence (g.app M)) {x : X.Obj} {x' : X'.Obj} (h : objMap g x = x') :
    (hoCat.map (loopMap g h)).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace hX x x) (isCompleteNFoldSegal_homSpace hX' x' x')
    (isWeakEquivalence_homSpaceMapOfEq_app g h h (fun M => hX.2.1 M.unop)
      (fun M => hX'.2.1 M.unop) hg) _ _

/-- A Dwyer–Kan equivalence induces one between spaces of arrows with given images. -/
theorem isDwyerKanEquivalence_homSpaceMapOfEq {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    {g : X ⟶ X'} (hg : IsDwyerKanEquivalence g) {a b : X.Obj} {a' b' : X'.Obj}
    (ha : objMap g a = a') (hb : objMap g b = b') :
    IsDwyerKanEquivalence (homSpaceMapOfEq g ha hb) := by
  subst ha hb
  exact hg.2 a b

/-- A map fully faithful at an object is an equivalence on its double loops. -/
theorem isEquivalence_loopMap_of_isDwyerKanEquivalence {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (hg : IsDwyerKanEquivalence (homSpaceMap g x x)) (h : objMap g x = x') :
    (hoCat.map (loopMap g h)).IsEquivalence := by
  subst h
  exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x x) _ _).1
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX' _ _) _ _).1 _
    (isDwyerKanEquivalence_homSpaceMapOfEq hg _ _)

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- **Comparisons carried forward.** Along a map that is an equivalence on double loops,
comparisons at an object give comparisons at its image with the same braided category. -/
theorem exists_loopComparisons_map {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (h : objMap g x = x') [(hoCat.map (loopMap g h)).IsEquivalence]
    (c : GridComparisons X x B) :
    ∃ c' : GridComparisons X' x' B,
      Nonempty (hoCat.map (loopMap g h) ⋙ c'.realize ≅ c.realize) := by
  obtain ⟨B₁, _, _, _, ⟨c₁⟩⟩ := exists_loopComparisons (x := x') hX'
  obtain ⟨H, _, _, ⟨i⟩⟩ := exists_braided_of_loopComparisons (c₁.pullback g h) c hX
  exact ⟨c₁.push H, ⟨i⟩⟩

end Maps

section Fus

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- An isomorphism of multiple simplicial spaces is an equivalence of homotopy categories. -/
theorem isEquivalence_map_of_isIso {m : ℕ} {Z Z' : NUpleSimplicialSpace.{u} (m + 1)} (f : Z ⟶ Z')
    [IsIso f] : (hoCat.map f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (hoCat.map f) (hoCat.map (inv f))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

/-- `Fus` has all double loops of its objects. -/
theorem isEquivalence_loopMap_fusGamma {x : ((fusGamma P).obj (1 : ℕ)).Obj}
    {x' : (A.obj (1 : ℕ)).Obj} (h : objMap ((fusGamma.ι P).app (1 : ℕ)) x = x') :
    (hoCat.map (loopMap ((fusGamma.ι P).app (1 : ℕ)) h)).IsEquivalence :=
  haveI : IsIso (loopMap ((fusGamma.ι P).app (1 : ℕ)) h) :=
    FusionFieldTheory.isIso_twoHom_part (fusGamma_part P) h h
      (objMap_homSpaceMapOfEq_idHom _ h) (objMap_homSpaceMapOfEq_idHom _ h)
  isEquivalence_map_of_isIso _

end Fus

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The model maps to the fully dualizable part by an equivalence on double loops. -/
theorem isEquivalence_loopMap_incl (y : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (loopMap (E.incl.app (1 : ℕ))
      (rfl : objMap (E.incl.app (1 : ℕ)) y = _))).IsEquivalence :=
  isEquivalence_loopMap_of_isDwyerKanEquivalence (E.model_complete.2 _)
    (E.isPart.2.1.2.1.2 _) _ (E.fullyFaithful y y) rfl

end FusEmbedding

end HigherFusion

end

end FurtherTheory.FusionLoops
