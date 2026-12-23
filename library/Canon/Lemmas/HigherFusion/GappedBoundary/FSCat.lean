/-
The 2-category of finite semisimple categories is full in Cat_C.
-/
import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.ObjectSub

/-!
# Finite semisimple categories inside `Cat_ℂ`

* `Supplements.mem_fsCatObjects_of_π₀_mk_eq`: they are closed under paths.
* `Supplements.isDwyerKanEquivalence_homSpaceMap_fsCatι`: they form a full sub-2-category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

open FurtherTheory.FusionLoops.HigherCat (isEquivalentObj_iff_of_isCompleteNFoldSegal
  isEquivalentObj_trans_of_isCompleteNFoldSegal)

noncomputable section

namespace Supplements

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The finite semisimple categories are closed under paths. -/
theorem mem_fsCatObjects_of_π₀_mk_eq (a b : (K.obj (1 : ℕ)).Obj)
    (h : SSet.π₀.mk a = SSet.π₀.mk b) (ha : a ∈ fsCatObjects P.obj) : b ∈ fsCatObjects P.obj :=
  let ⟨A, hA, hA', e⟩ := ha
  ⟨A, hA, hA', isEquivalentObj_trans_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ)) e
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ)) _ _).2 h)⟩

/-- `FSCat` is full in `Cat_ℂ`: it has all 1-morphisms and 2-morphisms between its objects. -/
theorem isDwyerKanEquivalence_homSpaceMap_fsCatι (x y : ((fsCat P).obj (1 : ℕ)).Obj) :
    IsDwyerKanEquivalence (homSpaceMap ((fsCat.ι P).app (1 : ℕ)) x y) :=
  ObjectSub.isDwyerKanEquivalence_homSpaceMap_ι K _ (mem_fsCatObjects_of_π₀_mk_eq P)
    (fun m k => (P.monoidal.2 m).2.1 k.unop) (1 : ℕ) x y

end Supplements
