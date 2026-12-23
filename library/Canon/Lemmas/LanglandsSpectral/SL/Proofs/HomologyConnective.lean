import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebrasPullback
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelIdentity
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardConnective
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# The homology of an algebra of functions is connective

Let `r : Z ⟶ S × T` be a map with an algebra of functions.  A universal arrow from the pushforward
of the unit to pullback along `S × T ⟶ S` ends at a sheaf with connective values, as soon as this
holds over affines for arrows out of connective sheaves.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main results

* `LanglandsSpectral.mem_connectiveAlgebras_of_isUniversalArrowTo`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.MarkedPair (sectionsOver)
open SSet.Truncated (HomotopyCategory)
open LanglandsSpectral.StructureArrows (HasCartesianComposites structureUnder)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- The values of a sheaf of algebras with connective underlying sheaf are connective. -/
theorem mem_connectiveAlgebras_of_connectiveHo {S : Prestack k}
    (C : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra S)) _⦋0⦌)
    (h : connectiveHo S (HomotopyCategory.mk ((commutativeAlgebraForget (sheafTensor S).proj).app _
      ((algebrasInSectionsIso (dgPoints.algebra S)).inv.app _ C))))
    (y : (dgPoints S : SSet.{u + 1}) _⦋0⦌) :
    (universalSectionValue C).app _ y ∈ connectiveAlgebras k := by
  intro a n hn
  let M : (QCoh S : SSet.{u + 1}) _⦋0⦌ := (commutativeAlgebraForget (sheafTensor S).proj).app _
    ((algebrasInSectionsIso (dgPoints.algebra S)).inv.app _ C)
  have hM : sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra S ▷ NFin.{u + 1}) (NFin.pt 1)
      M = universalSectionValue C ≫ algebraFamilyForget k := value_forget_inv S C
  have e : valueTuple S M y =
      tupleOf ((algebraFamilyForget k).app _ ((universalSectionValue C).app _ y)) := by
    rw [← NatTrans.comp_app_apply, ← hM, ← tupleOf_sectionMap, sectionMap_eq]
    rfl
  exact (congrArg (fun V : SemifreeTuple k => ∀ a, (V.obj a).toDGModule.HomologyVanishes n)
    e).mp (fun b => h y b n hn) a

set_option maxHeartbeats 400000 in
/-- **Homology of an algebra of functions has connective values**, when left adjoints of pullback
from affines keep connective sheaves. -/
theorem mem_connectiveAlgebras_of_isUniversalArrowTo {S T Z : Prestack k}
    (hT : IsUniversallyLeftAdjointable (prod.fst S T))
    (hU : ∀ (U : Prestack k), (∃ w : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w) →
      ∀ (N : qcohHo.obj (op (prod U T))) (A : qcohHo.obj (op U))
        (a : N ⟶ (sheafPullback (prod.fst U T)).obj A), connectiveHo _ N →
          (sheafPullback (prod.fst U T)).IsUniversalArrowTo a → connectiveHo U A)
    (r : Z ⟶ prod S T)
    {b : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra (prod S T))) _⦋0⦌}
    (mB : (dgPoints Z : SSet.{u + 1}) ⟶ sectionArrows (algebraFamilyProj k)
      (universalSectionValue b) (dgPoints.algebra (prod S T) ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) (universalSectionValue b)
      (dgPoints.algebra (prod S T) ≫ unitAlgebras k) = dgPointsMap r)
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap r) y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mB hmB y))
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    {R : sheafColours Z ⥤ sheafColours (prod S T)} (adj : colourPullback r ⊣ R)
    (C : (sectionsOver (algebraFamilyProj k) (dgPoints.algebra S)) _⦋0⦌)
    (η : R.obj (𝟙_ _) ⟶ (colourPullback (prod.fst S T)).obj (sectionColour C))
    (hη : (colourPullback (prod.fst S T)).IsUniversalArrowTo η)
    (y : (dgPoints S : SSet.{u + 1}) _⦋0⦌) :
    (universalSectionValue C).app _ y ∈ connectiveAlgebras k := by
  refine mem_connectiveAlgebras_of_connectiveHo C ?_ y
  let M := (commutativeAlgebraForget (sheafTensor (prod S T)).proj).app _
    ((algebrasInSectionsIso (dgPoints.algebra (prod S T))).inv.app _ b)
  let A := (commutativeAlgebraForget (sheafTensor S).proj).app _
    ((algebrasInSectionsIso (dgPoints.algebra S)).inv.app _ C)
  obtain ⟨i⟩ := nonempty_iso_pushforward_unit r (universalSectionValue_comp b) mB hmB hy hcart adj M
    (value_forget_inv _ b)
  have hM : connectiveHo (prod S T) (HomotopyCategory.mk M) :=
    connectiveHo_pushforward_algebra r (universalSectionValue_comp b) mB hmB
      (fun y => (hy y).imp fun _ h => h.2) hcart M (value_forget_inv _ b)
  have : (toSheafColours (prod S T)).IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours S).IsEquivalence := isEquivalence_underlyingToColours _
  let e : sheafPullback (prod.fst S T) ⋙ toSheafColours (prod S T) ≅
      toSheafColours S ⋙ colourPullback (prod.fst S T) :=
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (prod.fst S T))).symm
  let M' : qcohHo.obj (op (prod S T)) := HomotopyCategory.mk M
  let A' : qcohHo.obj (op S) := HomotopyCategory.mk A
  obtain ⟨a, ha⟩ := (toSheafColours (prod S T)).map_surjective
    (X := M') (Y := (sheafPullback (prod.fst S T)).obj A') (i.hom ≫ η ≫ e.inv.app A')
  have hu : (sheafPullback (prod.fst S T)).IsUniversalArrowTo a := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_iff e a).1 ?_
    rw [ha, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact (Functor.IsUniversalArrowTo.precomp_iff i.hom η).2 hη
  exact connectiveHo_of_isUniversalArrowTo_prodFst hT hU hM hu

end LanglandsSpectral

end
