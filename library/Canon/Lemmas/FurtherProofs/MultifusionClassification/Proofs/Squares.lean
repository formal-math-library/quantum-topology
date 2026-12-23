/-
Multifusion 2-categories with identified centres are Delphic squares.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Equivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.FamilySpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.GluedContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.IdentificationSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Proofs.Family

/-!
# Delphic squares

The 3-groupoid of multifusion 2-categories whose centres are identified with a dominant functor is
the nerve of their category. Over a free model of the fibre functors these are families of
multifusion 2-categories with centre `sVect`, which are the same as Morita contexts. As these glue
up to homotopy, families of them are squares of superspaces.

## Main results

* `exists_isWeakEquivalence_identificationSpace`: the 3-groupoid of multifusion 2-categories with
  identified centres is the space of squares of superspaces.
-/

universe u

open CategoryTheory HigherCat HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [IsMultifusion k E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
  [π.Additive] [π.Linear k]

/-- **Multifusion 2-categories whose centres are identified with `π`** are squares of superspaces
from the map of spectra of `π` to the map `[-]`. -/
theorem exists_isWeakEquivalence_identificationSpace {B W : Superspace.{u + 1}}
    [SSet.KanComplex B.X] [SSet.KanComplex W.X] {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W}
    {Br : B ⟶ W} (hv : IsEquivariantWeakEquivalence v) (hw : IsEquivariantWeakEquivalence w)
    (h : IsWittClass v w Br) (hπ : π.Faithful) (hπ' : IsDominant π) :
    ∃ f : (identificationSpace.{u, u} (k := k) π : SSet.{u + 1}) ⟶ hoPullback
        (Superspace.mapSpacePost (spec k F) Br) (Superspace.mapSpacePre (specMap π) W),
      IsWeakEquivalence f := by
  obtain ⟨P, -⟩ := exists_freeModel_mono (k := k) (E := E)
  obtain ⟨c, ν, hc, hν, hc'⟩ := exists_corner k
  have := kanComplex_mapSpace (spec k F) (Y := B)
  have := kanComplex_mapSpace (spec k F) (Y := W)
  have := kanComplex_mapSpace (spec k E) (Y := W)
  have := kanComplex_hoPullback (Superspace.mapSpacePost (spec k F) Br)
    (Superspace.mapSpacePre (specMap π) W)
  exact (((areEquivalent_identificationSpace hπ').symm.trans (areEquivalent_family hπ hπ' P)).trans
    (areEquivalent_family_of π c ν hc hν hc' (gluesUpToHomotopy k) P v w Br hv hw h hπ
      hπ')).exists_map

end FurtherProofs.MultifusionClassification
