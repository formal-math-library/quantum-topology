import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Lemmas.FurtherTheory.InfinityCat.UniversalArrowBoxes
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.SphereEvaluation
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# The pointed sphere of dimension zero detects equivalences

The pointed sphere of dimension zero is free on the point, the point detects the equivalences of
spaces, and forgetting the base point is conservative.

## Main results

* `InfinityFoundations.exists_isUniversalArrow_of_isWeakEquivalence`: the sphere is free.
* `InfinityFoundations.detectsInvertible_of_isPointedSphere`: the sphere detects equivalences.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat

/-- A pointed Kan complex weakly equivalent to the boundary of the interval is free on the point. -/
theorem exists_isUniversalArrow_of_isWeakEquivalence
    {x : (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) _⦋0⦌}
    {f : (∂Δ[1] : SSet.{w}) ⟶
      (((pointedObjectCategory.forget kanComplexNerve.{w}).app _ x).obj ⟨⟨0⟩⟩).obj}
    (hf : SSet.IsWeakEquivalence f) :
    ∃ c : Edge kanComplexNerve.point.{w}
        ((pointedObjectCategory.forget kanComplexNerve.{w}).app _ x),
      IsUniversalArrow (pointedObjectCategory.forget kanComplexNerve.{w}) c := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  obtain ⟨T, c, hc, -⟩ := exists_isEquivalence_evalAt_pointed.{w}
  obtain ⟨t, ht⟩ := FoundationalLemmas.SigmaInfinity.exists_coproduct_basePoint hf
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isUniversalArrow hc rfl t ht
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (homotopyHom c ≫
    homotopyHom (I.inv.map (pointedObjectCategory.forget kanComplexNerve.{w})))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  exact ⟨d, hc.of_isInvertibleEdge I.inv ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ s⟩

/-- **The pointed sphere of dimension zero detects equivalences of pointed spaces.** -/
theorem detectsInvertible_of_isPointedSphere {T : (SSet.pointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌}
    (hT : SSet.IsPointedSphere 0 T) :
    DetectsInvertible ({T} : Set ((SSet.pointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌)) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  obtain ⟨i, hi⟩ := exists_iso_pointedSpaces.{w}
  have : Quasicategory (SSet.pointedSpaces.{w} : SSet.{w + 1}) := quasicategory_of_iso i
  obtain ⟨x, rfl⟩ : ∃ x, i.hom.app _ x = T := ⟨i.inv.app _ T,
    ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) T⟩
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_of_isPointedSphere hi hT
  obtain ⟨c, hc⟩ := exists_isUniversalArrow_of_isWeakEquivalence hf
  let G := i.inv ≫ pointedObjectCategory.forget kanComplexNerve.{w}
  have hix : G.app _ (i.hom.app _ x) = (pointedObjectCategory.forget kanComplexNerve.{w}).app _ x :=
    congrArg ((pointedObjectCategory.forget kanComplexNerve.{w}).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) x)
  have hG : IsUniversalArrow G (c.ofEq rfl hix.symm) := hc.of_isos i (Iso.refl _)
    (by rw [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]) _ rfl
  intro a b e he
  have h := detectsInvertible_point.{w} (e.map G) (by
    rintro _ rfl
    have := hG.solvesBoxes_comp (he _ rfl)
    rwa [SSet.yonedaEquiv_symm_comp] at this)
  exact isInvertibleEdge_of_edge_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op ⦋1⦌)) e.edge)
    ((isInvertibleEdge_of_forget (e.map i.inv) h).map i.hom)

end InfinityFoundations
