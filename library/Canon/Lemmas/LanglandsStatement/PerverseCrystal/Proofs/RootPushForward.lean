import Canon.Lemmas.CategoryTheory.Preadditive.InvolutionAdjoint
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.FullReflection
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.FaithfulCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.UnitPullback
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalGenerators

/-!
# Push-forward of crystals from a trivialised line to its gerbe of square roots

The section of the gerbe of square roots given by a trivialisation of the line is a double cover of
the gerbe.  So pullback of crystals along it has a left adjoint, whose values are sums of a crystal
that `-1` fixes and of one that it negates, and every crystal on the gerbe is a direct summand of
the push-forward of its pullback.

## Main results

* `LanglandsStatement.isSplitEpi_of_sqrtSection`: pullback detects split epimorphisms;
* `LanglandsStatement.exists_isLeftAdjoint_dmodPullback_sqrtSection`: the push-forward;
* `LanglandsStatement.nonempty_retract_sqrtSection`: every crystal is a summand of one.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet DerivedGeometry InfinityCat LanglandsTheory SatakeTheory
open DerivedGeometry.ClassicalPrestack (dmodPullback deRhamMap)

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

attribute [local instance] preadditiveCrystals

/-- **Pullback along the section detects split epimorphisms** of crystals on the gerbe. -/
theorem isSplitEpi_of_sqrtSection {D G : HoCrystals (squareRootGerbe L)} (f : D ⟶ G)
    [IsSplitEpi ((hoPullback (sqrtSection e)).map f)] : IsSplitEpi f := by
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have := isIdempotentComplete_crystals (squareRootGerbe L)
  have h := isEquivalence_plus_sqrtSection e
  have h' := isEquivalence_negatedCrystals_sqrtSection e
  exact CategoryTheory.Functor.isSplitEpi_of_involution (A := HoCrystals (squareRootGerbe L))
    (C := HoCrystals X) (t := fun Y => ((squareRootGerbe L).hoCentre (gerbeCentre L)).app Y)
    (fun f => ((squareRootGerbe L).hoCentre (gerbeCentre L)).naturality f)
    (fun Y => involutionClass_comp_self L Y.as.as) (Prestack.isIso_id_add_id _)
    (fun _ _ hM hN => bijective_map_of_isEquivalence_ι_comp h hM hN)
    (fun _ _ hM hN => bijective_map_of_isEquivalence_ι_comp h' hM hN) f

/-- **Crystals push forward along the section** to the gerbe. -/
theorem exists_isLeftAdjoint_dmodPullback_sqrtSection :
    ∃ Λ, IsLeftAdjoint Λ (dmodPullback (sqrtSection e)) := by
  have hG := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
  have hX := Prestack.isStableCategory_qcoh X.deRham
  have := hG.quasicategory
  have := hX.quasicategory
  have := isIdempotentComplete_crystals (squareRootGerbe L)
  have := hasBinaryBiproducts_hoFunctor hG
  have h := isEquivalence_plus_sqrtSection e
  have h' := isEquivalence_negatedCrystals_sqrtSection e
  have hS := Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (sqrtSection e))
  have : (hoPullback (sqrtSection e)).Additive :=
    additive_hoFunctor_map.{u} hG hX (Prestack.isCocomplete_qcoh _) hS
  refine FurtherNotions.LocallyFiniteScheme.exists_isLeftAdjoint_of_isUniversalArrow _ fun v => ?_
  obtain ⟨⟨P, hP⟩, ⟨a⟩⟩ := h.essSurj.mem_essImage (hoObj v)
  obtain ⟨⟨M, hM⟩, ⟨b⟩⟩ := h'.essSurj.mem_essImage (hoObj v)
  have hu := CategoryTheory.Functor.isUniversalArrowTo_of_involution
    (A := HoCrystals (squareRootGerbe L)) (C := HoCrystals X)
    (t := fun Y => ((squareRootGerbe L).hoCentre (gerbeCentre L)).app Y)
    (fun f => ((squareRootGerbe L).hoCentre (gerbeCentre L)).naturality f)
    (fun Y => involutionClass_comp_self L Y.as.as) (Prestack.isIso_id_add_id _)
    (fun _ _ hM hN => bijective_map_of_isEquivalence_ι_comp h hM hN)
    (fun _ _ hM hN => bijective_map_of_isEquivalence_ι_comp h' hM hN) hP hM a.symm b.symm
  have key {N} {w : hoObj v ⟶ (hoPullback (sqrtSection e)).obj N}
      (hw : (hoPullback (sqrtSection e)).IsUniversalArrowTo w) :
      ∃ d, ∃ η : Edge v ((dmodPullback (sqrtSection e)).app _ d),
        IsUniversalArrow (dmodPullback (sqrtSection e)) η := by
    obtain ⟨d, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N
    obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq w
    exact ⟨d, η, isUniversalArrow_of_isUniversalArrowTo hG hX hS (small_horn_two 0) hw⟩
  exact key hu

/-- **A crystal on the gerbe is a direct summand** of the push-forward of its pullback along the
section. -/
theorem nonempty_retract_sqrtSection {Λ} (hΛ : IsLeftAdjoint Λ (dmodPullback (sqrtSection e)))
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Retract (hoObj F)
      (hoObj (Λ.app _ ((dmodPullback (sqrtSection e)).app _ F)))) := by
  have hG := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have hX := Prestack.quasicategory_qcoh X.deRham
  let C : SSet.QCat.{u + 1} := ⟨_, hX⟩
  let D : SSet.QCat.{u + 1} := ⟨_, hG⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := ObjectProperty.homMk Λ) (G := ObjectProperty.homMk (dmodPullback (sqrtSection e))) hΛ
  let A := adj.homotopyCategoryAdjunction
  let ε := A.counit.app (hoObj F)
  have : IsSplitEpi ((hoPullback (sqrtSection e)).map ε) :=
    ⟨⟨⟨A.unit.app _, A.right_triangle_components _⟩⟩⟩
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_sqrtSection e ε
  exact ⟨⟨s.section_, ε, s.id⟩⟩

end LanglandsStatement

end
