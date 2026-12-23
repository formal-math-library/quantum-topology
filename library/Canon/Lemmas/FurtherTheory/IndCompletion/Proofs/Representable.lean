import Canon.Bridge.Proofs.InfinityCat.EquivalenceStronglyInitial
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableIso
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.Proofs.CompositionTensor
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.InfinityCat.TruthValuesPresentable

/-!
# Representable presheaves are the values of a Yoneda embedding

Representability of a presheaf, read off its elements, passes along equivalences of presheaves.
Hence, for a small infinity-category, the representable presheaves are exactly the presheaves
equivalent to a value of a Yoneda embedding.

## Main results

* `FurtherTheory.IndCompletion.isRepresentable_of_isInvertibleEdge`
* `FurtherTheory.IndCompletion.isRepresentable_iff_exists_isInvertibleEdge`
* `FurtherTheory.IndCompletion.mem_indCategory_iff_forall_of_isYonedaEmbedding`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat InfinityFoundations

namespace FurtherTheory.IndCompletion

variable {C : SSet.{w + 1}} [Quasicategory C]

omit [Quasicategory C] in
/-- An invertible edge of presheaves makes the maps that they are naturally equivalent. -/
theorem areNaturallyEquivalent_homOfVertex' {F G : (presheaves.{w} C) _⦋0⦌} (g : Edge G F)
    (hg : IsInvertibleEdge g) :
    AreNaturallyEquivalent (homOfVertex G) (homOfVertex F) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hg
  have h := InfinityCat.areNaturallyEquivalent_homOfVertex (Y := C.op) (a := G) (b := F)
    ⟨⟨Truncated.HomotopyCategory.homMk g.toTruncated,
      Truncated.HomotopyCategory.homMk I.inv.toTruncated,
      (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _),
      (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _)⟩⟩
  exact h

/-- A presheaf equivalent to a representable one is representable: the elements of equivalent
presheaves are equivalent over the opposite of the source, and equivalences detect initial
objects. -/
theorem isRepresentable_of_isInvertibleEdge {F G : (presheaves.{w} C) _⦋0⦌} (g : Edge G F)
    (hg : IsInvertibleEdge g) (hG : presheaves.IsRepresentable G) :
    presheaves.IsRepresentable F := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have hn : AreNaturallyEquivalent (homOfVertex G) (homOfVertex F) :=
    areNaturallyEquivalent_homOfVertex' g hg
  let π := pointedSpacesProjection.{w}
  have hπ : IsCoCartesianFibration π :=
    isCoCartesianFibration_of_leftFibrations leftFibrations_pointedSpacesProjection
  obtain ⟨e, he, -⟩ := hπ.exists_isEquivalenceOver_of_areNaturallyEquivalent hn
    (IsPullback.of_hasPullback (homOfVertex G) π).flip
    (IsPullback.of_hasPullback (homOfVertex F) π).flip
  obtain ⟨a, b, hba, hab⟩ := exists_classifiedFibration_elements G
  obtain ⟨a', b', hba', hab'⟩ := exists_classifiedFibration_elements F
  let iG : presheaves.elements G ≅ classifiedFibration (homOfVertex G) := ⟨a, b, hab, hba⟩
  let iF : presheaves.elements F ≅ classifiedFibration (homOfVertex F) := ⟨a', b', hab', hba'⟩
  have : Quasicategory (pullback (homOfVertex G) π) := by
    have := (hπ.of_isPullback (IsPullback.of_hasPullback (homOfVertex G) π).flip).1
    exact quasicategory_of_innerFibration (pullback.fst (homOfVertex G) π)
  have : Quasicategory (pullback (homOfVertex F) π) := by
    have := (hπ.of_isPullback (IsPullback.of_hasPullback (homOfVertex F) π).flip).1
    exact quasicategory_of_innerFibration (pullback.fst (homOfVertex F) π)
  obtain ⟨-, -, s, hes, hse⟩ := id (IsEquivalenceOver.isEquivalence he)
  have hsE : IsEquivalence s := ⟨inferInstance, inferInstance, e, hse.symm, hes.symm⟩
  obtain ⟨v, hv⟩ := hG
  have : Quasicategory (classifiedFibration (homOfVertex G)) := ‹Quasicategory (pullback _ _)›
  have : Quasicategory (presheaves.elements G) := quasicategory_of_iso iG.symm
  have hv' : IsStronglyInitial (iG.hom.app _ v) :=
    (@isStronglyInitial_app_iff_of_isIso _ _ iG.hom (Iso.isIso_hom iG) v).2 (isStronglyInitial_of_isHomInitial hv)
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent hes (iG.hom.app _ v)
  obtain ⟨ε, hε⟩ := exists_isInvertibleEdge_of_iso (a := iG.hom.app _ v)
    (b := s.app _ (e.app _ (iG.hom.app _ v))) i
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hε
  have hi : IsStronglyInitial (e.app _ (iG.hom.app _ v)) :=
    isStronglyInitial_of_isEquivalence hsE (hv'.of_invStruct I)
  exact ⟨iF.inv.app _ (e.app _ (iG.hom.app _ v)), IsStronglyInitial.isHomInitial
    ((@isStronglyInitial_app_iff_of_isIso _ _ iF.inv (Iso.isIso_inv iF) _).2 hi)⟩

/-- **The representable presheaves on a small infinity-category are exactly the presheaves
equivalent to a value of a Yoneda embedding.** -/
theorem isRepresentable_iff_exists_isInvertibleEdge [∀ n, Small.{w} (C.obj n)]
    {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j) {F : (presheaves.{w} C) _⦋0⦌} :
    presheaves.IsRepresentable F ↔
      ∃ (c : C _⦋0⦌) (g : Edge (j.app _ c) F), IsInvertibleEdge g := by
  refine ⟨exists_isInvertibleEdge_of_isRepresentable hj, fun ⟨c, g, hg⟩ ↦ ?_⟩
  exact isRepresentable_of_isInvertibleEdge g hg (isRepresentable_app_of_isYonedaEmbedding hj c)

/-- **The Ind-category is the closure of the image of a Yoneda embedding under small filtered
colimits.** -/
theorem mem_indCategory_iff_forall_of_isYonedaEmbedding [∀ n, Small.{w} (C.obj n)]
    {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {F : (presheaves.{w} C) _⦋0⦌} :
    F ∈ (indCategory C κ hκ).obj (op ⦋0⦌) ↔
      ∀ P : (presheaves.{w} C) _⦋0⦌ → Prop, (∀ c, P (j.app _ c)) →
        (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} C)
          (d : (coconeSpace p) _⦋0⦌), IsCardinalFiltered κ K → IsColimitCocone d →
            (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex d)) →
        P F := by
  refine ⟨fun h P hP hcl ↦ ?_, fun h f P hP hcl ↦ ?_⟩
  · have h' := h (𝟙 _) P (fun G hG ↦ ?_) hcl
    · rwa [op_id, Functor.map_id_apply] at h'
    obtain ⟨c, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
    have := SSet.kanComplexNerve_isQuasicategory.{w}
    have : Quasicategory C.op := JoyalHorn.quasicategory_op
    obtain ⟨d, hd, rfl⟩ := exists_isColimitCocone_point hg
    have : ∀ n, Subsingleton ((Δ[0] : SSet.{w + 1}).obj n) := fun n ↦
      ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine hcl _ (fun n ↦ inferInstance) _ d (isCardinalFiltered_point _) hd fun k ↦ ?_
    rw [SSet.const_app_vertex]
    exact hP c
  · rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
      Functor.map_id_apply]
    exact h P (fun c ↦ hP _ (isRepresentable_app_of_isYonedaEmbedding hj c)) hcl

end FurtherTheory.IndCompletion
