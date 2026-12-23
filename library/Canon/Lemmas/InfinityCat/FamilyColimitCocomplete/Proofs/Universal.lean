import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.FibrationUniversal
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.CompactSubfamily
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.PresentedFamily
import Canon.Lemmas.InfinityCat.FamilyColimitUnique
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.PresentableTensor.SourceEquivalence
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FullEmbeddings

/-!
# Colimits of presentable infinity-categories and cocomplete targets

Let `q : R ⟶ S` be a small family of presentable infinity-categories whose transport preserves small
colimits.  Its colimit in `Pr^L` has the universal property for all targets with small colimits, not
just for the presentable ones.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3, Propositions 5.5.3.13 and 5.5.4.20.

## Main results

* `InfinityCat.exists_universal_familyCocone`: a universal cocone.
* `InfinityCat.IsFamilyColimit.isEquivalenceBetween`: every colimit is universal.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityCat.BarRealization (preservesSmallColimits_isEquivalence_comp_iff)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

noncomputable section

namespace InfinityCat

/-- A functor equivalent to a cocone under a family is a cocone under it. -/
theorem IsFamilyCocone.of_areNaturallyEquivalent {S R E : SSet.{u}} {q : R ⟶ S} [Quasicategory R]
    [Quasicategory E] {F G : R ⟶ E} (hF : IsFamilyCocone.{w} q F)
    (h : AreNaturallyEquivalent F G) : IsFamilyCocone.{w} q G :=
  ⟨fun s => (preservesSmallColimits_iff_of_areNaturallyEquivalent (h.comp_left _)).1 (hF.1 s),
    fun e he => (invertsEdge_iff G e).2 (invertsEdges_of_natEquiv (S := (IsCoCartesianEdge q ·))
      (natEquiv_of_areNaturallyEquivalent h) (fun e he => (invertsEdge_iff F e).1 (hF.2 e he))
        e he)⟩

variable {S R : SSet.{w + 1}} {q : R ⟶ S} [Quasicategory S]

/-- **A universal cocone for all targets with small colimits.** -/
theorem exists_universal_familyCocone (hS : ∀ n, Small.{w} (S.obj n))
    (hq : IsCoCartesianFibration q)
    (hfib : ∀ s : S _⦋0⦌, ∃ _ : (fibre q s : SSet.{w + 1}).Quasicategory,
      IsPresentable.{w} (fibre q s : SSet.{w + 1}))
    (htr : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{w + 1}) ⟶ fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T) :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (b : R ⟶ C), IsPresentable.{w} C ∧
      IsFamilyCocone.{w} q b ∧ ∀ (E : SSet.{w + 1}) [Quasicategory E],
        (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          IsEquivalenceBetween ((pre b).app E) (cocontinuousMaps.{w} C E)
            {G | IsFamilyCocone.{w} q (homOfVertex G)} := by
  have := hq.1
  have : Quasicategory R := quasicategory_of_innerFibration q
  obtain ⟨P, hP, ⟨J, hJ, ρ, hρ⟩, hpres⟩ := exists_presented_subfamily hq hS hfib htr
  obtain ⟨hJq, hX, g, h₁, h₂⟩ := id hρ
  have hg : IsEquivalence g := ⟨hX, hJq, ρ, h₂.symm, h₁.symm⟩
  obtain ⟨F, _, y, hF, hy, hext⟩ := exists_free_presentable.{w, w + 1} J
  have := hJ (op ⦋1⦌)
  have : Small.{w} (Set.range ((g ≫ y).app (op ⦋1⦌))) :=
    small_subset (s := Set.range (y.app (op ⦋1⦌))) (by rintro _ ⟨x, rfl⟩; exact ⟨g.app _ x, rfl⟩)
  have := hS (op ⦋0⦌)
  refine exists_universal_of_presentedFibres rfl hq (isCoCartesianFibration_fullSubfamily hq hP)
    (fun e he => isCoCartesianEdge_of_fullSubfamily hq hP he) (fun a b f T hT => htr a b f T hT) hF
    (hy.comp_of_isEquivalence hg) (fun E _ hE f => ?_) fun s => ?_
  · obtain ⟨G, hG, e⟩ := hext E hE (ρ ≫ f)
    exact ⟨G, hG, (Category.assoc g y G).symm ▸ (natEquiv_comp_iff
      (natEquiv_of_areNaturallyEquivalent h₁.symm) (natEquiv_of_areNaturallyEquivalent h₂)).2 e⟩
  · obtain ⟨D, Z, -, -, φ, z, V, hφ, hV, h⟩ := hpres s
    exact ⟨Z, _, V, hV, (h.of_comp_isEquivalence hφ).choose_spec⟩

/-- **Colimits in `Pr^L` are universal for all targets with small colimits.** -/
theorem IsFamilyColimit.isEquivalenceBetween (hS : ∀ n, Small.{w} (S.obj n))
    {C E : SSet.{w + 1}} {j : R ⟶ C} (hj : IsFamilyColimit.{w} q j) [Quasicategory E]
    (hE : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsEquivalenceBetween ((pre j).app E) (cocontinuousMaps.{w} C E)
      {G | IsFamilyCocone.{w} q (homOfVertex G)} := by
  have := hj.1.1
  have : Quasicategory R := quasicategory_of_innerFibration q
  obtain ⟨C', _, b, hC', hb, hu⟩ := exists_universal_familyCocone hS hj.1 hj.2.1 hj.2.2.1
  have hb' : IsFamilyColimit.{w} q b := by
    refine ⟨hj.1, hj.2.1, hj.2.2.1, ⟨inferInstance, hC'⟩, hb, fun E _ hE => ?_⟩
    have h := hu E fun K hK => hE.hasColimitsOfShape hK
    simp only [cocontinuousMaps, ← homVertexEquiv_symm_eq_homOfVertex] at h
    exact h
  obtain ⟨f, hf, hfe, e⟩ := hb'.exists_isEquivalence hj
  have := hfe.2.1
  refine FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_pre (natEquiv_of_areNaturallyEquivalent e) E))
    (fun x y hxy hx => ?_) (BarExistence.isEquivalenceBetween_pre_comp
      (BarExistence.isEquivalenceBetween_pre hfe (fun F => ?_) fun h hF => ?_) (hu E hE))
  · have h := areNaturallyEquivalent_homOfVertex hxy
    rw [homVertexEquiv_symm_eq_homOfVertex, homVertexEquiv_symm_eq_homOfVertex] at h
    exact hx.of_areNaturallyEquivalent h
  · exact (preservesSmallColimits_isEquivalence_comp_iff hfe F).symm
  · exact preservesSmallColimits_of_areNaturallyEquivalent hE hF h

end InfinityCat
