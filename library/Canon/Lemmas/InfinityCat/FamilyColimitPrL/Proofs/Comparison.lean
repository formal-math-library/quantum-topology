import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorPresentable
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CoconeFunctors
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.UniversalFunctors
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.FamilyCocone
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.ClassifiedFamily
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PresentedSections

/-!
# Colimits of families are colimits in the infinity-category of presentable infinity-categories

Let a coCartesian fibration be classified by a diagram in `InfinityCat.PrL`.  A map out of its total
space to a presentable infinity-category is a colimit of the family exactly when the cocone under
the diagram that it gives lies in `PrL` and is a colimit cocone there.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3 and Section 5.5.3.

## Main results

* `InfinityCat.isFamilyColimit_iff_isColimitCocone`: the comparison.
* `InfinityCat.exists_isFamilyColimit_iff`: the colimits of the family are those of the diagram.
* `InfinityCat.exists_classifying_diagram_prL`: over an infinity-category there is such a diagram.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open InfinityCat.BarRealization
open AdditionalLemmas.InfinityTwo (isInvertibleEdge_of_areNaturallyEquivalent)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

namespace InfinityCat

variable {R S : SSet.{u}} {p : R ⟶ S}

/-- Presentable infinity-categories have powers by simplices. -/
theorem IsPresentableCategory.ihom {E : SSet.{u}}
    (hE : IsPresentableCategory.{w} E) (n : ℕ) :
    IsPresentableCategory.{w} ((ihom Δ[n]).obj E) := by
  obtain ⟨_, hp⟩ := hE
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} n
  exact ⟨inferInstance, isPresentable_functors (fun n => inferInstance) hp⟩

section Subcategory

variable {q : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}} {e : catElements q ⟶ R}
  {L : CatObj.{u}}

/-- The cocone of a functor `i` out of the elements of a diagram of presentable infinity-categories
and cocontinuous functors is a colimit cocone in the subcategory of these exactly when restriction
along `i` is an equivalence from the cocontinuous functors. -/
theorem exists_isColimitCocone_mapCocone_iff
    (hq : Subcomplex.range q ≤ presentableSubcategory.{w, u})
    (hL : CoherentNerve.vertexOf (C := CatObj.{u}) L ∈ presentableSubcategory.{w, u}.obj (op ⦋0⦌))
    (i : catElements q ⟶ L.carrier) (hi : InvertsTransport q i) :
    (∃ c : SSet.uliftFunctor.{u + 1, u}.obj S ⊗ Δ[1] ⟶
        (presentableSubcategory.{w, u} : SSet.{u + 1}),
      c ≫ presentableSubcategory.ι = mapCocone q i hi ∧ IsColimitCocone c ⟨_, hL⟩) ↔
      (∀ s : S _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q s ≫ i)) ∧
        ∀ E : SSet.{u}, IsPresentableCategory.{w} E →
          IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} L.carrier E)
            (cocontinuousOnValues.{w} q E) := by
  have hrange := range_mapCocone_le_iff hq (mem_edgeSubcomplex_cocontinuousEdges_iff.1 hL) i hi
  obtain ⟨B, rfl⟩ : ∃ B, B ≫ presentableSubcategory.ι = q := ⟨_, Subcomplex.lift_ι q hq⟩
  have hcol := fun c hc => isColimitCocone_iff_isEquivalenceBetween (c := c)
    (fun E ⟨hE, h⟩ => ⟨hE, h.1⟩) (fun E hE => hE.ihom) i hi hL hc
  refine ⟨fun ⟨c, hc, h⟩ => ⟨hrange.1 (hc ▸ ?_), (hcol c hc).1 h⟩, fun h => ⟨Subcomplex.lift _
    (hrange.2 h.1), Subcomplex.lift_ι _ _, (hcol _ (Subcomplex.lift_ι _ _)).2 h.2⟩⟩
  rintro _ _ ⟨z, rfl⟩
  exact (c.app _ z).2

/-- A map out of a classified family is a colimit exactly when restriction of it to the elements of
the diagram is an equivalence from the cocontinuous functors. -/
theorem isFamilyColimit_iff_isEquivalenceBetween (he : IsClassifyingEquivalence q p e)
    (hq : Subcomplex.range q ≤ presentableSubcategory.{w, u})
    (hL : IsPresentableCategory.{w} L.carrier) (j : R ⟶ L.carrier) :
    IsFamilyColimit.{w} p j ↔ InvertsTransport q (e ≫ j) ∧
      (∀ s : S _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q s ≫ e ≫ j)) ∧
        ∀ E : SSet.{u}, IsPresentableCategory.{w} E →
          IsEquivalenceBetween ((pre (e ≫ j)).app E) (cocontinuousMaps.{w} L.carrier E)
            (cocontinuousOnValues.{w} q E) := by
  have hpre : ∀ E : SSet.{u}, (pre j).app E ≫ (pre e).app E = (pre (e ≫ j)).app E := fun E => by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  have hmaps : ∀ E : SSet.{u}, {x | SSet.PreservesSmallColimits.{w}
      ((homVertexEquiv L.carrier E).symm x)} = cocontinuousMaps.{w} L.carrier E := fun E =>
    Set.ext fun x => iff_of_eq
      (congrArg SSet.PreservesSmallColimits.{w} (homVertexEquiv_symm_eq_homOfVertex x))
  obtain ⟨h₁, h₂⟩ := he.range_le_iff.1 hq
  refine ⟨fun h => ?_, fun h => ⟨he.1, h₁, h₂, hL, ?_, fun E _ hE => ?_⟩⟩
  · obtain ⟨hj, hk⟩ := (he.isFamilyCocone_iff j).1 h.2.2.2.2.1
    refine ⟨hj, hk, fun E ⟨_, hE⟩ => ?_⟩
    rw [← hpre, ← hmaps]
    exact SatakeTheory.isEquivalenceBetween_comp (h.2.2.2.2.2 E hE)
      (he.isEquivalenceBetween_familyCocones E)
  · exact (he.isFamilyCocone_iff j).2 ⟨h.1, h.2.1⟩
  · have hU := h.2.2 E ⟨_, hE⟩
    rw [← hmaps] at hU
    refine SatakeTheory.isEquivalenceBetween_of_square (Φ := 𝟙 _) ((Category.id_comp _).trans
      (hpre E).symm) (SatakeTheory.isEquivalenceBetween_preimage_of_isIso (𝟙 _) fun _ => Iff.rfl)
      (he.isEquivalenceBetween_familyCocones E) hU fun x hx => ?_
    exact (congrArg (IsFamilyCocone.{w} p) (HigherCat.homVertexEquiv_symm_pre_app j E x)).mpr
      (((he.isFamilyCocone_iff j).2 ⟨h.1, h.2.1⟩).comp hx)

end Subcategory

variable {χ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ PrL.{w, u}}
  {e : catElements (χ ≫ PrL.inclusion) ⟶ R}

/-- A diagram in `PrL` consists of presentable infinity-categories and cocontinuous functors. -/
theorem range_comp_inclusion_le :
    Subcomplex.range (χ ≫ PrL.inclusion) ≤ presentableSubcategory.{w, u} := by
  obtain ⟨i, hi⟩ := exists_iso_prL.{w, u}
  rintro _ _ ⟨z, rfl⟩
  rw [← hi]
  exact (i.hom.app _ (χ.app _ z)).2

/-- **Colimits of families are colimits in `PrL`.** Let a coCartesian fibration be classified by a
diagram in `PrL`.  A map `j` out of its total space to a presentable infinity-category is a colimit
of the family exactly when the cocone under the diagram that it gives lies in `PrL` and is a colimit
cocone there. -/
theorem isFamilyColimit_iff_isColimitCocone
    (he : IsClassifyingEquivalence (χ ≫ PrL.inclusion) p e) (T : PresentableObj.{w, u})
    (j : R ⟶ T.carrier) :
    IsFamilyColimit.{w} p j ↔ ∃ (hj : InvertsTransport (χ ≫ PrL.inclusion) (e ≫ j))
      (c : SSet.uliftFunctor.{u + 1, u}.obj S ⊗ Δ[1] ⟶ PrL.{w, u}),
      c ≫ PrL.inclusion =
          @mapCocone _ _ (EnrichedFunctor.obj PresentableObj.forget T) (e ≫ j) hj ∧
        IsColimitCocone c (CoherentNerve.vertexOf T) := by
  obtain ⟨hT, h⟩ := exists_isColimitCocone_prL_iff.{w, u} T
  have hq := range_comp_inclusion_le (χ := χ)
  refine (isFamilyColimit_iff_isEquivalenceBetween
    (L := EnrichedFunctor.obj PresentableObj.forget T) he hq T.2 j).trans ?_
  refine exists_prop.symm.trans (exists_congr fun hj => ?_)
  exact (exists_isColimitCocone_mapCocone_iff hq hT (e ≫ j) hj).symm.trans (h _).symm

/-- **The colimits of a family are those of its diagram**: a presentable infinity-category is a
colimit of the family exactly when it is a colimit in `PrL` of the diagram that classifies it. -/
theorem exists_isFamilyColimit_iff (he : IsClassifyingEquivalence (χ ≫ PrL.inclusion) p e)
    (T : PresentableObj.{w, u}) :
    (∃ j : R ⟶ T.carrier, IsFamilyColimit.{w} p j) ↔
      ∃ c : SSet.uliftFunctor.{u + 1, u}.obj S ⊗ Δ[1] ⟶ PrL.{w, u}, ι₀ ≫ c = χ ∧
        IsColimitCocone c (CoherentNerve.vertexOf (C := PresentableObj.{w, u}) T) := by
  have hq := range_comp_inclusion_le (χ := χ)
  let L : CatObj.{u} := EnrichedFunctor.obj PresentableObj.forget T
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨c, hc, h⟩ => ?_⟩
  · obtain ⟨hj, c, hc, h⟩ := (isFamilyColimit_iff_isColimitCocone he T j).1 h
    exact ⟨c, (cancel_mono PrL.inclusion).1 ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hc).trans (ι₀_mapCocone _ _ hj))), h⟩
  · obtain ⟨hT, hD⟩ := exists_isColimitCocone_prL_iff.{w, u} T
    obtain ⟨c₁, hc₁, h₁⟩ := (hD _).1 ⟨c, rfl, h⟩
    obtain ⟨i, hi, h₂⟩ := exists_isColimitCocone_mapCocone (q := χ ≫ PrL.inclusion) (by
      rw [Category.assoc, hc₁, reassoc_of% hc]) hT rfl h₁
    obtain ⟨hk, hE⟩ := (exists_isColimitCocone_mapCocone_iff hq hT i hi).1 h₂
    obtain ⟨-, g, -, hX, -⟩ := he.2
    have k : AreNaturallyEquivalent i (e ≫ g ≫ i) :=
      (CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver hX).comp_right i
    refine ⟨g ≫ i, (isFamilyColimit_iff_isEquivalenceBetween (L := L) he hq T.2 _).2
      ⟨fun a ha => isInvertibleEdge_of_areNaturallyEquivalent k (hi a ha), fun s =>
        (preservesSmallColimits_iff_of_areNaturallyEquivalent (k.comp_left _)).1 (hk s),
        fun E hE' => ?_⟩⟩
    obtain ⟨_, -⟩ := id hE'
    exact FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent k.pre
      (fun _ _ => mem_cocontinuousOnValues_of_vertexIso) (hE E hE')

/-- **Families of presentable infinity-categories are diagrams in `PrL`**: a coCartesian fibration
over an infinity-category with presentable fibres and cocontinuous transport is classified by a
diagram in `PrL`. -/
theorem exists_classifying_diagram_prL [Quasicategory S] (hp : IsCoCartesianFibration p)
    (h₁ : ∀ s : S _⦋0⦌, IsPresentableCategory.{w} (fibre p s : SSet.{u}))
    (h₂ : ∀ (s t : S _⦋0⦌) (f : Edge s t) (G : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f G → SSet.PreservesSmallColimits.{w} G) :
    ∃ (χ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ PrL.{w, u})
      (e : catElements (χ ≫ PrL.inclusion) ⟶ R),
      IsClassifyingEquivalence (χ ≫ PrL.inclusion) p e := by
  obtain ⟨q, e, he⟩ := exists_isClassifyingEquivalence hp
  obtain ⟨i, hi⟩ := exists_iso_prL.{w, u}
  obtain ⟨χ, rfl⟩ : ∃ χ, χ ≫ PrL.inclusion = q :=
    ⟨Subcomplex.lift q (he.range_le_iff.2 ⟨h₁, h₂⟩) ≫ i.inv, by
      rw [Category.assoc, (Iso.inv_comp_eq i).2 hi.symm, Subcomplex.lift_ι]⟩
  exact ⟨χ, e, he⟩

end InfinityCat
