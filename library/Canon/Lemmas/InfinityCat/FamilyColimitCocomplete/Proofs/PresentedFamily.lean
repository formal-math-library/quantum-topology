import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Presentations
import Canon.InfinityCat.FamilyColimit
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.FamilyCocone
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.PresentableTensor.UniversalClass
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.CoCartesian

/-!
# Universal functors out of families with presented fibres

Let `q : Y ⟶ S` be a coCartesian fibration whose transport preserves small colimits, and
`i : X ⟶ Y` a part of it that is a coCartesian fibration over `S` and generates every fibre.  A
functor out of `Y` that preserves small colimits on the fibres and inverts coCartesian edges is
determined on `X`, and a functor on `X` extends exactly when it inverts coCartesian edges and
extends on every fibre.  If small sets of edges present the fibres, the free presentable
infinity-category on `X`, localised at the images of these edges and of the coCartesian ones,
receives the universal such functor.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3, Propositions 5.5.3.13 and 5.5.4.20.

## Main results

* `InfinityCat.isDeterminedOn_familyCocones`: functors determined on a generating part.
* `InfinityCat.exists_universal_of_presentedFibres`: the universal functor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open FurtherTheorems.FunctorFamilies

noncomputable section

namespace InfinityCat

variable {S X Y E P T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {i : X ⟶ Y}

/-- The functors out of a family that preserve small colimits on the fibres and invert the
coCartesian edges are the cocones under it. -/
theorem functorsWithin_cocontinuousMaps (q : Y ⟶ S) (E : SSet.{u}) :
    functorsWithin q {x | IsCoCartesianEdge q x}
        (fun s => cocontinuousMaps.{w} (fibre q s : SSet.{u}) E) =
      {G | IsFamilyCocone.{w} q (homOfVertex G)} := by
  refine Set.ext fun G => (and_congr ?_ (forall_congr' fun s => ?_)).trans and_comm
  · rw [CatTransfer.mem_invertingFunctors_iff, homVertexEquiv_symm_eq_homOfVertex]
    rfl
  · exact iff_of_eq (congrArg PreservesSmallColimits.{w} (homOfVertex_pre _ G))

variable [Quasicategory S] [Quasicategory X] [Quasicategory Y]

/-- **Cocones under a family are determined on a part that generates the fibres**, and the maps that
extend to them are found on the fibres. -/
theorem isDeterminedOn_familyCocones [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (hi : i ≫ q = p) (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    (htr : ∀ ⦃a b : S _⦋0⦌⦄ (f : Edge a b) (F : (fibre q a : SSet.{u}) ⟶ (fibre q b : SSet.{u})),
      IsAssociatedFunctor q f F → PreservesSmallColimits.{w} F)
    (hgen : ∀ s, IsGenerating.{w} (fibreMap i hi s)) :
    IsDeterminedOn i {G : ((ihom Y).obj E) _⦋0⦌ | IsFamilyCocone.{w} q (homOfVertex G)} ∧
      ∀ f : X ⟶ E, diagramVertex f ∈
          extendableMaps i {G : ((ihom Y).obj E) _⦋0⦌ | IsFamilyCocone.{w} q (homOfVertex G)} ↔
        (∀ e, IsCoCartesianEdge p e → E.IsInvertibleEdge (f.app _ e)) ∧
          ∀ s, diagramVertex ((fibre p s).ι ≫ f) ∈
            extendableMaps (fibreMap i hi s) (cocontinuousMaps.{w} (fibre q s : SSet.{u}) E) := by
  have := hq.1
  have := hp.1
  have : ∀ s, Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre q
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p
  let Q : ∀ s, Set (((ihom (fibre p s : SSet.{u})).obj E) _⦋0⦌) := fun s =>
    extendableMaps (fibreMap i hi s) (cocontinuousMaps.{w} (fibre q s : SSet.{u}) E)
  have hP : IsTransportClosed q fun s => cocontinuousMaps.{w} (fibre q s : SSet.{u}) E :=
    fun a b f F hF G hG G' e => preservesSmallColimits_of_areNaturallyEquivalent hE
      (PresentableObj.preservesSmallColimits_comp (htr f F hF) hG) e.symm
  have hQ : IsTransportClosed p Q := fun a b f F hF G hG G' e => by
    obtain ⟨x, hx, hxG⟩ := mem_extendableMaps_iff.1 hG
    obtain ⟨F', hF'⟩ := hq.exists_isAssociatedFunctor f
    refine mem_extendableMaps_iff.2 ⟨diagramVertex (F' ≫ homOfVertex x), ?_, ?_⟩
    · simp only [cocontinuousMaps, Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
      exact PresentableObj.preservesSmallColimits_comp (htr f F' hF') hx
    · rw [SSet.homOfVertex_diagramVertex_eq]
      refine natEquiv_of_areNaturallyEquivalent (.trans ?_ e.symm)
      have h₁ := (hF.areNaturallyEquivalent_comp_fibreMap hq i hi hc hF').comp_right
        (homOfVertex x)
      have h₂ := (areNaturallyEquivalent_of_natEquiv hxG).comp_left F
      rw [Category.assoc, Category.assoc] at h₁
      exact h₁.symm.trans h₂
  obtain ⟨r, hr, hre⟩ := isEquivalenceBetween_pre_of_coCartesian (E := E) hi hq hp hc hP hQ fun s =>
    ⟨toImageClosure _, toImageClosure_ι _, hgen s E hE⟩
  have hmem : ∀ G : ((ihom X).obj E) _⦋0⦌, G ∈ functorsWithin p {x | IsCoCartesianEdge p x} Q ↔
      LocalizationExistence.InvertsEdges (fun e => IsCoCartesianEdge p e) (homOfVertex G) ∧
        ∀ s, ((pre (fibre p s).ι).app E).app _ G ∈ Q s := fun G =>
    and_congr_left' (by rw [invertingFunctors_eq]; rfl)
  obtain ⟨h₁, h₂⟩ := isFullEmbedding_of_lift (f := restrictionOn i _) (fun a b hab ha => by
    rw [hmem] at ha ⊢
    exact ⟨LocalizationExistence.invertsEdges_of_iso hab.some ha.1, fun s =>
      mem_imageClosure_of_vertexIso (nonempty_hoIso_map _ hab) (ha.2 s)⟩) hr hre
  rw [← functorsWithin_cocontinuousMaps]
  refine ⟨h₁, fun f => ?_⟩
  rw [extendableMaps, h₂, hmem, homOfVertex_diagramVertex_eq]
  exact and_congr_right' (forall_congr' fun s => by rw [pre_app_diagramVertex])

/-- **The universal functor out of a family with presented fibres.** -/
theorem exists_universal_of_presentedFibres [Quasicategory P] [Small.{w} (S _⦋0⦌)]
    (hi : i ≫ q = p) (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    (htr : ∀ ⦃a b : S _⦋0⦌⦄ (f : Edge a b) (F : (fibre q a : SSet.{u}) ⟶ (fibre q b : SSet.{u})),
      IsAssociatedFunctor q f F → PreservesSmallColimits.{w} F)
    (hP : IsPresentable.{w} P) {y : X ⟶ P} (hy : IsGenerating.{w} y)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : X ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f)
    [Small.{w} (Set.range (y.app (op ⦋1⦌)))]
    (hfib : ∀ s, ∃ (Z : SSet.{u}) (z : (fibre p s : SSet.{u}) ⟶ Z) (V : Set (Z _⦋1⦌)),
      Small.{w} V ∧ IsPresentedBy.{w} (fibreMap i hi s) z (· ∈ V)) :
    ∃ (C : SSet.{u}) (_ : Quasicategory C) (b : Y ⟶ C), IsPresentable.{w} C ∧
      IsFamilyCocone.{w} q b ∧ ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          IsEquivalenceBetween ((pre b).app E) (cocontinuousMaps.{w} C E)
            {G | IsFamilyCocone.{w} q (homOfVertex G)} := by
  choose Z z V hV h using hfib
  have hP' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K P :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hP.1 hK
  choose Φ hΦ hΦy using fun s => (h s).extends_ P hP' ((fibre p s).ι ≫ y)
  let W : Set (P _⦋1⦌) := y.app _ '' {e | IsCoCartesianEdge p e} ∪
    Set.range fun a : Σ s, V s => (Φ a.1).app _ a.2.1
  have : Small.{w} (y.app (op ⦋1⦌) '' {e | IsCoCartesianEdge p e}) :=
    small_subset (Set.image_subset_range _ _)
  have : Small.{w} W := inferInstance
  have : Quasicategory (localSubcategory W : SSet.{u}) := quasicategory_fullSubcomplex _
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_localSubcategory_of_isPresentable hP W
  have hk := isPresentedBy_localSubcategory hP hy hext hL
  have hT := (hP.exists_isPresentable_localSubcategory W).choose_spec
  have hdet := fun (E : SSet.{u}) [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) =>
    isDeterminedOn_familyCocones hE hi hq hp hc htr fun s => (h s).generating
  suffices hkl : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        extendableMaps (y ≫ L) (cocontinuousMaps.{w} _ E) =
          extendableMaps i {G : ((ihom Y).obj E) _⦋0⦌ | IsFamilyCocone.{w} q (homOfVertex G)} by
    obtain ⟨b, hb, -, hu⟩ := exists_universal_of_isGenerating
      (fun E => {G | IsFamilyCocone.{w} q (homOfVertex G)}) hk.generating
      (fun K hK => hT.hasColimitsOfShape hK) (fun E _ hE => (hdet E hE).1)
      (fun E _ G H hG hH => by
        rw [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq] at hG ⊢
        exact hG.comp hH) hkl
    rw [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq] at hb
    exact ⟨_, inferInstance, b, hT, hb, hu⟩
  intro E _ hE
  ext v
  obtain ⟨f, rfl⟩ : ∃ f, diagramVertex f = v :=
    ⟨homOfVertex v, SSet.diagramVertex_homOfVertex_eq v⟩
  have hΦF : ∀ {F : P ⟶ E}, NatEquiv (y ≫ F) f → ∀ s,
      NatEquiv (z s ≫ Φ s ≫ F) ((fibre p s).ι ≫ f) := fun {F} e s => by
    have h₁ := natEquiv_comp_right (hΦy s) F
    rw [Category.assoc, Category.assoc] at h₁
    exact natEquiv_trans h₁ (natEquiv_comp_left _ e)
  rw [hk.mem_iff E hE, (hdet E hE).2]
  constructor
  · intro hf
    obtain ⟨F, hF, hFf⟩ := hext E hE f
    have hinv := hf F hF hFf
    refine ⟨fun e he => ?_, fun s => ((h s).mem_iff E hE _).2 fun G hG hGf => ?_⟩
    · exact invertsEdges_of_natEquiv (S := (IsCoCartesianEdge p ·)) hFf
        (fun e he => hinv _ (Or.inl ⟨e, he, rfl⟩)) e he
    · exact invertsEdges_of_natEquiv ((h s).free.natEquiv_of_comp hE
        (PresentableObj.preservesSmallColimits_comp (hΦ s) hF) hG
          (natEquiv_trans (hΦF hFf s) (natEquiv_symm hGf)))
        fun a ha => hinv _ (Or.inr ⟨⟨s, a, ha⟩, rfl⟩)
  · rintro ⟨hl, hr⟩ F hF hFf _ (⟨e, he, rfl⟩ | ⟨⟨s, a, ha⟩, rfl⟩)
    · exact invertsEdges_of_natEquiv (S := (IsCoCartesianEdge p ·)) (natEquiv_symm hFf) hl e he
    · exact ((h s).mem_iff E hE _).1 (hr s) (Φ s ≫ F)
        (PresentableObj.preservesSmallColimits_comp (hΦ s) hF) (hΦF hFf s) a ha

end InfinityCat
