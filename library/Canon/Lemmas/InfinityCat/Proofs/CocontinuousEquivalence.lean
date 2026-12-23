import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.EquivalenceCriterion
import Canon.Lemmas.InfinityCat.Proofs.AdjunctionUnit
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Cocontinuous functors that are equivalences

A functor between quasicategories that preserves the colimits of a class of shapes, is fully
faithful out of a set of objects that generates its source, and has image generating its target
under these colimits, is an equivalence.  The functor is replaced by an inner fibration; the
objects that are initial over it include the generators and are closed under colimits, so they
are all objects; then its essential image is closed under colimits.  No adjoint is needed.

## Main results

* `InfinityCat.isUniversalArrow_id_of_isHomotopyEquivalence`: where a functor induces
  equivalences of mapping spaces, the identity is a universal arrow.
* `InfinityCat.isInitialOver_of_isUniversalArrow_id`: an object at which an inner fibration is
  fully faithful is initial over it.
* `InfinityCat.preservesColimitsOfShape_of_isEquivalence`: equivalences preserve colimits.
* `InfinityCat.isEquivalence_of_generated_of_fullyFaithful`: the criterion.
* `InfinityCat.isEquivalence_of_generated_of_universalArrows`: the criterion for a functor over a
  base carrying universal arrows at generators to universal arrows.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- The action of a functor on mapping spaces is a comparison map of an identity arrow. -/
theorem isComparisonMap_id_mapSpaceMap [Quasicategory C] (G : D ⟶ C) (x y : D _⦋0⦌) :
    IsComparisonMap G (Edge.id (G.app _ x)) y (mapSpaceMap G x y) := by
  refine (isComparisonMap_iff _).2 ?_
  have he : edgeCls (Edge.id (G.app _ x)) (SSet.mapSpace D x y) = 𝟙 _ := constCls_id _ _
  rw [he, Category.id_comp]
  refine congrArg Truncated.HomotopyCategory.homMk
    (Truncated.Edge.ext (congrArg TwoCells.funSimplex ?_))
  rw [MapSpace.family_id]
  exact (whiskerRight_mapSpaceMap_eval G x y).symm

/-- Where a functor induces equivalences of mapping spaces, the identity is a universal arrow. -/
theorem isUniversalArrow_id_of_isHomotopyEquivalence [Quasicategory C] (G : D ⟶ C) {x : D _⦋0⦌}
    (h : ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G x y)) :
    IsUniversalArrow G (Edge.id (G.app _ x)) :=
  fun y => ⟨_, isComparisonMap_id_mapSpaceMap G x y, h y⟩

/-- If a map of mapping spaces composed after a homotopy equivalence is a homotopy equivalence,
it is one. -/
theorem MapSpace.isHomotopyEquivalence_of_comp_left [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {a a' : D _⦋0⦌} {b b' : E _⦋0⦌} {c c' : C _⦋0⦌}
    {f : SSet.mapSpace D a a' ⟶ SSet.mapSpace E b b'}
    {k : SSet.mapSpace E b b' ⟶ SSet.mapSpace C c c'}
    (hf : InfinityFoundations.IsHomotopyEquivalence f)
    (hfk : InfinityFoundations.IsHomotopyEquivalence (f ≫ k)) :
    InfinityFoundations.IsHomotopyEquivalence k := by
  obtain ⟨f', hf₁, hf₂⟩ := (isHomotopyEquivalence_iff _).1 hf
  obtain ⟨g, hg₁, hg₂⟩ := (isHomotopyEquivalence_iff _).1 hfk
  refine (isHomotopyEquivalence_iff _).2 ⟨g ≫ f, ?_, ?_⟩
  · have e₁ : MapSpace.cls (f' ≫ f ≫ k ≫ g ≫ f) = MapSpace.cls (k ≫ g ≫ f) := by
      simpa only [Category.assoc, Category.id_comp] using cls_comp_eq hf₂ (k ≫ g ≫ f)
    have e₂ : MapSpace.cls (f' ≫ f ≫ k ≫ g ≫ f) = MapSpace.cls (f' ≫ f) := by
      simpa only [Category.assoc, Category.id_comp] using comp_cls_eq (cls_comp_eq hg₁ f) f'
    exact e₁.symm.trans (e₂.trans hf₂)
  · simpa only [Category.assoc] using hg₂

/-- A vertex at which the identity arrow is a universal arrow to an inner fibration is initial
over it. -/
theorem isInitialOver_of_isUniversalArrow_id [Quasicategory C] [Quasicategory D] (q : D ⟶ C)
    [InnerFibration q] {x : D _⦋0⦌} (h : IsUniversalArrow q (Edge.id (q.app _ x))) :
    IsInitialOver q x := by
  intro n σ τ hστ hσx
  let c := q.app _ x
  let v := underObjects.ofEdge (Edge.id c : Edge c (q.app _ x))
  let v' := (underObjects.toArrowsUnder q c).app _ v
  have hv : IsStronglyInitial v := underObjects.isStronglyInitial_of_isUniversalArrow h
  have hv'c : (underObjects.base (𝟙 C) c).app _ v' = c := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underObjects.isPullback_toArrowsUnder q c).w (op ⦋0⦌)) v).trans ?_
    exact congrArg (q.app _) (underObjects.base_ofEdge _)
  have hv' : IsStronglyInitial v' := by
    have hc : v' = underObjects.ofEdge (G := 𝟙 C) (d := c) (Edge.id c) := by
      refine SSet.yonedaEquiv.symm.injective (underObjects.hom_ext ?_ ?_)
      · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, const_comp, const_comp,
          hv'c]
        exact congrArg SSet.const (underObjects.base_ofEdge (G := 𝟙 C) (d := c) (Edge.id c)).symm
      · rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, underObjects.homotopy_comp,
          underObjects.toArrowsUnder, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
          Category.comp_id, underObjects.homotopy_const_ofEdge, SSet.yonedaEquiv_symm_zero]
        exact (underObjects.homotopy_const_ofEdge (G := 𝟙 C) (d := c) (Edge.id c) _).symm
    rw [hc]
    refine underObjects.isStronglyInitial_of_isUniversalArrow
      (isUniversalArrow_id_of_isHomotopyEquivalence (𝟙 C) (x := c) fun y => ?_)
    have : mapSpaceMap (𝟙 C) c y = 𝟙 _ := by
      refine mapSpace_hom_ext ((whiskerRight_mapSpaceMap_eval (𝟙 C) c y).trans ?_)
      rw [Category.comp_id]
      exact ((congrArg (· ≫ mapSpaceEval C c y) (MonoidalCategory.id_whiskerRight _ _)).trans
        (Category.id_comp _)).symm
    rw [this]
    exact (MapSpace.isHomotopyEquivalence_iff _).2
      ⟨𝟙 _, congrArg MapSpace.cls (Category.comp_id _), congrArg MapSpace.cls (Category.comp_id _)⟩
  have := underObjects.quasicategory (𝟙 C) c
  have sq' := underObjects.isPullback_toArrowsUnder q c
  have : InnerFibration (underObjects.toArrowsUnder q c) :=
    ⟨MorphismProperty.of_isPullback sq'.flip (mem_innerFibrations q)⟩
  have hinit : IsInitialOver (underObjects.toArrowsUnder q c) v := hv.isInitialOver hv'
  -- the simplex of the base, as a family of arrows out of its first vertex
  have hτ₀ : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = c := by
    have := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ (boundaryVertex n 0)) hστ
    exact this.symm.trans (congrArg (q.app _) hσx)
  have sq : CommSq (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ underObjects (𝟙 C) c)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1])
      (underObjects.base (𝟙 C) c) τ := ⟨by rw [const_comp, const_comp, hτ₀, hv'c]⟩
  have := leftAnodyne_vertexZero (n + 1) _ (underObjects.leftFibrations_base (𝟙 C) c)
  let w := sq'.lift (∂Δ[n + 1].ι ≫ sq.lift) σ (by rw [Category.assoc, sq.fac_right, hστ])
  have hw : w.app _ (boundaryVertex n 0) = v := by
    have h₁ : (underObjects.toArrowsUnder q c).app _ (w.app _ (boundaryVertex n 0)) = v' := by
      have e := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => SSet.yonedaEquiv φ) sq.fac_left
      rw [SSet.yonedaEquiv_const, const_comp, SSet.yonedaEquiv_const] at e
      exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app _ (boundaryVertex n 0))
        (sq'.lift_fst _ _ _)).trans e
    have h₂ : (underObjects.base q c).app _ (w.app _ (boundaryVertex n 0)) =
        (underObjects.base q c).app _ v :=
      (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app _ (boundaryVertex n 0))
        (sq'.lift_snd _ _ _)).trans (hσx.trans (underObjects.base_ofEdge _).symm)
    refine SSet.yonedaEquiv.symm.injective (sq'.hom_ext ?_ ?_)
    · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, const_comp, const_comp, h₁]
    · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, const_comp, const_comp, h₂]
  obtain ⟨l, hl, hlT⟩ := hinit n w sq.lift (sq'.lift_fst _ _ _) hw
  refine ⟨l ≫ underObjects.base q c, ?_, ?_⟩
  · rw [← Category.assoc, hl, sq'.lift_snd]
  · rw [Category.assoc, ← sq'.w, ← Category.assoc, hlT, sq.fac_right]

/-- An equivalence of quasicategories preserves the colimits of every shape. -/
theorem preservesColimitsOfShape_of_isEquivalence [hD : Quasicategory D] [hC : Quasicategory C]
    {F : D ⟶ C} (hF : IsEquivalence F) (K : SSet.{u}) : PreservesColimitsOfShape K F := by
  let D₁ : SSet.QCat.{u} := ⟨D, hD⟩
  let C₁ : SSet.QCat.{u} := ⟨C, hC⟩
  obtain ⟨G, hG, -⟩ := exists_adjoints_of_isEquivalence (C := D₁) (D := C₁)
    (Φ := ObjectProperty.homMk F) hF
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ G).2 hG
  exact fun h x hh => adj.isColimitCocone_comp hh

/-- **The criterion.**  Let `F` preserve the colimits of shapes in `W`, which exist in its
source.  If `F` is an equivalence on mapping spaces out of the objects in `S`, these generate
the source under the colimits and their images generate the target, then `F` is an equivalence. -/
theorem isEquivalence_of_generated_of_fullyFaithful [Quasicategory C] [Quasicategory D]
    (F : D ⟶ C) (W : SSet.{u} → Prop)
    (hD : ∀ K, W K → HasColimitsOfShape K D) (hF : ∀ K, W K → PreservesColimitsOfShape K F)
    (S : Set (D _⦋0⦌))
    (hS : ∀ s ∈ S, ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F s y))
    (hgenD : ∀ P : D _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x)
    (hgenC : ∀ P : C _⦋0⦌ → Prop, (∀ s ∈ S, P (F.app _ s)) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x) :
    IsEquivalence F := by
  obtain ⟨E, j, q, hE, hq, hj, hjsurj, rfl⟩ := exists_innerFibration_factorisation F
  have hgood : ∀ x, IsInitialOver q (j.app _ x) := by
    refine hgenD (fun x => IsInitialOver q (j.app _ x)) (fun s hs => ?_) fun K h x hK hh hk => ?_
    · refine isInitialOver_of_isUniversalArrow_id q
        (isUniversalArrow_id_of_isHomotopyEquivalence q fun e => ?_)
      obtain ⟨y, rfl⟩ := hjsurj e
      refine MapSpace.isHomotopyEquivalence_of_comp_left
        (isFullyFaithful_iff.1 hj.isFullyFaithful s y) ?_
      rw [← mapSpaceMap_comp]
      exact hS s hs y
    · refine (preservesColimitsOfShape_of_isEquivalence hj K h x hh).isInitialOver ?_ fun k => hk k
      rw [Category.assoc]
      exact hF K hK h x hh
  have hgood' : ∀ e, IsInitialOver q e := fun e => by
    obtain ⟨x, rfl⟩ := hjsurj e
    exact hgood x
  -- the essential image
  let Q : Set (C _⦋0⦌) := {c | ∃ d, ∃ e : Edge ((j ≫ q).app _ d) c, IsInvertibleEdge e}
  have hqQ : ∀ e : E _⦋0⦌, q.app _ e ∈ Q := fun e => by
    obtain ⟨d, rfl⟩ := hjsurj e
    exact ⟨d, Edge.id _, isInvertibleEdge_id _⟩
  let r : E ⟶ (fullSubcomplex C Q : SSet.{u}) := Subcomplex.lift q (range_le_fullSubcomplex _ hqQ)
  have hr : r ≫ (fullSubcomplex C Q).ι = q := Subcomplex.lift_ι _ _
  have : InnerFibration r := by
    refine ⟨fun A B i hi => ⟨fun {f g} sq => ?_⟩⟩
    have hlp := (mem_innerFibrations q) i hi
    have sq₂ : CommSq f i q (g ≫ (fullSubcomplex C Q).ι) := ⟨by rw [← hr, reassoc_of% sq.w]⟩
    refine ⟨⟨⟨sq₂.lift, sq₂.fac_left, ?_⟩⟩⟩
    rw [← cancel_mono (fullSubcomplex C Q).ι, Category.assoc, hr, sq₂.fac_right]
  have hre : IsEquivalence (j ≫ r) := by
    refine hj.comp (isEquivalence_of_isInitialOver_of_essSurj r (P := Set.univ)
      (fun e _ n σ τ hστ hσ => ?_) (fun e => ⟨e, trivial, Edge.id e, isInvertibleEdge_id e⟩) ?_)
    · obtain ⟨l, hl, hlq⟩ := hgood' e n σ (τ ≫ (fullSubcomplex C Q).ι)
        (by rw [← hr, reassoc_of% hστ]) hσ
      exact ⟨l, hl, by rw [← cancel_mono (fullSubcomplex C Q).ι, Category.assoc, hr, hlq]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨d, e, he⟩ := (vertex_mem_fullSubcomplex_iff c).1 hc
      let e' : (fullSubcomplex C Q : SSet.{u}) _⦋1⦌ :=
        ⟨e.edge, mem_fullSubcomplex_of_edge e (hqQ (j.app _ d))
          ((vertex_mem_fullSubcomplex_iff c).1 hc)⟩
      refine ⟨j.app _ d, trivial, Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), ?_⟩
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e') rfl
        (isInvertibleEdge_fullSubcomplex e' (isInvertibleEdge_of_edge_eq (f := e) rfl he))
  have hQ : ∀ c, c ∈ Q := by
    refine hgenC (· ∈ Q) (fun s _ => ⟨s, Edge.id _, isInvertibleEdge_id _⟩)
      fun K h x hK hh hk => ?_
    let p : K ⟶ (fullSubcomplex C Q : SSet.{u}) :=
      Subcomplex.lift (ι₀ ≫ h) (range_le_fullSubcomplex _ hk)
    obtain ⟨_, hQC, s, -, hs⟩ := hre
    obtain ⟨h', y, hy₀, hy⟩ := hD K hK (p ≫ s)
    have hne : AreNaturallyEquivalent ((p ≫ s) ≫ j ≫ q) (ι₀ ≫ h) := by
      have := (hs.comp_left p).comp_right (fullSubcomplex C Q).ι
      simpa only [p, Category.assoc, hr, Category.id_comp, Subcomplex.lift_ι] using this
    obtain ⟨m⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 hne
    obtain ⟨i⟩ := (hF K hK h' y hy).nonempty_iso_of_isIso hh
      (by rw [← Category.assoc ι₀ h', hy₀]) rfl m
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    exact ⟨y, e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance)⟩
  have hι : IsEquivalence (fullSubcomplex C Q).ι :=
    isEquivalence_fullSubcomplex_ι fun c => ⟨c, hQ c, Edge.id c, isInvertibleEdge_id c⟩
  simpa only [Category.assoc, hr] using hre.comp hι

/-- **Comparison over a base.**  Let `F` preserve the colimits of shapes in `W`, which exist in
its source, and let `p` be a functor out of its target.  If the objects in `S` carry universal
arrows to `F ≫ p` that are universal arrows to `p` as well, generate the source and have images
generating the target, then `F` is an equivalence. -/
theorem isEquivalence_of_generated_of_universalArrows {X : SSet.{u}} [Quasicategory C]
    [Quasicategory D] [Quasicategory X] (F : D ⟶ C) (p : C ⟶ X) (W : SSet.{u} → Prop)
    (hD : ∀ K, W K → HasColimitsOfShape K D) (hF : ∀ K, W K → PreservesColimitsOfShape K F)
    (S : Set (D _⦋0⦌))
    (hS : ∀ s ∈ S, ∃ (x : X _⦋0⦌) (η : Edge x (p.app _ (F.app _ s))),
      IsUniversalArrow p η ∧ IsUniversalArrow (d := s) (F ≫ p) η)
    (hgenD : ∀ P : D _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x)
    (hgenC : ∀ P : C _⦋0⦌ → Prop, (∀ s ∈ S, P (F.app _ s)) →
      (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), W K → IsColimitCocone h x →
        (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) → ∀ x, P x) :
    IsEquivalence F := by
  refine isEquivalence_of_generated_of_fullyFaithful F W hD hF S (fun s hs y => ?_) hgenD hgenC
  obtain ⟨x, η, h, h'⟩ := hS s hs
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap (η := η) (η' := η) rfl h h' y

end InfinityCat
