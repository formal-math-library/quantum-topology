import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOfDescent
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.PresentableBase
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.FamilyColimitUnique
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The right adjoint of a colimit of a family gives all Cartesian sections

Let `p : R ⟶ J` be a small family of presentable infinity-categories and colimit preserving
transports, and let `τ : R ⟶ E` be a colimit of it in `Pr^L`.  If `(p, τ)` has a right adjoint over
`J` with Cartesian values, then the sections that it gives are all Cartesian sections: the
infinity-category of these is a colimit too, and colimits are unique.

## Main results

* `InfinityCat.Adjunction.isEquivalence_right`
* `InfinityCat.exists_isEquivalence_cartesianSections`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

attribute [local instance] Adjunction.quasicategory_obj

/-- The right adjoint of an equivalence is an equivalence. -/
theorem Adjunction.isEquivalence_right {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (h : IsEquivalence F.hom) : IsEquivalence G.hom := by
  have : (HoCat.functor F).IsEquivalence := h.isEquivalence_mapHomotopyCategory
  have ha := adj.isAdjointEquivalence_of_isEquivalence_functor
  exact ⟨D.property, C.property, F.hom,
    AreNaturallyEquivalent.symm ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, ha.2⟩,
    AreNaturallyEquivalent.symm ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, ha.1⟩⟩

variable {B : Type u} [Category.{0} B]

/-- Maps to the nerve of a category agree when they agree on edges. -/
theorem hom_ext_of_iso_nerve {J : SSet.{u}} (φ : J ≅ nerve B) ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ J⦄
    (h : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) : f = g :=
  (cancel_mono φ.hom).1 (nerve_hom_ext_of_edges fun z => congrArg (φ.hom.app _) (h z))

variable {J R E : SSet.QCat.{u}} {p : R.obj ⟶ J.obj} [InnerFibration p]

/-- **The Cartesian sections are the sections given by the right adjoint of a colimit.** -/
theorem exists_isEquivalence_cartesianSections (φ : J.obj ≅ nerve B)
    (hJ : ∀ n, Small.{w} (J.obj.obj n)) {τ : R ⟶ E}
    {C : SSet.{u}} {j₀ : R.obj ⟶ C} {γ : C ⟶ E.obj} (hj₀ : IsFamilyColimit.{w} p j₀)
    (hγ : IsEquivalence γ) (hτ : AreNaturallyEquivalent τ.hom (j₀ ≫ γ))
    {G : timesQCat J E ⟶ R}
    {adjF : Adjunction (ObjectProperty.homMk (lift p τ.hom) : R ⟶ timesQCat J E) G}
    (hadj : adjF.IsOver p (fst J.obj E.obj))
    (hcart : ∀ e : (J.obj ⊗ E.obj : SSet.{u}) _⦋1⦌, E.obj.IsInvertibleEdge e.2 →
      SSet.IsCartesianEdge p (G.hom.app _ e)) :
    ∃ Gc : E.obj ⟶ (cartesianSections p : SSet.{u}), IsEquivalence Gc ∧
      J.obj ◁ Gc ≫ MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 J.obj) fun _ => True).ι) = G.hom := by
  obtain ⟨-, hG, hu, hc, -⟩ := hadj
  obtain ⟨hp, hfib, htr, ⟨_, hCp⟩, -⟩ := id hj₀
  have hE : IsPresentable.{w} E.obj := hγ.isPresentable_iff.1 hCp
  have hS := hom_ext_of_iso_nerve φ
  have : Small.{w} B := by
    have := hJ (op ⦋0⦌)
    exact small_of_injective (f := fun b => φ.inv.app (op ⦋0⦌) (nerveEquiv.symm b)) fun b b' h =>
      nerveEquiv.symm.injective ((mono_iff_injective (φ.inv.app (op ⦋0⦌))).1 inferInstance h)
  obtain ⟨hC, hval⟩ := exists_isPresentable_cartesianSections_of_iso φ
    (CategoryTheory.Equivalence.refl (C := B)) hp hfib htr
  have hr := hasRightAdjointTransport_of_presentable hp hfib htr
  -- the Cartesian sections are a colimit
  obtain ⟨j, adj, hu', hc', hinv, hfa⟩ := exists_leftAdjoint_cartesianSectionsEval hp hr hval
  have hjc : IsFamilyCocone.{w} p j.hom := by
    refine ⟨fun s => ?_, fun e he => (isInvertibleEdge_iff_edge _).2 (hinv e he)⟩
    obtain ⟨hD, -⟩ := hfib s
    obtain ⟨a⟩ := hfa s hD
    exact fun K _ q c hq => a.mapsToColimit hq
  have hj : IsFamilyColimit.{w} p j.hom := by
    refine isFamilyColimit_cartesianSections hS hp hfib htr hC hjc adj rfl
      uncurry_cartesianSections_comp hu' hc' (fun E hE => hE.hasColimitsOfShape hJ)
      (fun E hE L hL => (preservesSmallColimits_iff _).1 hL _ hJ) fun E F hE hF => ?_
    obtain ⟨G, adjF, hG, hu', hc', hcart⟩ := exists_rightAdjoint_over_of_fibres hp F
      (fun e he => (isInvertibleEdge_iff_edge _).1 (hF.2 e he)) fun s => by
        obtain ⟨hD, hs⟩ := hfib s
        obtain ⟨σ, -, ha⟩ := exists_section_terminalPart
          (hasTerminalArrows_of_preservesSmallColimits hs hE (hF.1 s))
        exact ⟨hD, _, ha⟩
    exact ⟨G, adjF, hG, hu', hc', fun y e => hcart ((lift (𝟙 J.obj) (SSet.const y)).app _ e)
      (ComplementaryLemmas.isInvertibleEdge_snd_lift_const y e)⟩
  -- the extension of `τ` and its right adjoint
  have hcart' : ∀ (y : E.obj _⦋0⦌) (e : J.obj _⦋1⦌),
      SSet.IsCartesianEdge p ((lift (𝟙 J.obj) (SSet.const y) ≫ G.hom).app _ e) := fun y e =>
    hcart ((lift (𝟙 J.obj) (SSet.const y)).app _ e)
      (ComplementaryLemmas.isInvertibleEdge_snd_lift_const y e)
  obtain ⟨L, Gc, a, hGc⟩ := exists_leftAdjoint_extension hS (hE.hasColimitsOfShape hJ) τ adjF hG hu
    hc hcart'
  obtain ⟨a'⟩ := a.nonempty_timesLeft J
  obtain ⟨b⟩ := Adjunction.nonempty_comp adj a'
  have eF : (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat J (cartesianSectionsQCat p)) ≫
      (ObjectProperty.homMk (J.obj ◁ L.hom) :
        timesQCat J (cartesianSectionsQCat p) ⟶ timesQCat J E) =
        (ObjectProperty.homMk (lift p (j.hom ≫ L.hom)) : R ⟶ timesQCat J E) :=
    InducedCategory.hom_ext (lift_whiskerLeft _ _ _)
  have eG : (ObjectProperty.homMk (J.obj ◁ Gc.hom) :
      timesQCat J E ⟶ timesQCat J (cartesianSectionsQCat p)) ≫
        (ObjectProperty.homMk (MonoidalClosed.uncurry ((cartesianSections p).ι ≫
          (sectionsWith p (𝟙 J.obj) fun _ => True).ι))) = G :=
    InducedCategory.hom_ext hGc
  have h := ((eF ▸ eG ▸ b : Adjunction
    (ObjectProperty.homMk (lift p (j.hom ≫ L.hom)) : R ⟶ timesQCat J E) G)
      ).areNaturallyEquivalent_of_rightAdjoint adjF
  have hjL : AreNaturallyEquivalent (j.hom ≫ L.hom) τ.hom :=
    (congrArg₂ AreNaturallyEquivalent (lift_snd p (j.hom ≫ L.hom)) (lift_snd p τ.hom)).mp
      (h.comp_right (snd J.obj E.obj))
  -- uniqueness of colimits
  obtain ⟨f, hf, hfe, hjf⟩ := hj.exists_isEquivalence hj₀
  have hfγ := hfe.comp hγ
  have hL : AreNaturallyEquivalent L.hom (f ≫ γ) :=
    hj.areNaturallyEquivalent_of_comp hE (fun K _ q c hq => a.mapsToColimit hq)
      hfγ.preservesSmallColimits (by
        have := (hjL.trans hτ).trans (hjf.comp_right γ).symm
        rwa [Category.assoc] at this)
  exact ⟨Gc.hom, a.isEquivalence_right (hfγ.of_areNaturallyEquivalent hL.symm), hGc⟩

end InfinityCat

end
