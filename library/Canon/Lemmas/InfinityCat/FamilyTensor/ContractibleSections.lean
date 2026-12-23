import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.FamilyTensor.Restriction
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Sections over contractible parameters

Restriction of coCartesian sections to the centre of a contraction is an equivalence of the
underlying infinity-categories, so a section is dualisable if its value at the centre is.

## Main results

* `InfinityCat.fibreMap_rlp`: fibre maps of trivial fibrations are trivial fibrations.
* `InfinityCat.familyOver.IsRestriction.isEquivalence_of_contraction`
* `InfinityCat.familyOver.IsRestriction.exists_exactPairing_of_contraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

noncomputable section

namespace InfinityCat

/-- A fibre map of a trivial fibration is a trivial fibration. -/
theorem fibreMap_rlp {A B T : SSet.{u}} {e : A ⟶ B} {p : A ⟶ T} {r : B ⟶ T} (h : e ≫ r = p)
    (he : (monomorphisms SSet.{u}).rlp e) (t : T _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (fibreMap e h t) := fun {U V} i hi => by
  constructor
  intro k m w
  have := he i hi
  have hι : fibreMap e h t ≫ (fibre r t).ι = (fibre p t).ι ≫ e := Subcomplex.lift_ι _ _
  have sq : CommSq (k ≫ (fibre p t).ι) i e (m ≫ (fibre r t).ι) :=
    ⟨by rw [Category.assoc, ← hι, reassoc_of% w.w]⟩
  have hl : sq.lift ≫ p = SSet.const t := (congrArg (sq.lift ≫ ·) h.symm).trans (by
    rw [sq.fac_right_assoc, Category.assoc, fibre_ι_comp, comp_const])
  refine ⟨⟨Subcomplex.lift sq.lift (range_le_fibre _ _ _ hl), ?_, ?_⟩⟩
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, Subcomplex.lift_ι, sq.fac_left]
  · rw [← cancel_mono (fibre r t).ι, Category.assoc, hι, Subcomplex.lift_ι_assoc, sq.fac_right]

open SymmetricMonoidalInfinityCategory Operators in
/-- A symmetric monoidal equivalence reflects duals. -/
theorem exists_exactPairing_of_isEquivalence {C D : SymmetricMonoidalInfinityCategory.{u}}
    {F : C.total ⟶ D.total} (hF : IsSymmetricMonoidalFunctor C D F)
    (hE : IsEquivalence (underlyingFunctor hF).hom)
    (b : (underlying C.proj : SSet.{u}) _⦋0⦌)
    (hb : ∃ d, Nonempty (ExactPairing (colourAt D ((underlyingFunctor hF).hom.app _ b)) d)) :
    ∃ d, Nonempty (ExactPairing (colourAt C b) d) := by
  let G := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hF)
  have : (HoCat.functor (underlyingFunctor hF)).IsEquivalence := isEquivalence_hoFunctor_map hE
  have hU := isEquivalence_underlyingToColours C
  have hU' := isEquivalence_underlyingToColours D
  have : (HoCat.functor (underlyingFunctor hF) ⋙ underlyingToColours D).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this hU'
  have : (underlyingToColours C ⋙ G).IsEquivalence :=
    Functor.isEquivalence_of_iso (underlyingToColoursIso hF).symm
  have : G.IsEquivalence :=
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (underlyingToColours C) G hU this
  obtain ⟨d, ⟨p⟩⟩ := hb
  let : ExactPairing (G.obj (colourAt C b)) d := p
  let := exactPairingCongrRight (X := G.obj (colourAt C b)) (G.objObjPreimageIso d)
  exact ⟨G.objPreimage d, ⟨ExactPairing.ofFullyFaithful G _ _⟩⟩

namespace familyOver.IsRestriction

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S} {h : K ⟶ P} {h' : (Δ[0] : SSet.{u}) ⟶ P}
  {v₀ : K _⦋0⦌}
  {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
  (hρ : IsRestriction hq f h h' (SSet.const v₀) ρ) {c : K ⊗ Δ[1] ⟶ K}
  (hc₀ : ι₀ ≫ c = SSet.const v₀) (hc₁ : ι₁ ≫ c = 𝟙 K)
  (hcv : CartesianMonoidalCategory.lift (SSet.const v₀) (𝟙 Δ[1]) ≫ c = SSet.const v₀)

include hρ hc₀ hc₁ hcv

/-- Restriction to the centre of a contraction is an equivalence. -/
theorem isEquivalence_of_contraction (hh : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ h = h') :
    IsEquivalence (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom := by
  subst hh
  have := quasicategory_tensor_NFin S
  let G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}
  let G' := ((SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ h) ▷ NFin.{u} ≫ f ▷ NFin.{u}
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g := CartesianMonoidalCategory.lift (SSet.const v₀ : NFin.{u} ⟶ K) (𝟙 NFin.{u}) ≫ G
  have hg : CartesianMonoidalCategory.lift (SSet.const o : NFin.{u} ⟶ Δ[0]) (𝟙 NFin.{u}) ≫ G' =
      g := by
    simp only [G', G, g, lift_whiskerRight_assoc, const_comp,
      const_app_vertex]
  have sq : IsPullback (pullback.fst q g) (pullback.snd q g) q g := IsPullback.of_hasPullback _ _
  obtain ⟨e, eπ, et, he⟩ :=
    hq.1.exists_evaluation_trivialFibration_of_contraction (g := G) hc₀ hc₁ hcv sq
  obtain ⟨e', eπ', et', he'⟩ := hq.1.exists_evaluation_trivialFibration_of_contraction (g := G')
    (v₀ := o) (c := fst _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (t := pullback.fst q g) (π := pullback.snd q g) (by rw [hg]; exact sq)
  have hρe : ρ ≫ e' = e := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, et', et]
      change ρ ≫ CartesianMonoidalCategory.lift (SSet.const o) (𝟙 _) ≫ familiesMap q G' =
        CartesianMonoidalCategory.lift (SSet.const v₀) (𝟙 _) ≫ familiesMap q G
      rw [comp_lift_const_assoc (A := (Δ[0] : SSet.{u})) o ρ, hρ.family,
        lift_whiskerRight_assoc, const_comp, const_app_vertex]
    · rw [Category.assoc, eπ', eπ]
      exact hρ.comp_proj
  have hY := hq.1.of_isPullback sq
  have : InnerFibration (pullback.snd q g) := hY.1
  have : Quasicategory (fibre (pullback.snd q g) (NFin.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have hE : ∀ {A : SSet.{u}} {p : A ⟶ NFin.{u}} (d : A ⟶ pullback q g)
      (hd : d ≫ pullback.snd q g = p), (monomorphisms SSet.{u}).rlp d →
      Quasicategory (fibre p (NFin.pt 1) : SSet.{u}) →
      IsEquivalence (fibreMap d hd (NFin.pt 1)) := fun d hd hdt _ =>
    isEquivalence_of_trivialFibration _ fun n => fibreMap_rlp hd hdt _ _ (monomorphisms.infer_property _)
  have h₁ := hE e eπ he (quasicategory_fibre_proj (sectionsCategory hq f h) _)
  have h₂ := hE e' eπ' he' (quasicategory_fibre_proj
    (sectionsCategory hq f ((SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ h)) _)
  refine h₂.of_comp_right ((congrArg IsEquivalence ?_).mpr h₁)
  rw [← cancel_mono (fibre (pullback.snd q g) (NFin.pt 1)).ι]
  simp only [Category.assoc, fibreMap, Subcomplex.lift_ι]
  rw [← hρe]
  exact congrArg (· ≫ e') (underlyingMap_ι ρ hρ.isSymmetricMonoidalFunctor.1)

/-- A section with dualisable value at the centre of a contraction is dualisable. -/
theorem exists_exactPairing_of_contraction
    (hh : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ h = h')
    (b : (underlying (sectionsCategory hq f h).proj : SSet.{u}) _⦋0⦌)
    (hb : ∃ d, Nonempty (ExactPairing (colourAt (sectionsCategory hq f h')
      ((underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom.app _ b)) d)) :
    ∃ d, Nonempty (ExactPairing (colourAt (sectionsCategory hq f h) b) d) := by
  exact exists_exactPairing_of_isEquivalence hρ.isSymmetricMonoidalFunctor
    (hρ.isEquivalence_of_contraction hc₀ hc₁ hcv hh) b hb

end familyOver.IsRestriction

end InfinityCat
