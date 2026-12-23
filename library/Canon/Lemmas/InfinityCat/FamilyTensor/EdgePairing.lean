import Canon.Lemmas.CategoryTheory.FiberedCategory.PairingTransport
import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections
import Canon.Lemmas.InfinityCat.FamilyTensor.EdgeValues
import Canon.Lemmas.InfinityCat.ModuleUnit.RetractionSquare

/-!
# Values of pairings of sections along an edge

Let `e` be a pairing of global coCartesian sections of a family of symmetric monoidal
infinity-categories and let points of the values of one factor at the two ends of an edge form a
square with the arrows of the edge.  Then so do the maps to which the pairing sends them, the
sections over the interval being those over its start.

## Main results

* `InfinityCat.familyOver.comp_pointSections_eq`: restrictions to points factor.
* `InfinityCat.familyOver.pairingValue_valueArrow`: squares at the values of pairings.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Functor.LaxMonoidal (ε)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K L : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory P]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S}

/-- Restriction to a point factors through the restriction to a map through it. -/
theorem comp_pointSections_eq {h : K ⟶ P} {h' : L ⟶ P} {a : L ⟶ K}
    {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
    (hρ : IsRestriction hq f h h' a ρ) {c : P _⦋0⦌} {k : K _⦋0⦌} {l : L _⦋0⦌}
    (hl : a.app _ l = k)
    {r : (sectionsCategory hq f h).total ⟶ (pointSections hq f c).total}
    (hr : IsRestriction hq f h (SSet.const c) (SSet.const k) r)
    {s : (sectionsCategory hq f h').total ⟶ (pointSections hq f c).total}
    (hs : IsRestriction hq f h' (SSet.const c) (SSet.const l) s) :
    (ofSymMon hρ.isSymmetricMonoidalFunctor).comp (ofSymMon hs.isSymmetricMonoidalFunctor) =
      ofSymMon hr.isSymmetricMonoidalFunctor := by
  have h₀ : r = ρ ≫ s := hs.comp_eq_comp
    (hr.comp_proj.trans hρ.comp_proj.symm) (by
      rw [hr.family, hρ.family, ← comp_whiskerRight_assoc,
        const_comp, hl])
  subst h₀
  exact OperatorMap.ext' (SegalFibration.mapHo_comp ρ s).symm

/-- Restriction to the start of the interval is full on colours. -/
theorem full_colourFunctor_start {h : (Δ[1] : SSet.{u}) ⟶ P} {c : P _⦋0⦌}
    (hc : h.app _ (stdSimplex.obj₀Equiv.symm 0) = c)
    {s : (sectionsCategory hq f h).total ⟶ (pointSections hq f c).total}
    (hs : IsRestriction hq f h (SSet.const c)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) s) :
    (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
      (ofSymMon hs.isSymmetricMonoidalFunctor)).Full := by
  have hE := hs.isEquivalence_of_contraction (c := minMap)
    (lift_minMap_zero (𝟙 _)) (lift_minMap_one (𝟙 _)) (lift_zero_minMap (𝟙 _))
    (by rw [const_comp, hc])
  let C := sectionsCategory hq f h
  let D := pointSections hq f c
  have : (HoCat.functor (underlyingFunctor hs.isSymmetricMonoidalFunctor)).IsEquivalence :=
    isEquivalence_hoFunctor_map hE
  have hU := isEquivalence_underlyingToColours C
  have hU' := isEquivalence_underlyingToColours D
  have : (HoCat.functor (underlyingFunctor hs.isSymmetricMonoidalFunctor) ⋙
      underlyingToColours D).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this hU'
  have h₁ : (underlyingToColours C ⋙ colourFunctor (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex D)
        (ofSymMon hs.isSymmetricMonoidalFunctor)).IsEquivalence :=
    Functor.isEquivalence_of_iso (underlyingToColoursIso hs.isSymmetricMonoidalFunctor).symm
  exact (@Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (underlyingToColours C) _ hU h₁).full

variable {c d : P _⦋0⦌}
  {r : (sectionsCategory hq f (𝟙 P)).total ⟶ (pointSections hq f c).total}
  {r' : (sectionsCategory hq f (𝟙 P)).total ⟶ (pointSections hq f d).total}
  (hr : IsRestriction hq f (𝟙 P) (SSet.const c) (SSet.const c) r)
  (hr' : IsRestriction hq f (𝟙 P) (SSet.const d) (SSet.const d) r')

/-- **Squares at points give squares at the values of pairings along an edge.** -/
theorem pairingValue_valueArrow (t : Edge c d)
    {R M W : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 P)))}
    (e : R ⊗ M ⟶ W) :
    let G₀ := colourFunctor (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 P)))
      (isOperatorCategory_homotopyIndex _) (ofSymMon hr.isSymmetricMonoidalFunctor)
    let G₁ := colourFunctor (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 P)))
      (isOperatorCategory_homotopyIndex _) (ofSymMon hr'.isSymmetricMonoidalFunctor)
    let A := valueArrow hr hr' (h := 𝟙 P) rfl rfl t
    ∀ (v₀ : G₀.obj (𝟙_ _) ⟶ G₀.obj M) (v₁ : G₁.obj (𝟙_ _) ⟶ G₁.obj M),
      (pointValue hq f c).map v₀ ≫ A.app M = A.app (𝟙_ _) ≫ (pointValue hq f d).map v₁ →
      (∀ u u' : G₁.obj (𝟙_ _) ⟶ G₁.obj M,
        A.app (𝟙_ _) ≫ (pointValue hq f d).map u = A.app (𝟙_ _) ≫ (pointValue hq f d).map u' →
          u = u') →
      (pointValue hq f c).map (pairingValue (mapPairing G₀ e) (ε G₀ ≫ v₀)) ≫ A.app W =
        A.app R ≫ (pointValue hq f d).map (pairingValue (mapPairing G₁ e) (ε G₁ ≫ v₁)) := by
  intro G₀ G₁ A v₀ v₁ hv huniq
  let h : (Δ[1] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm t.edge
  let o₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let o₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have h0 : h.app _ o₀ = c := (yonedaEquiv_symm_app_vertex_zero _).trans t.src_eq
  have h1 : h.app _ o₁ = d := (yonedaEquiv_symm_app_vertex_one _).trans t.tgt_eq
  obtain ⟨ρ, hρ⟩ := exists_isRestriction (hq := hq) (f := f) (h := 𝟙 P) (h' := h) (a := h)
    (Category.comp_id _)
  obtain ⟨s₀, hs₀⟩ := exists_isRestriction (hq := hq) (f := f) (h := h)
    (h' := (SSet.const c : (Δ[0] : SSet.{u}) ⟶ P)) (a := SSet.const o₀) (by rw [const_comp, h0])
  obtain ⟨s₁, hs₁⟩ := exists_isRestriction (hq := hq) (f := f) (h := h)
    (h' := (SSet.const d : (Δ[0] : SSet.{u}) ⟶ P)) (a := SSet.const o₁) (by rw [const_comp, h1])
  have e₀ := comp_pointSections_eq hρ h0 hr hs₀
  have e₁ := comp_pointSections_eq hρ h1 hr' hs₁
  let t' : Edge o₀ o₁ := Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (stdSimplex.obj₀Equiv.injective (by rfl)) (stdSimplex.obj₀Equiv.injective (by rfl))
  have ht : h.app _ t'.edge = t.edge := by
    change h.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have := full_colourFunctor_start h0 hs₀
  have hm : ∀ {E E' E'' : Type u} [Category.{u} E] [Category.{u} E'] [Category.{u} E'']
      {P₁ : E ⥤ FinPtd.{u}} {P₂ : E' ⥤ FinPtd.{u}} {P₃ : E'' ⥤ FinPtd.{u}}
      (h₁ : IsOperatorCategory P₁) (h₂ : IsOperatorCategory P₂) (h₃ : IsOperatorCategory P₃)
      {R₁ : OperatorMap P₁ P₂} {R₂ : OperatorMap P₂ P₃} {R₃ : OperatorMap P₁ P₃}
      (e : R₁.comp R₂ = R₃),
      NatTrans.IsMonoidal ((colourFunctorComp h₁ h₂ h₃ R₁ R₂).symm ≪≫
        colourFunctorCongr h₁ h₃ e).hom := fun h₁ h₂ h₃ R₁ R₂ R₃ e =>
    inferInstanceAs (NatTrans.IsMonoidal
      ((colourFunctorComp h₁ h₂ h₃ _ _).inv ≫ (colourFunctorCongr h₁ h₃ e).hom))
  have := hm (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) e₀
  have := hm (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) e₁
  exact map_pairingValue_square
    (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
      (ofSymMon hρ.isSymmetricMonoidalFunctor))
    ((colourFunctorComp _ _ _ _ _).symm ≪≫ colourFunctorCongr _ _ e₀)
    ((colourFunctorComp _ _ _ _ _).symm ≪≫ colourFunctorCongr _ _ e₁)
    A (valueArrow hs₀ hs₁ h0 h1 t')
    (valueArrow_restriction hr hr' rfl rfl hρ (Category.comp_id _) hs₀ hs₁ h0 h1 e₀ e₁ t t' ht)
    e v₀ v₁ hv huniq

end InfinityCat.familyOver
