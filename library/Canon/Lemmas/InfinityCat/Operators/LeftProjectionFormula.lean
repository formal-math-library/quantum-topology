import Canon.Lemmas.CategoryTheory.Monoidal.StrictBaseChange
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.LanglandsSpectral.SL.LeftProjectionUniversal

/-!
# The left projection formula for equivalences and composites

A symmetric monoidal functor satisfies the left projection formula exactly when, in the monoidal
homotopy categories, universal arrows tensored with its values stay universal.  So the formula
does not depend on the chosen left adjoint, equivalences satisfy it, and it passes to composites.

## Main results

* `InfinityCat.Operators.satisfiesLeftProjectionFormula_iff`: the formula in homotopy categories.
* `InfinityCat.Operators.satisfiesLeftProjectionFormula_congr`: any left adjoint will do.
* `InfinityCat.Operators.satisfiesLeftProjectionFormula_of_isEquivalence`: equivalences.
* `InfinityCat.Operators.satisfiesLeftProjectionFormula_comp`: composites.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Let universal arrows tensored with values of the functor stay universal for two monoidal
functors.  They do for the composite if the second functor has universal arrows. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.whiskerRight_comp {C D E : Type*} [Category* C]
    [Category* D] [Category* E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Φ : C ⥤ D} {Ψ : D ⥤ E} {Θ : C ⥤ E} [Φ.Monoidal] [Ψ.Monoidal] [Θ.Monoidal] (e : Θ ≅ Φ ⋙ Ψ)
    [NatTrans.IsMonoidal e.hom] {A : E} {R B : C} {M : D} {σ : A ⟶ Ψ.obj M}
    (hσ : Ψ.IsUniversalArrowTo σ)
    (h : ∀ v : M ⟶ Φ.obj R, Φ.IsUniversalArrowTo v →
      Φ.IsUniversalArrowTo (v ▷ Φ.obj B ≫ μ Φ R B))
    (h' : Ψ.IsUniversalArrowTo (σ ▷ Ψ.obj (Φ.obj B) ≫ μ Ψ M (Φ.obj B))) {v : A ⟶ Θ.obj R}
    (hv : Θ.IsUniversalArrowTo v) : Θ.IsUniversalArrowTo (v ▷ Θ.obj B ≫ μ Θ R B) := by
  obtain ⟨η, hη⟩ := (hσ _).2 (v ≫ e.hom.app R)
  dsimp only at hη
  have hu : Φ.IsUniversalArrowTo η := (comp_iff hσ η).1 (hη ▸ (comp_iso_iff e v).2 hv)
  refine (comp_iso_iff e _).1 ?_
  have key : (v ▷ Θ.obj B ≫ μ Θ R B) ≫ e.hom.app (R ⊗ B) =
      (A ◁ e.hom.app B) ≫ (σ ▷ Ψ.obj (Φ.obj B) ≫ μ Ψ M (Φ.obj B)) ≫
        Ψ.map (η ▷ Φ.obj B ≫ μ Φ R B) := by
    rw [Category.assoc, NatTrans.IsMonoidal.tensor, comp_μ, Functor.map_comp, Category.assoc,
      ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hη]
    dsimp only [Functor.comp_obj]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
      whisker_exchange_assoc]
  rw [key, precomp_iff]
  exact (comp_iff h' _).2 (h η hu)

/-- Universal arrows tensored with the value at an object with a dual are universal. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.whiskerRight_of_exactPairing {C D : Type*}
    [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D] {Φ : C ⥤ D} [Φ.Monoidal]
    {A : D} {R B B' : C} [ExactPairing B B'] {v : A ⟶ Φ.obj R} (hv : Φ.IsUniversalArrowTo v) :
    Φ.IsUniversalArrowTo (v ▷ Φ.obj B ≫ μ Φ R B) := by
  let := Functor.Monoidal.mapExactPairing Φ B B'
  intro W
  refine (Function.Bijective.of_comp_iff'
    (tensorRightHomEquiv A (Φ.obj B) (Φ.obj B') (Φ.obj W)).bijective _).1 ?_
  have h : (tensorRightHomEquiv A (Φ.obj B) (Φ.obj B') (Φ.obj W)) ∘
      (fun φ : R ⊗ B ⟶ W => (v ▷ Φ.obj B ≫ μ Φ R B) ≫ Φ.map φ) =
      (Functor.Monoidal.μIso Φ W B').symm.homToEquiv ∘ (fun ψ : R ⟶ W ⊗ B' => v ≫ Φ.map ψ) ∘
        (tensorRightHomEquiv R B B' W) := by
    funext φ
    simp only [Function.comp_apply, tensorRightHomEquiv, Equiv.coe_fn_mk, Iso.homToEquiv_apply,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.map_comp, Category.assoc]
    rw [show η_ (Φ.obj B) (Φ.obj B') = ε Φ ≫ Φ.map (η_ B B') ≫ δ Φ B B' from rfl]
    simp only [Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  rw [h]
  exact (Equiv.bijective _).comp ((hv _).comp (Equiv.bijective _))

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g)

/-- **The left projection formula in homotopy categories**: universal arrows tensored with values
of the functor are universal. -/
theorem satisfiesLeftProjectionFormula_iff {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction L (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj ↔
      ∀ (A : Colours (isOperatorCategory_homotopyIndex D))
        (R B : Colours (isOperatorCategory_homotopyIndex C)) (v : A ⟶ (colourMap hf).obj R),
        (colourMap hf).IsUniversalArrowTo v →
          (colourMap hf).IsUniversalArrowTo (v ▷ (colourMap hf).obj B ≫ μ (colourMap hf) R B) :=
  ⟨fun h _ _ B _ hv =>
    LanglandsSpectral.isUniversalArrowTo_whiskerRight_of_leftProjectionFormula hf adj h hv B,
    satisfiesLeftProjectionFormula_of_isUniversalArrowTo hf adj⟩

/-- **Independence.**  If the left projection formula holds for one left adjoint, it holds for
all. -/
theorem satisfiesLeftProjectionFormula_congr {L L' : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction L (underlyingFunctor hf)) (adj' : Adjunction L' (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj ↔ SatisfiesLeftProjectionFormula hf adj' :=
  (satisfiesLeftProjectionFormula_iff hf adj).trans
    (satisfiesLeftProjectionFormula_iff hf adj').symm

/-- **Equivalences satisfy the left projection formula.** -/
theorem satisfiesLeftProjectionFormula_of_isEquivalence
    (h : InfinityCat.IsEquivalence (underlyingMap f hf.1))
    {L : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction L (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj := by
  have := isEquivalence_colourMap hf h
  refine satisfiesLeftProjectionFormula_of_isUniversalArrowTo hf adj fun A R B v hv W => ?_
  have := hv.isIso
  exact (asIso (v ▷ (colourMap hf).obj B ≫ μ (colourMap hf) R B)).homFromEquiv.symm.bijective.comp
    ⟨(colourMap hf).map_injective, (colourMap hf).map_surjective⟩

/-- **Dualisable objects.**  The left projection formula holds if all objects of the source are
dualisable. -/
theorem satisfiesLeftProjectionFormula_of_isDualisable
    (hC : ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌, IsDualisable C.proj x)
    {L : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction L (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj := by
  refine satisfiesLeftProjectionFormula_of_isUniversalArrowTo hf adj fun A R B v hv => ?_
  obtain ⟨b, ⟨i⟩⟩ := exists_iso_colourAt B
  obtain ⟨y, ⟨_⟩⟩ := isDualisable_iff_exactPairing.1 (hC b)
  have := exactPairingCongrLeft (Y := y) i.symm
  exact hv.whiskerRight_of_exactPairing (B' := y)

/-- **Composites.**  If two symmetric monoidal functors satisfy the left projection formula, so
does their composite. -/
theorem satisfiesLeftProjectionFormula_comp (hfg : IsSymmetricMonoidalFunctor C E (f ≫ g))
    {L : underlyingQCat D ⟶ underlyingQCat C} {adj : Adjunction L (underlyingFunctor hf)}
    {L' : underlyingQCat E ⟶ underlyingQCat D} {adj' : Adjunction L' (underlyingFunctor hg)}
    {L'' : underlyingQCat E ⟶ underlyingQCat C} (adj'' : Adjunction L'' (underlyingFunctor hfg))
    (h : SatisfiesLeftProjectionFormula hf adj) (h' : SatisfiesLeftProjectionFormula hg adj') :
    SatisfiesLeftProjectionFormula hfg adj'' := by
  rw [satisfiesLeftProjectionFormula_iff] at h h' ⊢
  intro A R B v hv
  have : NatTrans.IsMonoidal (colourMapComp hf hg hfg rfl).hom := by
    unfold colourMapComp
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have : NatTrans.IsMonoidal (colourMapComp hf hg hfg rfl).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (colourMapComp hf hg hfg rfl).inv)
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_colourAt A
  have hu : (colourMap hg).IsUniversalArrowTo (i.inv ≫ colourUnit hg adj' a) :=
    (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2 (isUniversalArrowTo_colourUnit hg adj' a)
  exact hu.whiskerRight_comp (colourMapComp hf hg hfg rfl).symm (fun w hw => h _ _ _ w hw)
    (h' _ _ _ _ hu) hv

end InfinityCat.Operators
