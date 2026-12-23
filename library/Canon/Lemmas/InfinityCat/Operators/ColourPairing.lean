import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The duality pairing, from the monoidal homotopy categories to the homotopy categories

An object that represents, on monoidal homotopy categories, the maps from pushforwards to the
unit gives for every pushforward of infinity-categories a pairing with a unit object that is
bijective on all objects.

## Main results

* `InfinityCat.Operators.exists_pairing_of_colour`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D F)

/-- **The pairing on homotopy categories.** -/
theorem exists_pairing_of_colour {Γ} (adjπ : colourMap hf ⊣ Γ) {E} (ε : Γ.obj E ⟶ 𝟙_ _)
    (hε : ∀ c, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε)
    {O : (underlying C.proj : SSet.{u}) _⦋0⦌} (hO : C.IsUnitObject O)
    {ω : (underlying D.proj : SSet.{u}) _⦋0⦌} (i : colourAt D ω ≅ E)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) :
    ∃ ε' : hoObj (G.hom.app _ ω) ⟶ hoObj O, ∀ c : (underlying D.proj : SSet.{u}) _⦋0⦌,
      Function.Bijective fun g : hoObj c ⟶ hoObj ω =>
        (hoFunctor.map G.hom).toFunctor.map g ≫ ε' := by
  obtain ⟨u₀⟩ := nonempty_objColour_iso_unit hO
  let eX := (underlyingToColours D).asEquivalence
  let eY := (underlyingToColours C).asEquivalence
  let a₂ := (eY.toAdjunction.comp adjπ).comp eX.symm.toAdjunction
  let ι : eY.functor ⋙ colourMap hf ⋙ eX.inverse ≅ HoCat.functor (underlyingFunctor hf) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (underlyingToColoursIso hf) eX.inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eX.unitIso.symm ≪≫
      Functor.rightUnitor _
  let j : eX.functor ⋙ Γ ⋙ eY.inverse ≅ HoCat.functor G :=
    (a₂.ofNatIsoLeft ((Functor.associator _ _ _) ≪≫ ι)).rightAdjointUniq
      (Adjunction.homotopyCategoryAdjunction adj)
  let u₁ : eY.functor.obj (Truncated.HomotopyCategory.mk O) ≅ 𝟙_ _ := u₀
  let ε₀ : Γ.obj (eX.functor.obj (Truncated.HomotopyCategory.mk ω)) ⟶
      eY.functor.obj (Truncated.HomotopyCategory.mk O) := Γ.map i.hom ≫ ε ≫ u₁.inv
  let wX := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying D.proj : SSet.{u})) ω
  let oY := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) O
  refine ⟨(j.inv.app wX ≫ eY.inverse.map ε₀ ≫ eY.unitIso.inv.app oY :
    (HoCat.functor G).obj wX ⟶ oY), fun c => ?_⟩
  let cX := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying D.proj : SSet.{u})) c
  have h₁ : Function.Bijective fun g : cX ⟶ wX => Γ.map (eX.functor.map g) ≫ ε₀ := by
    let e : (cX ⟶ wX) ≃ (eX.functor.obj cX ⟶ E) :=
      (Functor.FullyFaithful.ofFullyFaithful eX.functor).homEquiv.trans i.homToEquiv
    have h := u₁.symm.homToEquiv.bijective.comp ((hε (eX.functor.obj cX)).comp e.bijective)
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp h
    simp [e, ε₀]
    exact Γ.map_comp_assoc _ _ _
  let E' : (Γ.obj (eX.functor.obj cX) ⟶ eY.functor.obj (Truncated.HomotopyCategory.mk O)) ≃
      ((HoCat.functor G).obj cX ⟶ Truncated.HomotopyCategory.mk O) :=
    (Functor.FullyFaithful.ofFullyFaithful eY.inverse).homEquiv.trans
      ((j.app cX).homFromEquiv.trans (eY.unitIso.app _).symm.homToEquiv)
  have h₂ : Function.Bijective fun g : cX ⟶ wX =>
      (HoCat.functor G).map g ≫ j.inv.app wX ≫ eY.inverse.map ε₀ ≫ eY.unitIso.inv.app oY := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp (E'.bijective.comp h₁)
    have hn := j.inv.naturality g
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    rw [reassoc_of% hn]
    simp [E']
    rfl
  exact h₂

end InfinityCat.Operators
