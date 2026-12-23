/-
Coherent labels along maps of Segal spaces.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PseudofunctorLift
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.UniverseMap
import Canon.FurtherNotions.CoherentPresentation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.CellEquivalence

/-!
# Coherent labels along maps of Segal spaces

A natural family of maps of 2-fold Segal spaces, possibly between two universes, that is an
equivalence of cells preserves and reflects coherence of labels: the cells that the cells of a
bicategory label are the values of a pseudofunctor exactly when their images are.

## Main results

* `Supplements.CoherentPresentation.isPseudofunctor_iff_of_isCellEquivalence`
-/

universe a b w' w u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace Supplements.CoherentPresentation

section Pseudofunctor

variable {n : ℕ} {V : NUpleSimplicialSpace.{a} (n + 2)} {V₁ : NUpleSimplicialSpace.{b} (n + 2)}
  {hV : IsNFoldSegal V} {hV₁ : IsNFoldSegal V₁}

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑]

/-- Cells of an n-fold Segal space that are labelled by the cells of a bicategory, as cells of its
homotopy 2-category. -/
noncomputable abbrev cellLabels (hV : IsNFoldSegal V) (obj : 𝓑 → V.Obj)
    (map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj)
    (map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
      (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj) :
    PrelaxFunctorStruct 𝓑 (HomotopyBicategory V hV) where
  obj a := ⟨obj a⟩
  map f := HomotopyBicategory.homMk (map f)
  map₂ η := twoMorphism (map₂ η)

variable {obj : 𝓑 → V.Obj} {map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj}
  {map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj}
  {obj₁ : 𝓑 → V₁.Obj} {map₁ : ∀ {a b : 𝓑}, (a ⟶ b) → (V₁.homSpace (obj₁ a) (obj₁ b)).Obj}
  {map₂₁ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V₁.homSpace (obj₁ a) (obj₁ b)).homSpace (map₁ f) (map₁ g)).Obj}

/-- The images of labelled cells are the cells with the same labels in the target. -/
theorem cellLabels_comp (T : UTrans V V₁) (hobj : ∀ a, T.obj (obj a) = obj₁ a)
    (hmap : ∀ {a b : 𝓑} (f : a ⟶ b), (T.homSpace (hobj a) (hobj b)).obj (map f) = map₁ f)
    (hmap₂ : ∀ {a b : 𝓑} {f g : a ⟶ b} (η : f ⟶ g),
      ((T.homSpace (hobj a) (hobj b)).homSpace (hmap f) (hmap g)).obj (map₂ η) = map₂₁ η) :
    (cellLabels hV obj map map₂).comp (T.homotopyBicategory hV hV₁).toPrelaxFunctorStruct =
      cellLabels hV₁ obj₁ map₁ map₂₁ := by
  obtain rfl : (fun a => T.obj (obj a)) = obj₁ := funext hobj
  obtain rfl : (fun a b f => (T.homSpace (hobj a) (hobj b)).obj (map f)) = @map₁ :=
    funext fun _ => funext fun _ => funext hmap
  obtain rfl : (fun a b f g η => ((T.homSpace (hobj a) (hobj b)).homSpace (hmap f) (hmap g)).obj
      (map₂ η)) = @map₂₁ :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext hmap₂
  refine congrArg (PrelaxFunctorStruct.mk ((cellLabels hV obj map map₂).comp
    (T.homotopyBicategory hV hV₁).toPrelaxFunctorStruct).toPrefunctor) ?_
  funext a b f g η
  exact T.homotopyBicategory_map₂ hV hV₁ (twoMorphism (map₂ η))

/-- A family that is bijective on the classes of 2-morphisms preserves and reflects that labelled
cells are the values of a pseudofunctor. -/
theorem exists_pseudofunctor_iff (T : UTrans V V₁)
    (hT : ∀ (x y : V.Obj) (f g : (V.homSpace x y).Obj), Function.Bijective
      ((T.homSpace (x₁ := T.obj x) (y₁ := T.obj y) rfl rfl).arrowHom f g).mapπ₀)
    (hobj : ∀ a, T.obj (obj a) = obj₁ a)
    (hmap : ∀ {a b : 𝓑} (f : a ⟶ b), (T.homSpace (hobj a) (hobj b)).obj (map f) = map₁ f)
    (hmap₂ : ∀ {a b : 𝓑} {f g : a ⟶ b} (η : f ⟶ g),
      ((T.homSpace (hobj a) (hobj b)).homSpace (hmap f) (hmap g)).obj (map₂ η) = map₂₁ η) :
    (∃ F : 𝓑 ⥤ᵖ HomotopyBicategory V hV, F.toPrelaxFunctorStruct = cellLabels hV obj map map₂) ↔
      ∃ F : 𝓑 ⥤ᵖ HomotopyBicategory V₁ hV₁,
        F.toPrelaxFunctorStruct = cellLabels hV₁ obj₁ map₁ map₂₁ := by
  have h := cellLabels_comp (hV := hV) (hV₁ := hV₁) T hobj hmap hmap₂
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F.comp (T.homotopyBicategory hV hV₁),
      (congrArg (·.comp (T.homotopyBicategory hV hV₁).toPrelaxFunctorStruct) hF).trans h⟩
  · rintro ⟨F, hF⟩
    exact Pseudofunctor.exists_toPrelaxFunctorStruct_eq (T.homotopyBicategory hV hV₁)
      (UTrans.bijective_homotopyBicategory_map₂ hV hV₁ hT) _ F (hF.trans h.symm)

end Pseudofunctor

/-- An equivalence of cells is bijective on the classes of 2-morphisms. -/
theorem _root_.BraidedDualizability.BrTensModel.Small.UTrans.IsCellEquivalence.bijective_mapπ₀
    {X : NUpleSimplicialSpace.{a} (0 + 2)} {Y : NUpleSimplicialSpace.{b} (0 + 2)} {T : UTrans X Y}
    (hT : T.IsCellEquivalence) (x y : X.Obj) (f g : (X.homSpace x y).Obj) :
    Function.Bijective
      ((T.homSpace (x₁ := T.obj x) (y₁ := T.obj y) rfl rfl).arrowHom f g).mapπ₀ := by
  have h := (hT.homSpace x y).homSpace f g
  refine ⟨fun p q e => ?_, fun r => ?_⟩
  · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
    exact h.isEquivalentObj_of_obj p q e
  · obtain ⟨r, rfl⟩ := SSet.π₀.mk_surjective r
    obtain ⟨p, hp⟩ := h.exists_obj r
    exact ⟨SSet.π₀.mk p, hp⟩

section Labels

variable {𝓑 : Type u'} [Bicategory.{w', w} 𝓑] {V : NUpleSimplicialSpace.{a} 2}
  {V₁ : NUpleSimplicialSpace.{b} 2} {hV : IsNFoldSegal V} {hV₁ : IsNFoldSegal V₁} {obj : 𝓑 → V.Obj}
  {map : ∀ {a b : 𝓑}, (a ⟶ b) → (V.homSpace (obj a) (obj b)).Obj}
  {map₂ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V.homSpace (obj a) (obj b)).homSpace (map f) (map g)).Obj}
  {obj₁ : 𝓑 → V₁.Obj} {map₁ : ∀ {a b : 𝓑}, (a ⟶ b) → (V₁.homSpace (obj₁ a) (obj₁ b)).Obj}
  {map₂₁ : ∀ {a b : 𝓑} {f g : a ⟶ b},
    (f ⟶ g) → ((V₁.homSpace (obj₁ a) (obj₁ b)).homSpace (map₁ f) (map₁ g)).Obj}

/-- **An equivalence of cells preserves and reflects that labelled cells are the values of a
pseudofunctor.** -/
theorem isPseudofunctor_iff_of_isCellEquivalence (T : UTrans V V₁) (hT : T.IsCellEquivalence)
    (hobj : ∀ a, T.obj (obj a) = obj₁ a)
    (hmap : ∀ {a b : 𝓑} (f : a ⟶ b), (T.homSpace (hobj a) (hobj b)).obj (map f) = map₁ f)
    (hmap₂ : ∀ {a b : 𝓑} {f g : a ⟶ b} (η : f ⟶ g),
      ((T.homSpace (hobj a) (hobj b)).homSpace (hmap f) (hmap g)).obj (map₂ η) = map₂₁ η) :
    IsPseudofunctor hV obj map map₂ ↔ IsPseudofunctor hV₁ obj₁ map₁ map₂₁ := by
  exact exists_pseudofunctor_iff (n := 0) (V := V) (V₁ := V₁) (hV := hV) (hV₁ := hV₁) (obj := obj)
    (obj₁ := obj₁) (map := by with_reducible_and_instances exact map)
    (map₂ := by with_reducible_and_instances exact map₂)
    (map₁ := by with_reducible_and_instances exact map₁)
    (map₂₁ := by with_reducible_and_instances exact map₂₁) T hT.bijective_mapπ₀ hobj
    (by with_reducible_and_instances exact hmap) (by with_reducible_and_instances exact hmap₂)

end Labels

end Supplements.CoherentPresentation
