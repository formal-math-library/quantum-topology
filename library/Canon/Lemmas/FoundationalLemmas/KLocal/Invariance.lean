import Canon.AlgebraicTopology.ModelCategory.KLocal
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Invariance of local objects

Being `K`-local depends only on the isomorphism class in the homotopy category of a fibrant
object. A map of `K` between `K`-local objects is invertible in the homotopy category, and a
fibrant terminal object is local for every class of maps.

## Main results

* `FoundationalLemmas.KLocal.of_weakEquivalence`: a fibrant object weakly equivalent to a local
  one is local.
* `FoundationalLemmas.KLocal.isIso_map`: a map of `K` between local objects is invertible in the
  homotopy category.
* `FoundationalLemmas.KLocal.of_isTerminal`: fibrant terminal objects are local for every class.
-/

universe w w' v u

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

variable {M : Type u} [Category.{v} M] [ModelCategory M] {Ho : Type w} [Category.{w'} Ho]
  {γ : M ⥤ Ho} [γ.IsLocalization (weakEquivalences M)] {K : MorphismProperty M}

/-- A fibrant object that is isomorphic to a local object in the homotopy category is local. -/
theorem of_iso_map_obj {Z Z' : M} [IsFibrant Z'] (e : γ.obj Z ≅ γ.obj Z') (h : IsKLocal K γ Z) :
    IsKLocal K γ Z' := by
  refine ⟨inferInstance, fun X Y f hf ↦ ?_⟩
  have : (fun g : γ.obj Y ⟶ γ.obj Z' ↦ γ.map f ≫ g) =
      (e.homToEquiv (Z := γ.obj X)) ∘ (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map f ≫ g) ∘
        (e.symm.homToEquiv (Z := γ.obj Y)) := by
    funext g; simp
  rw [this]
  exact (e.homToEquiv.bijective.comp ((h.2 f hf).comp e.symm.homToEquiv.bijective))

/-- A fibrant object weakly equivalent to a local object is local. -/
theorem of_weakEquivalence {Z Z' : M} [IsFibrant Z'] (w : Z ⟶ Z') [WeakEquivalence w]
    (h : IsKLocal K γ Z) : IsKLocal K γ Z' :=
  haveI : IsIso (γ.map w) :=
    Localization.inverts γ (weakEquivalences M) w (mem_weakEquivalences w)
  of_iso_map_obj (asIso (γ.map w)) h

/-- A map of `K` between local objects is invertible in the homotopy category. -/
theorem isIso_map {X Y : M} {f : X ⟶ Y} (hf : K f) (hX : IsKLocal K γ X)
    (hY : IsKLocal K γ Y) : IsIso (γ.map f) := by
  obtain ⟨g, hg⟩ := (hX.2 f hf).2 (𝟙 _)
  exact ⟨g, hg, (hY.2 f hf).1 (by simp only [← Category.assoc, hg]; simp)⟩

/-- A fibrant terminal object is local for every class of maps, as it stays terminal in the
homotopy category. -/
theorem of_isTerminal {Z : M} (hZ : IsTerminal Z) [IsFibrant Z] : IsKLocal K γ Z := by
  have : (weakEquivalences M).IsStableUnderProductsOfShape PEmpty.{1} :=
    MorphismProperty.IsStableUnderProductsOfShape.mk _ _ fun X₁ X₂ _ _ f _ ↦
      haveI : IsIso (Limits.Pi.map f) :=
        ⟨Pi.lift (fun j ↦ j.elim), Pi.hom_ext _ _ (fun j ↦ j.elim), Pi.hom_ext _ _ (fun j ↦ j.elim)⟩
      (weakEquivalences M).of_isIso _
  have := Localization.preservesProductsOfShape γ (weakEquivalences M) PEmpty.{1}
  have hT : IsTerminal (γ.obj Z) := hZ.isTerminalObj γ
  exact ⟨inferInstance, fun X Y f _ ↦
    ⟨fun a b _ ↦ hT.hom_ext a b, fun a ↦ ⟨hT.from _, hT.hom_ext _ _⟩⟩⟩

end FoundationalLemmas.KLocal
