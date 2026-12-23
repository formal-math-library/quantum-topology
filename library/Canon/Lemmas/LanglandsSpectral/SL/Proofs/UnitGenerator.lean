import Canon.Lemmas.InfinityCat.Operators.Proofs.CompactUnitTransfer

/-!
# Endomorphisms of units and full faithfulness at an object

The endomorphisms of a unit of a symmetric monoidal infinity-category commute.  If `F` is a functor
and `X` an object whose endomorphisms commute, a bijection
`Hom(X, N) ≃ Hom(F X, F N)` natural in `N` is composition with an invertible endomorphism of
`F X`, so `F` itself is bijective on the morphisms out of `X`: no comparison of an abstract
natural bijection with the action of `F` is needed.

## Main results

* `LanglandsSpectral.bijective_map_of_natural_bijection`
* `LanglandsSpectral.unit_end_comm`
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

/-- **A natural bijection out of an object with commuting endomorphisms is the action of the
functor up to an automorphism.** -/
theorem bijective_map_of_natural_bijection {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] (F : C ⥤ D) {X : C} (hc : ∀ a b : X ⟶ X, a ≫ b = b ≫ a)
    (Φ : ∀ N, (X ⟶ N) → (F.obj X ⟶ F.obj N)) (hΦ : ∀ N, Function.Bijective (Φ N))
    (hnat : ∀ {N N'} (f : X ⟶ N) (g : N ⟶ N'), Φ N' (f ≫ g) = Φ N f ≫ F.map g) (N : C) :
    Function.Bijective (F.map : (X ⟶ N) → (F.obj X ⟶ F.obj N)) := by
  let e := Φ X (𝟙 X)
  have hΦe : ∀ {N} (f : X ⟶ N), Φ N f = e ≫ F.map f := fun f => by
    rw [← hnat, Category.id_comp]
  obtain ⟨g, hg⟩ := (hΦ X).2 (𝟙 _)
  rw [hΦe] at hg
  obtain ⟨b, hb⟩ := (hΦ X).2 (F.map g ≫ e)
  rw [hΦe] at hb
  have h₁ : e ≫ F.map (b ≫ g) = F.map g := by
    rw [F.map_comp, ← Category.assoc, hb, Category.assoc, hg, Category.comp_id]
  have h₂ : e ≫ F.map (g ≫ b) = F.map b := by
    rw [F.map_comp, ← Category.assoc, hg, Category.id_comp]
  have hbg : F.map b = F.map g := by rw [← h₂, hc g b, h₁]
  have hge : F.map g ≫ e = 𝟙 _ := by rw [← hb, hbg, hg]
  have hmap : ∀ f : X ⟶ N, F.map f = F.map g ≫ Φ N f := fun f => by
    rw [hΦe, ← Category.assoc, hge, Category.id_comp]
  refine ⟨fun f f' h => (hΦ N).1 ?_, fun φ => ?_⟩
  · rw [hΦe, hΦe, h]
  · obtain ⟨f, hf⟩ := (hΦ N).2 (e ≫ φ)
    exact ⟨f, by rw [hmap, hf, ← Category.assoc, hge, Category.id_comp]⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- **The endomorphisms of a unit commute.** -/
theorem unit_end_comm {o : (underlyingQCat C).obj _⦋0⦌} (ho : C.IsUnitObject o)
    (a b : (hoObj (X := underlyingSSet C) o) ⟶ hoObj (X := underlyingSSet C) o) :
    a ≫ b = b ≫ a := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit ho
  refine (underlyingToColours C).map_injective ?_
  have key : ∀ {M : Type u} [Category.{u} M] [MonoidalCategory M] (f g : 𝟙_ M ⟶ 𝟙_ M),
      f ≫ g = g ≫ f := fun f g => by
    have h₁ : f ▷ 𝟙_ _ = (ρ_ _).hom ≫ f ≫ (ρ_ _).inv := by simp
    have h₂ : 𝟙_ _ ◁ g = (ρ_ _).hom ≫ g ≫ (ρ_ _).inv := by
      rw [← unitors_equal, ← unitors_inv_equal]
      simp
    have h := whisker_exchange f g
    rw [h₁, h₂] at h
    simpa using h.symm
  refine ((underlyingToColours C).map_comp a b).trans
    (Eq.trans ?_ ((underlyingToColours C).map_comp b a).symm)
  exact (i.conj).injective ((i.conj_comp _ _).trans ((key _ _).trans (i.conj_comp _ _).symm))

end LanglandsSpectral

end
