import Canon.CategoryTheory.Tricategory.Gray

/-!
# Strict functors of Gray categories that are bijections

## Main definitions

* `FurtherTheory.GrayComparison.IsBijective`: strict isomorphisms of Gray categories.

## Main results

* `FurtherTheory.GrayComparison.IsBijective.isEquivalence`: they are equivalences.
-/

universe w v u u₀ w' v' u' u₀'

open CategoryTheory Bicategory

namespace FurtherTheory.GrayComparison

variable {G : GrayCategory.{w, v, u, u₀}} {G' : GrayCategory.{w', v', u', u₀'}}

/-- A strict functor that is a bijection on cells of every dimension. -/
structure IsBijective (F : G.StrictFunctor G') : Prop where
  /-- On objects. -/
  obj : Function.Bijective F.obj
  /-- On 1-morphisms. -/
  mapHom_obj (a b : G.Obj) : Function.Bijective (F.mapHom a b).obj
  /-- On 2-morphisms. -/
  map {a b : G.Obj} (f g : G.Hom a b) : Function.Bijective fun X : f ⟶ g => (F.mapHom a b).map X
  /-- On 3-morphisms. -/
  map₂ {a b : G.Obj} {f g : G.Hom a b} (X Y : f ⟶ g) :
    Function.Bijective fun φ : X ⟶ Y => (F.mapHom a b).map₂ φ

/-- A strict isomorphism of Gray categories is an equivalence. -/
theorem IsBijective.isEquivalence {F : G.StrictFunctor G'} (h : IsBijective F) :
    F.IsEquivalence where
  biessSurj a b x := by
    obtain ⟨y, rfl⟩ := (h.mapHom_obj a b).2 x
    exact ⟨y, 𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  mapFunctor_isEquivalence a b f g :=
    { faithful := ⟨fun {X Y} _ _ e => (h.map₂ X Y).1 e⟩
      full := ⟨fun {X Y} φ => (h.map₂ X Y).2 φ⟩
      essSurj := ⟨fun Y => by
        obtain ⟨X, rfl⟩ := (h.map f g).2 Y
        exact ⟨X, ⟨Iso.refl _⟩⟩⟩ }
  triessSurj a' := by
    obtain ⟨a, rfl⟩ := h.obj.2 a'
    have e : (G'.comp _ _ _).obj (G'.id (F.obj a), G'.id (F.obj a)) = G'.id (F.obj a) :=
      congrArg (fun H : G'.Hom (F.obj a) (F.obj a) ⥤ᵖ _ => H.obj (G'.id (F.obj a)))
        (G'.comp_id (F.obj a) (F.obj a))
    refine ⟨a, G'.id _, G'.id _, ?_, ?_⟩ <;> rw [e] <;> exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

end FurtherTheory.GrayComparison
