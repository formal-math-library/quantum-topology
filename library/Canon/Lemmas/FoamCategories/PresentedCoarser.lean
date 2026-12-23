import Canon.Bicategory.Presented.Graded

/-!
# More relations in a presented 2-category

A family of relations `R'` that contains a family `R` has a larger ideal, so a 2-morphism modulo
`R` has a class modulo `R'`, and taking it respects composition, sums and degrees.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory

namespace FoamCat

open PresentedBicategory

variable {k : Type u₄} [CommRing k] {X : Type u₁} {L : Type u₂} {G : Type u₃}
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R R' : X → List L → List L → Set (PreCell k L G)}

/-- More relations give a larger ideal. -/
theorem ideal_le_of_rel_subset (h : ∀ a x y, R a x y ⊆ R' a x y) (a : X) (x y : List L) :
    ideal k act reg dom cod R a x y ≤ ideal k act reg dom cod R' a x y :=
  Submodule.span_mono fun _ ⟨u, v, x', y', ρ, α, β, hρ, h₁, h₂, h₃, h₄⟩ =>
    ⟨u, v, x', y', ρ, α, β, hρ.imp_left (h _ _ _ ·), h₁, h₂, h₃, h₄⟩

/-- The class modulo more relations. -/
def coarsenClass (h : ∀ a x y, R a x y ⊆ R' a x y) (a : X) (x y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act reg dom cod R' a x y :=
  Submodule.mapQ _ _ LinearMap.id fun _ hm => ideal_le_of_rel_subset h a x y hm

/-- Passing to more relations respects vertical composition. -/
theorem coarsenClass_comp (h : ∀ a x y, R a x y ⊆ R' a x y) {a : X} {x y z : List L}
    (f : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z) :
    coarsenClass h a x z (Hom₂.comp f g) =
      Hom₂.comp (coarsenClass h a x y f) (coarsenClass h a y z g) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
  rfl

/-- Passing to more relations preserves degrees. -/
theorem coarsenClass_mem_degree (h : ∀ a x y, R a x y ⊆ R' a x y) {gdeg : G → ℤ} {a : X}
    {x y : List L} {d : ℤ} {f : Hom₂ k act reg dom cod R a x y}
    (hf : f ∈ Hom₂.degree gdeg R a x y d) :
    coarsenClass h a x y f ∈ Hom₂.degree gdeg R' a x y d := by
  obtain ⟨m, hm, hd, rfl⟩ := Hom₂.mem_degree_iff.mp hf
  exact Hom₂.mem_degree_iff.mpr ⟨m, hm, hd, rfl⟩

/-- The functor that reads the 1-morphisms between two objects over more relations and takes a
2-morphism to its class. -/
def coarsenHom (h : ∀ a x y, R a x y ⊆ R' a x y)
    (a b : PresentedBicategory k act reg dom cod R) :
    (a ⟶ b) ⥤ ((PresentedBicategory.mk a.as : PresentedBicategory k act reg dom cod R') ⟶
      PresentedBicategory.mk b.as) where
  obj f := ⟨f.1, f.2⟩
  map {f g} η := coarsenClass h a.as f.1 g.1 η
  map_id _ := rfl
  map_comp η θ := coarsenClass_comp h η θ

end FoamCat
