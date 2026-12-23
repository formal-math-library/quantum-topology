import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-!
# The part of an object that meets another one

In a finite semisimple 2-category the identity of an object `y` has a part that is a retract of a
composite `y ⟶ o ⟶ y` and acts as the identity on every 1-morphism between `y` and `o`.

## Main results

* `exists_support`: this part of the identity.
* `whiskerLeft_eq_id`: it acts trivially on the 1-morphisms from `o`.
-/

universe w v u w₀

open CategoryTheory Bicategory Limits

namespace FurtherProofs.MultifusionClassification

/-- A finite semisimple category has an object whose copies cover every object. -/
theorem exists_generator {k : Type w₀} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] (h : Linear.IsFiniteSemisimple k A) : ∃ F : A, ∀ g : A,
      ∃ (n : ℕ) (a : Fin n → (g ⟶ F)) (b : Fin n → (F ⟶ g)), ∑ t, a t ≫ b t = 𝟙 g := by
  classical
  have := h.1
  obtain ⟨s, hs⟩ := h.2.2
  refine ⟨⨁ fun T : s => T.1, fun g => ?_⟩
  obtain ⟨n, S, i, p, hS, hsum⟩ := h.exists_cover g
  choose T hT e using fun t => hs (S t) (hS t)
  refine ⟨n, fun t => p t ≫ (e t).some.hom ≫ biproduct.ι (fun T : s => T.1) ⟨T t, hT t⟩,
    fun t => biproduct.π (fun T : s => T.1) ⟨T t, hT t⟩ ≫ (e t).some.inv ≫ i t, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun t _ => by simp

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-morphism of identities that acts trivially on the 1-morphisms to `o` does so on those from
`o`, if these have right adjoints. -/
theorem whiskerLeft_eq_id {o y : B} {e : 𝟙 y ⟶ 𝟙 y} (he : ∀ g : y ⟶ o, e ▷ g = 𝟙 _) (h : o ⟶ y)
    (hh : ∃ h' : y ⟶ o, Nonempty (h ⊣ h')) : h ◁ e = 𝟙 _ := by
  obtain ⟨h', ⟨adj⟩⟩ := hh
  have h₁ : leftZigzag adj.unit adj.counit ≫ h ◁ e = leftZigzag adj.unit adj.counit := by
    have h₂ : adj.counit ≫ e = adj.counit := by
      calc adj.counit ≫ e = 𝟙 _ ⊗≫ (𝟙 y ◁ adj.counit ≫ e ▷ 𝟙 y) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ e ▷ h' ▷ h ⊗≫ adj.counit ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
        _ = adj.counit := by rw [he]; bicategory
    rw [leftZigzag, bicategoricalComp]
    simp [← whiskerLeft_comp, h₂]
  rw [adj.left_triangle] at h₁
  exact (cancel_epi (ρ_ h).inv).1 (by simpa using h₁)

variable {k : Type w₀} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B]

/-- **The identity of an object has a retract through `o` that meets all 1-morphisms to `o`.** -/
theorem exists_support (hB : IsFiniteSemisimpleTwoCategory B k) (y o : B) :
    ∃ (F : y ⟶ o) (G : o ⟶ y) (S : 𝟙 y ⟶ F ≫ G) (R : F ≫ G ⟶ 𝟙 y),
      ∀ g : y ⟶ o, (S ≫ R) ▷ g = 𝟙 _ := by
  obtain ⟨F, hF⟩ := exists_generator (hB.isFiniteSemisimple y o)
  obtain ⟨G, ⟨adj⟩⟩ := (hB.hasAdjoints F).1
  obtain ⟨R, hR⟩ := (hB.isFiniteSemisimple y y).exists_regular adj.unit
  have h₁ : (adj.unit ≫ R) ▷ F = 𝟙 _ := by
    have h : (adj.unit ≫ R) ▷ F ≫ leftZigzag adj.unit adj.counit =
        leftZigzag adj.unit adj.counit := by
      rw [leftZigzag, bicategoricalComp, ← comp_whiskerRight_assoc, Category.assoc, hR]
    rw [adj.left_triangle] at h
    exact (cancel_mono ((λ_ F).hom ≫ (ρ_ F).inv)).1 (h.trans (Category.id_comp _).symm)
  refine ⟨F, G, adj.unit, R, fun g => ?_⟩
  obtain ⟨n, a, b, hab⟩ := hF g
  have hid : ∑ t, 𝟙 y ◁ (a t ≫ b t) = 𝟙 (𝟙 y ≫ g) := by
    rw [← whiskerLeft_id, ← hab]
    exact (map_sum (AddMonoidHom.mk' (fun η : g ⟶ g => 𝟙 y ◁ η)
      (LocallyLinear.whiskerLeft_add (k := k) (𝟙 y))) _ _).symm
  rw [← Category.comp_id ((adj.unit ≫ R) ▷ g), ← hid, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [whiskerLeft_comp, ← whisker_exchange_assoc, h₁, Category.id_comp]

end FurtherProofs.MultifusionClassification
