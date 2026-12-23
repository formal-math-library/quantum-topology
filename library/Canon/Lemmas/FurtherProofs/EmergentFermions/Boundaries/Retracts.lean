import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Retracts of values of additive functors

In a semisimple category every object is a retract of a value of an additive functor as soon as the
simple objects receive nonzero morphisms from values. For 1-morphisms of a linear 2-category such
morphisms come from the counits of adjunctions, which meet the summands of identities.

## Main results

* `FurtherProofs.EmergentFermions.exists_retract_obj_of_simple`: density from simple objects.
* `FurtherProofs.EmergentFermions.exists_simple_retract_obj`: a simple summand on which an
  additive functor does not vanish.
* `FurtherProofs.EmergentFermions.counit_comp_r_ne_zero`: counits meet summands of identities.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

section Functor

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  (G : C ⥤ D) [G.Additive]

/-- If every simple object of a semisimple category receives a nonzero morphism from a value of an
additive functor, then every object is a retract of a value. -/
theorem exists_retract_obj_of_simple [HasFiniteBiproducts C] [IsPresemisimple D]
    (h : ∀ S : D, Simple S → ∃ (c : C) (f : G.obj c ⟶ S), f ≠ 0) (X : D) :
    ∃ c : C, Nonempty (Retract X (G.obj c)) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  choose c f hf using fun j => h (S j) (hS j)
  choose s hs using fun j => have := hS j; exists_section_of_simple (hf j)
  have key : (∑ j, b.π j ≫ s j ≫ G.map (biproduct.ι c j)) ≫
      ∑ j, G.map (biproduct.π c j) ≫ f j ≫ b.ι j = 𝟙 b.pt := by
    rw [Preadditive.sum_comp, ← IsBilimit.total hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [Category.assoc, Category.assoc, ← G.map_comp_assoc, biproduct.ι_π_self, G.map_id,
        Category.id_comp, reassoc_of% hs]
    · intro j _ hj
      rw [Category.assoc, Category.assoc, ← G.map_comp_assoc, biproduct.ι_π_ne c hj.symm,
        G.map_zero, zero_comp, comp_zero, comp_zero]
    · simp
  exact ⟨⨁ c, ⟨⟨e.inv ≫ _, _ ≫ e.hom, by rw [Category.assoc, reassoc_of% key, e.inv_hom_id]⟩⟩⟩

/-- An additive functor that does not vanish on an object of a semisimple category does not vanish
on one of its simple summands. -/
theorem exists_simple_retract_obj [IsPresemisimple C] {X : C} (hX : ¬ IsZero (G.obj X)) :
    ∃ (S : C) (_ : Simple S) (_ : Retract S X), ¬ IsZero (G.obj S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  by_contra! h
  refine hX (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (G.mapIso e.symm))
  rw [← G.map_id, ← IsBilimit.total hb, G.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [G.map_comp, (h (S j) (hS j) ⟨b.ι j ≫ e.hom, e.inv ≫ b.π j, by simp⟩).eq_of_tgt (G.map _) 0,
    zero_comp]

end Functor

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {ε : b ⟶ b} (r : Retract ε (𝟙 b))

/-- A summand `ε` of an identity is idempotent: the idempotent of `ε` acts on composites with `ε` as
the identity. -/
theorem whiskerLeft_r_comp_i (w : a ⟶ b) :
    (w ≫ ε) ◁ r.r ≫ (w ≫ ε) ◁ r.i = 𝟙 ((w ≫ ε) ≫ 𝟙 b) := by
  have h : (ε ◁ r.r ≫ ε ◁ r.i) ≫ r.i ▷ 𝟙 b = r.i ▷ 𝟙 b := by
    rw [← Bicategory.whiskerLeft_comp, whisker_exchange]
    simp [unitors_equal]
  have h₁ := h =≫ r.r ▷ 𝟙 b
  rw [Category.assoc, ← comp_whiskerRight, r.retract, id_whiskerRight, Category.comp_id] at h₁
  simp [← Bicategory.whiskerLeft_comp_assoc, h₁]

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w₀} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B]

include k in
/-- If `w ≫ ε` is not zero for a summand `ε` of an identity, the counit of an adjunction with left
adjoint `w ≫ ε` does not vanish on `ε`. -/
theorem counit_comp_r_ne_zero {w : a ⟶ b} (hw : ¬ IsZero (w ≫ ε)) {m : b ⟶ a} (adj : w ≫ ε ⊣ m) :
    adj.counit ≫ r.r ≠ 0 := fun h₀ => hw <| by
  have h₁ := adj.left_triangle =≫ (w ≫ ε) ◁ r.r
  have := precomp_additive k b (w ≫ ε)
  have h₂ : (w ≫ ε) ◁ (adj.counit ≫ r.r) = 0 := by
    rw [h₀]
    exact (precomp b (w ≫ ε)).map_zero _ _
  simp only [leftZigzag, bicategoricalComp, Category.assoc, ← Bicategory.whiskerLeft_comp, h₂,
    comp_zero] at h₁
  have h₃ : (w ≫ ε) ◁ r.r = 0 := by
    rw [← cancel_epi (ρ_ (w ≫ ε)).inv, ← cancel_epi (λ_ (w ≫ ε)).hom, ← h₁, comp_zero, comp_zero]
  refine ((IsZero.iff_id_eq_zero _).2 ?_).of_iso (ρ_ (w ≫ ε)).symm
  rw [← whiskerLeft_r_comp_i r, h₃, zero_comp]

end FurtherProofs.EmergentFermions
