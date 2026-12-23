/-
Filling the ends of morphisms of a monoidal category.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Footed

/-!
# Filled ends

A morphism `c : 𝟙_ M ⟶ P` fills the end `P` of a morphism `X ⊗ P ⟶ Y`.  The feet of a 1-handle fill
ends in this way (`FurtherNotions.KirbyPlug.Footed`), and every morphism with feet is a sum of morphisms
of the given category with ends filled by feet.

## Main definitions

* `FurtherNotions.KirbyPlug.fill`: a morphism with a filled end.
* `FurtherNotions.KirbyPlug.Footed.emptyHandle`: a handle over which no strand runs.

## Main results

* `FurtherNotions.KirbyPlug.Footed.fill_firstFoot`, `FurtherNotions.KirbyPlug.Footed.fill_secondFoot`: the
  morphisms with ends filled by feet.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherNotions.KirbyPlug

section Plug

variable {M : Type*} [Category M] [MonoidalCategory M] {P Q W X Y Z : M}

/-- A morphism `X ⊗ P ⟶ Y` with the end `P` filled by `c : 𝟙_ M ⟶ P`. -/
def fill (c : 𝟙_ M ⟶ P) (f : X ⊗ P ⟶ Y) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ c ≫ f

variable (c : 𝟙_ M ⟶ P) (d : 𝟙_ M ⟶ Q)

/-- A morphism behind may be composed before or after the end is filled. -/
theorem fill_comp (f : X ⊗ P ⟶ Y) (g : Y ⟶ Z) : fill c (f ≫ g) = fill c f ≫ g := by
  simp [fill]

/-- A morphism in front may be composed before or after the end is filled. -/
theorem fill_pre (f : W ⟶ X) (g : X ⊗ P ⟶ Y) : fill c (f ▷ P ≫ g) = f ≫ fill c g := by
  simp only [fill]
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- Strands on the left may be added before or after the end is filled. -/
theorem fill_rawLeft (f : X ⊗ P ⟶ Y) : fill c (rawLeft Z f) = Z ◁ fill c f := by
  simp [fill, rawLeft]

/-- The composite of two morphisms with filled ends has both ends filled. -/
theorem fill_comp_fill (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    fill c f ≫ fill d g =
      fill ((λ_ (𝟙_ M)).inv ≫ (c ⊗ₘ d)) ((α_ X P Q).inv ≫ f ▷ Q ≫ g) := by
  have h : f ≫ (ρ_ Y).inv ≫ Y ◁ d = (ρ_ (X ⊗ P)).inv ≫ (X ⊗ P) ◁ d ≫ f ▷ Q := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  simp only [fill, Category.assoc, tensorHom_def]
  rw [reassoc_of% h]
  monoidal

/-- A morphism at the end may belong to what fills it. -/
theorem fill_comp_left (e : P ⟶ Q) (f : X ⊗ Q ⟶ Y) :
    fill (c ≫ e) f = fill c (X ◁ e ≫ f) := by
  simp [fill]

/-- If the morphism is the end itself, filling it gives what fills it. -/
theorem fill_leftUnitor : fill c (λ_ P).hom = c := by
  rw [fill, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- Filling an end of `0` gives `0`. -/
theorem fill_zero [Preadditive M] : fill c (0 : X ⊗ P ⟶ Y) = 0 := by
  simp [fill]

/-- Filling an end is additive. -/
theorem fill_add [Preadditive M] (f g : X ⊗ P ⟶ Y) : fill c (f + g) = fill c f + fill c g := by
  simp [fill]

/-- Filling an end, as an additive map. -/
def fillHom [Preadditive M] (X Y : M) : (X ⊗ P ⟶ Y) →+ (X ⟶ Y) where
  toFun := fill c
  map_zero' := fill_zero c
  map_add' := fill_add c

/-- An end that is filled with `0` gives `0`. -/
theorem zero_fill [Preadditive M] [MonoidalPreadditive M] (f : X ⊗ P ⟶ Y) :
    fill (0 : 𝟙_ M ⟶ P) f = 0 := by
  simp [fill]

/-- If one tensor product of two morphisms vanishes, so does the other. -/
theorem tensorHom_eq_zero_symm [Preadditive M] [BraidedCategory M] {f : W ⟶ X} {g : Y ⟶ Z}
    (h : f ⊗ₘ g = 0) : g ⊗ₘ f = 0 := by
  rw [← cancel_mono (β_ Z X).hom, BraidedCategory.braiding_naturality, h, Limits.comp_zero,
    Limits.zero_comp]

/-- The tensor products of two morphisms out of the unit differ by the braiding. -/
theorem leftUnitor_inv_comp_tensorHom_symm [BraidedCategory M] (f : 𝟙_ M ⟶ X) (g : 𝟙_ M ⟶ Y) :
    (λ_ (𝟙_ M)).inv ≫ (g ⊗ₘ f) = ((λ_ (𝟙_ M)).inv ≫ (f ⊗ₘ g)) ≫ (β_ X Y).hom := by
  rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
    ← unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc]

/-- Two ends of a morphism exchanged. -/
def swapEnds [BraidedCategory M] (f : (X ⊗ P) ⊗ Q ⟶ Y) : (X ⊗ Q) ⊗ P ⟶ Y :=
  (α_ X Q P).hom ≫ X ◁ (β_ Q P).hom ≫ (α_ X P Q).inv ≫ f

/-- Endomorphisms at two ends are exchanged with the ends. -/
theorem swapEnds_comp [BraidedCategory M] (r : P ⟶ P) (s : Q ⟶ Q) (f : (X ⊗ P) ⊗ Q ⟶ Y) :
    (X ⊗ Q) ◁ r ≫ (X ◁ s) ▷ P ≫ swapEnds f =
      swapEnds ((X ⊗ P) ◁ s ≫ (X ◁ r) ▷ Q ≫ f) := by
  have h : Q ◁ r ≫ s ▷ P ≫ (β_ Q P).hom = (β_ Q P).hom ≫ P ◁ s ≫ r ▷ Q := by
    rw [BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_naturality_right_assoc, whisker_exchange]
  rw [swapEnds, swapEnds, associator_naturality_middle_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h]
  simp

/-- Two ends may be filled in either order. -/
theorem fill_fill [BraidedCategory M] (f : (X ⊗ P) ⊗ Q ⟶ Y) :
    fill c (fill d f) = fill d (fill c (swapEnds f)) := by
  have h : c ≫ (ρ_ P).inv ≫ P ◁ d = d ≫ (ρ_ Q).inv ≫ Q ◁ c ≫ (β_ Q P).hom := by
    rw [BraidedCategory.braiding_naturality_right, rightUnitor_inv_naturality_assoc,
      braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc,
      leftUnitor_inv_naturality_assoc, whisker_exchange, unitors_inv_equal]
  have e := congrArg (fun t => (ρ_ X).inv ≫ X ◁ t ≫ (α_ X P Q).inv ≫ f) h
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
  simpa [fill, swapEnds] using e

/-- Strands on the right may be added before or after the end is filled. -/
theorem fill_rawRight [BraidedCategory M] (f : X ⊗ P ⟶ Y) :
    fill c (rawRight f Z) = fill c f ▷ Z := by
  have h := BraidedCategory.braiding_naturality_right Z c
  simp only [fill, rawRight]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc X (Z ◁ c), h]
  simp

end Plug

/-- A morphism with an open end is zero exactly when it vanishes behind the endomorphism of the end.
-/
theorem Open.mk_eq_zero {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    {P X Y : C} {r : P ⟶ P} {f : X ⊗ P ⟶ Y} : mk r f = 0 ↔ X ◁ r ≫ f = 0 := by
  have h : mk r f = mk r 0 ↔ _ := mk_eq_mk
  rwa [Limits.comp_zero] at h

namespace Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {J : Type w}
  {P : J → C} {r : ∀ j, P j ⟶ P j} {X Y : C}

/-- A single morphism with an open end is zero if it vanishes behind the endomorphism of the end. -/
theorem mk_eq_zero {j : J} {f : X ⊗ P j ⟶ Y} (h : X ◁ r j ≫ f = 0) : mk r j f = 0 := by
  rw [mk, Open.mk_eq_zero.2 h]
  exact mk_zero j

/-- An additive map that vanishes on single morphisms killed by `h` vanishes on all sums killed by
`h`. -/
theorem map_eq_zero_of_pre_eq_zero {W : C} {A : Type*} [AddCommMonoid A] (φ : Ends r X Y →+ A)
    (h : W ⟶ X)
    (hφ : ∀ j (f : X ⊗ P j ⟶ Y), W ◁ r j ≫ h ▷ P j ≫ f = 0 → φ (mk r j f) = 0)
    {x : Ends r X Y} (hx : pre h x = 0) : φ x = 0 := by
  classical
  rw [← DFinsupp.sum_single (f := x), DFinsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨f, hf⟩ := (x j).mk_surjective
  have e : Open.pre h (x j) = 0 := DFunLike.congr_fun hx j
  rw [← hf, Open.pre_mk, Open.mk_eq_zero] at e
  rw [← hf]
  exact hφ j f e

/-- Induction over sums of single morphisms with open ends. -/
theorem hom_induction {p : Ends r X Y → Prop} (x : Ends r X Y) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (mk : ∀ j f, p (mk r j f)) : p x := by
  classical
  induction x using DFinsupp.induction with
  | h0 => exact zero
  | ha j b x _ _ hx =>
    obtain ⟨f, rfl⟩ := b.mk_surjective
    exact add _ _ (mk j f) hx

/-- An additive map that vanishes on single morphisms with open ends is zero. -/
theorem map_eq_zero {A : Type*} [AddCommMonoid A] (φ : Ends r X Y →+ A)
    (h : ∀ j (f : X ⊗ P j ⟶ Y), φ (mk r j f) = 0) (x : Ends r X Y) : φ x = 0 := by
  induction x using hom_induction with
  | zero => exact map_zero φ
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | mk j f => exact h j f

end Ends

namespace Footed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ}
  {X Y : Footed R} {P Q : C}

attribute [local simp] associator_hom associator_inv leftUnitor_hom leftUnitor_inv rightUnitor_hom
  rightUnitor_inv

/-- A morphism with an end filled by the first foot has this end as its part with the first foot. -/
theorem fill_firstFoot (f : X.base ⊗ P ⟶ Y.base) :
    fill (firstFoot R P) (ofBase f : X ⊗ ⟨P⟩ ⟶ Y) = homMk 0 (Ends.mk _ P f) 0 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [fill, firstFoot, rawLeft]

/-- A morphism with an end filled by the second foot has this end as its part with the second foot.
-/
theorem fill_secondFoot (f : X.base ⊗ Pᘁ ⟶ Y.base) :
    fill (secondFoot R P) (ofBase f : X ⊗ ⟨Pᘁ⟩ ⟶ Y) = homMk 0 0 (Ends.mk _ P f) 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [fill, secondFoot, rawLeft]

/-- A morphism that vanishes behind a ring vanishes with the first foot at its end. -/
theorem fill_firstFoot_eq_zero {f : X.base ⊗ P ⟶ Y.base} (h : X.base ◁ R.ring P ≫ f = 0) :
    fill (firstFoot R P) (ofBase f : X ⊗ ⟨P⟩ ⟶ Y) = 0 := by
  rw [fill_firstFoot, Ends.mk_eq_zero h]
  rfl

/-- A morphism that vanishes behind a ring vanishes with the second foot at its end. -/
theorem fill_secondFoot_eq_zero {f : X.base ⊗ Pᘁ ⟶ Y.base} (h : X.base ◁ R.ring Pᘁ ≫ f = 0) :
    fill (secondFoot R P) (ofBase f : X ⊗ ⟨Pᘁ⟩ ⟶ Y) = 0 := by
  rw [fill_secondFoot, Ends.mk_eq_zero (r := fun P => R.ring Pᘁ) h]
  rfl

/-- With the first foot alone there is no part with both feet. -/
theorem top_fill_firstFoot (f : X.base ⊗ P ⟶ Y.base) :
    top (fill (firstFoot R P) (ofBase f : X ⊗ ⟨P⟩ ⟶ Y)) = 0 := by
  rw [fill_firstFoot, top_homMk]

/-- With the second foot alone there is no part with both feet. -/
theorem top_fill_secondFoot (f : X.base ⊗ Pᘁ ⟶ Y.base) :
    top (fill (secondFoot R P) (ofBase f : X ⊗ ⟨Pᘁ⟩ ⟶ Y)) = 0 := by
  rw [fill_secondFoot, top_homMk]

/-- A morphism without feet in front is composed with the part with both feet. -/
theorem top_ofBase_comp {Z : Footed R} (f : X.base ⟶ Y.base) (g : Y ⟶ Z) :
    top ((ofBase f : X ⟶ Y) ≫ g) = f ≫ top g := by
  simp

/-- An end filled by a morphism without feet is filled in the part with both feet. -/
theorem top_fill_ofBase {Z : Footed R} (c : 𝟙_ C ⟶ Z.base) (f : X ⊗ Z ⟶ Y) :
    top (fill (ofBase c : 𝟙_ (Footed R) ⟶ Z) f) = fill c (top f) := by
  simp [fill]

/-- The first foot is used at most once. -/
theorem firstFoot_tensorHom_firstFoot (P Q : C) : firstFoot R P ⊗ₘ firstFoot R Q = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [tensorHom_eq, firstFoot]

/-- The second foot is used at most once. -/
theorem secondFoot_tensorHom_secondFoot (P Q : C) : secondFoot R P ⊗ₘ secondFoot R Q = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [tensorHom_eq, secondFoot]

/-- The two feet of different bundles of strands do not go together. -/
theorem firstFoot_tensorHom_secondFoot_of_ne {P Q : C} (h : P ≠ Q) :
    firstFoot R P ⊗ₘ secondFoot R Q = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;>
    simp [tensorHom_eq, firstFoot, secondFoot, Ends.pair_mk_of_ne R.carries h]

variable (R) in
/-- The handle, when no strand runs over it. -/
def emptyHandle : 𝟙_ (Footed R) ⟶ 𝟙_ (Footed R) :=
  homMk 0 0 0 (𝟙 _)

/-- Beside a handle over which no strand runs the part with both feet is the morphism itself. -/
theorem top_fill_emptyHandle (f : X.base ⊗ 𝟙_ C ⟶ Y.base) :
    top (fill (emptyHandle R) (ofBase f : X ⊗ 𝟙_ (Footed R) ⟶ Y)) = (ρ_ X.base).inv ≫ f := by
  simp [fill, emptyHandle]

/-- An empty handle leaves no first foot to be used. -/
theorem emptyHandle_tensorHom_firstFoot (P : C) : emptyHandle R ⊗ₘ firstFoot R P = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [tensorHom_eq, firstFoot, emptyHandle]

/-- An empty handle leaves no second foot to be used. -/
theorem emptyHandle_tensorHom_secondFoot (P : C) : emptyHandle R ⊗ₘ secondFoot R P = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [tensorHom_eq, secondFoot, emptyHandle]

/-- The handle is put in at most once. -/
theorem emptyHandle_tensorHom_emptyHandle : emptyHandle R ⊗ₘ emptyHandle R = 0 := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [tensorHom_eq, emptyHandle]

/-- Both feet together are an empty handle beside strands that run through a ring. -/
theorem leftUnitor_inv_comp_firstFoot_tensorHom_secondFoot (P : C) :
    (λ_ (𝟙_ (Footed R))).inv ≫ (firstFoot R P ⊗ₘ secondFoot R P) =
      emptyHandle R ≫ ofBase (η_ P Pᘁ ≫ R.ring P ▷ Pᘁ) := by
  rw [firstFoot_tensorHom_secondFoot]
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [emptyHandle]

end Footed

end FurtherNotions.KirbyPlug

end
