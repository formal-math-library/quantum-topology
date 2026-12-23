import Canon.Published2.DeEquivariantization.Induced

/-!
# Translation of the sum of the translates

Let a finite group `G` act on an additive category, by functors `T_g`. The direct sums of the
translates of `T_g X` and of `X` are isomorphic.

## Main definition

* `Published2.DeEquivariantization.sumTranslation T g X`: this isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

/-- A map `t` of direct sums that permutes the summands commutes with two diagonal actions of `A`,
the second one composed with an endomorphism `τ` of `A`, if `τ` permutes their values. -/
theorem diagonalAction_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasZeroMorphisms C] {J : Type w} {P Q : J → C} [HasBiproduct P] [HasBiproduct Q] {A : C}
    {x : J → (A ⟶ 𝟙_ C)} {τ : A ⟶ A} (σ : Equiv.Perm J) {t : ⨁ P ⟶ ⨁ Q} {c : ∀ j, P j ⟶ Q (σ j)}
    (ht : ∀ j, t ≫ biproduct.π Q (σ j) = biproduct.π P j ≫ c j) (hτ : ∀ j, τ ≫ x (σ j) = x j) :
    diagonalAction P x ≫ t = A ◁ t ≫ τ ▷ (⨁ Q) ≫ diagonalAction Q x := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨j, rfl⟩ := σ.surjective j
  have h (P : J → C) [HasBiproduct P] (j : J) : diagonalAction P x ≫ biproduct.π P j =
      (x j ⊗ₘ biproduct.π P j) ≫ (λ_ (P j)).hom := biproduct.lift_π _ _
  rw [Category.assoc, ht, reassoc_of% h, Category.assoc, Category.assoc, h,
    ← MonoidalCategory.leftUnitor_naturality, tensorHom_comp_whiskerLeft_assoc, ← ht,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, hτ]

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] (T : CategoryGroupAction G C)

/-- The isomorphism from the sum of the translates of `T_g X` to the sum of the translates of `X`.
It sends the summand `T_h (T_g X)` to the summand `T_{hg} X`. -/
def sumTranslation (g : G) (X : C) :
    (⨁ fun h => (T.F h).obj ((T.F g).obj X)) ≅ ⨁ fun h => (T.F h).obj X :=
  biproduct.whiskerEquiv (Equiv.mulRight g) fun h => ((T.γ h g).app X).symm

/-- The translation of the sum on a summand. -/
theorem ι_sumTranslation (g h : G) (X : C) :
    biproduct.ι (fun h => (T.F h).obj ((T.F g).obj X)) h ≫ (sumTranslation T g X).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun h => (T.F h).obj X) (h * g) :=
  biproduct.ι_desc _ _

/-- The translation of the sum, followed by the projection to a summand. -/
theorem sumTranslation_π (g h : G) (X : C) :
    (sumTranslation T g X).hom ≫ biproduct.π (fun h => (T.F h).obj X) (h * g) =
      biproduct.π (fun h => (T.F h).obj ((T.F g).obj X)) h ≫ (T.γ h g).hom.app X := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [reassoc_of% ι_sumTranslation]
  obtain rfl | hj := eq_or_ne j h
  · simp
  · simp [biproduct.ι_π_ne_assoc _ hj, biproduct.ι_π_ne _ fun e => hj (mul_right_cancel e)]

/-- The translation of the sum is a morphism of equivariant objects. -/
theorem structureIso_sumTranslation (g h : G) (X : C) :
    (Induction.structureIso T ((T.F g).obj X) h).hom ≫ (sumTranslation T g X).hom =
      (T.F h).map (sumTranslation T g X).hom ≫ (Induction.structureIso T X h).hom := by
  refine Induction.hom_ext_map fun j => ?_
  rw [reassoc_of% Induction.map_ι_structureIso, ι_sumTranslation, ← Functor.map_comp_assoc,
    ι_sumTranslation, Functor.map_comp_assoc, Induction.map_ι_structureIso,
    reassoc_of% T.assoc h j g X]
  congr 2
  exact biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc h j g).symm

/-- The translation of the sum is natural in the object. -/
theorem sumTranslation_naturality (g : G) {X Y : C} (f : X ⟶ Y) :
    biproduct.map (fun h => (T.F h).map ((T.F g).map f)) ≫ (sumTranslation T g Y).hom =
      (sumTranslation T g X).hom ≫ biproduct.map fun h => (T.F h).map f := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  have h := (T.γ j g).hom.naturality f
  simp only [Functor.comp_map] at h
  rw [biproduct.ι_map_assoc, ι_sumTranslation, reassoc_of% ι_sumTranslation, biproduct.ι_map,
    reassoc_of% h]

/-- The translations of the sum for `g` and then for `h` compose to the one for `g * h`. -/
theorem sumTranslation_comp (g h : G) (X : C) :
    biproduct.map (f := fun j => (T.F j).obj ((T.F g).obj ((T.F h).obj X)))
        (fun j => (T.F j).map ((T.γ g h).hom.app X)) ≫ (sumTranslation T (g * h) X).hom =
      (sumTranslation T g ((T.F h).obj X)).hom ≫ (sumTranslation T h X).hom := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [biproduct.ι_map_assoc, ι_sumTranslation, reassoc_of% ι_sumTranslation, ι_sumTranslation,
    reassoc_of% T.assoc j g h X]
  congr 2
  exact (biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc j g h).symm).symm

end Published2.DeEquivariantization
