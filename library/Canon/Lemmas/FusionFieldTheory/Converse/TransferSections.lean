/-
A transferred 1-morphism with a right adjoint has sections against factorisations of a unit.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UnitProjective
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# Sections from adjoints of transferred 1-morphisms

Let equivalences of categories of 1-morphisms carry composition and identities from one
bicategory to another. If the image of `f` has a right adjoint, then `f` has a candidate `g` for a
right adjoint and a transformation `v₀` from the identity to `f ≫ g` such that every 2-morphism
into `f` through which `v₀` factors has a section.

* `FusionFieldTheory.Dualizable.HomTransfer.exists_sections_of_adjunction`: the statement.
* `FusionFieldTheory.Dualizable.HomTransfer.projective_unit_of_adjunction`: for bimodule
  functors out of vector spaces, the value at the one-dimensional space is then projective.
-/

namespace FusionFieldTheory.Dualizable.HomTransfer

open CategoryTheory CategoryTheory.Bicategory

universe w w₂ v₂ u₂ w₁ v₁ u₁

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {B : Type u₂} [Bicategory.{w₂, v₂} B] {ι : Type}
  {q : ι → T} {p : ι → B}

/-- A 2-morphism through which the unit of an adjunction factors has a section. -/
theorem exists_section_of_unit_factors {a b : B} {l r : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction l g) (u : 𝟙 a ⟶ r ≫ g) (π : r ⟶ l) (h : u ≫ π ▷ g = adj.unit) :
    ∃ s : l ⟶ r, s ≫ π = 𝟙 l := by
  refine ⟨(λ_ l).inv ≫ u ▷ l ≫ (α_ _ _ _).hom ≫ r ◁ adj.counit ≫ (ρ_ r).hom, ?_⟩
  calc _ = (λ_ l).inv ≫ (u ≫ π ▷ g) ▷ l ≫ (α_ _ _ _).hom ≫ l ◁ adj.counit ≫ (ρ_ l).hom := by
        simp only [Category.assoc, comp_whiskerRight, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, rightUnitor_naturality]
    _ = (λ_ l).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ l).hom := by
        rw [h]
        simp [leftZigzag, bicategoricalComp]
    _ = 𝟙 l := by simp [adj.left_triangle]

/-- If the image of `f` has a right adjoint, then there are `g` and `v₀ : 𝟙 ⟶ f ≫ g` with
sections against every factorisation of `v₀` through a 2-morphism into `f`. -/
theorem exists_sections_of_adjunction (Φ : HomTransfer q p) {i j : ι} (f : q i ⟶ q j)
    {g' : p j ⟶ p i} (adj : Bicategory.Adjunction (Φ.obj f) g') :
    ∃ (g : q j ⟶ q i) (v₀ : 𝟙 (q i) ⟶ f ≫ g),
      ∀ (r : q i ⟶ q j) (π : r ⟶ f) (v : 𝟙 (q i) ⟶ r ≫ g),
        v ≫ π ▷ g = v₀ → ∃ s : f ⟶ r, s ≫ π = 𝟙 f := by
  let g := (Φ.equiv j i).functor.objPreimage g'
  let e : Φ.obj g ≅ g' := (Φ.equiv j i).functor.objObjPreimageIso g'
  refine ⟨g, (Φ.equiv i i).functor.preimage
    ((Φ.idIso i).inv ≫ adj.unit ≫ Φ.obj f ◁ e.inv ≫ (Φ.compIso f g).hom), ?_⟩
  intro r π v h
  have key := (Φ.equiv i i).functor.congr_map h
  rw [Functor.map_comp, Functor.map_preimage] at key
  have hn := Φ.compIso_natural_left π g
  obtain ⟨s, hs⟩ := exists_section_of_unit_factors adj
    ((Φ.idIso i).hom ≫ (Φ.equiv i i).functor.map v ≫ (Φ.compIso r g).inv ≫ Φ.obj r ◁ e.hom)
    ((Φ.equiv i j).functor.map π) (by
      rw [show (Φ.equiv i i).functor.map (π ▷ g) = (Φ.compIso r g).inv ≫
        (Φ.equiv i j).functor.map π ▷ Φ.obj g ≫ (Φ.compIso f g).hom by
          rw [hn, Iso.inv_hom_id_assoc]] at key
      simp only [Category.assoc, whisker_exchange]
      rw [← cancel_mono (Φ.obj f ◁ e.inv ≫ (Φ.compIso f g).hom), ← cancel_epi (Φ.idIso i).inv,
        ← key]
      simp)
  refine ⟨(Φ.equiv i j).functor.preimage s, (Φ.equiv i j).functor.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, hs, CategoryTheory.Functor.map_id]

open TensorCat TensorCat.FinBimodCat MonoidalCategory in
/-- A bimodule functor out of vector spaces whose image has a right adjoint takes the
one-dimensional space to a projective object. -/
theorem projective_unit_of_adjunction {k : Type w} [Field k]
    {M : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)} {p : Fin 2 → B}
    (Φ : HomTransfer ![regular (FinTensorCat.vect k), M] p)
    (η : regular (FinTensorCat.vect k) ⟶ M) {g' : p 1 ⟶ p 0}
    (adj : Bicategory.Adjunction ((Φ.equiv 0 1).functor.obj η) g') :
    Projective (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  obtain ⟨g, v₀, h⟩ := Φ.exists_sections_of_adjunction (i := 0) (j := 1) η adj
  exact projective_unit_of_sections η g v₀ h

end FusionFieldTheory.Dualizable.HomTransfer
