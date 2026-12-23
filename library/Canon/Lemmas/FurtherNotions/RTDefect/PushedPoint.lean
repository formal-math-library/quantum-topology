/-
Points in a wall that are pushed onto a line.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BimoduleEnds
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureModule

/-!
# Elements of algebras that respect actions

An endomorphism `g` of an algebra as a bimodule multiplies by the central element `g 1`.  Acting
with this element on a module respects the action of the algebra, or of its opposite, and all
actions that commute with it up to the braiding.

## Main results

* `FurtherNotions.RTDefect.elementAct_of_isBimoduleEnd`: the action of the algebra is respected.
* `FurtherNotions.RTDefect.elementAct_of_braidCommute`: so are the actions that commute with it.
* `FurtherNotions.RTDefect.isBimoduleEnd_wallFunctor`: endomorphisms of the algebra of a wall in the
  product of more regions.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

section Elements

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The action of one element of an algebra. -/
def elementAct {A M : B} (u : 𝟙_ B ⟶ A) (a : A ⊗ M ⟶ M) : M ⟶ M :=
  (λ_ M).inv ≫ u ▷ M ≫ a

/-- An element respects the actions that commute with that of its algebra up to the braiding. -/
theorem elementAct_of_braidCommute {A X M : B} (u : 𝟙_ B ⟶ A) {a : A ⊗ M ⟶ M} {c : X ⊗ M ⟶ M}
    (h : BraidCommute a c ∨ BraidCommute c a) :
    X ◁ elementAct u a ≫ c = c ≫ elementAct u a := by
  obtain ⟨e, he, h⟩ : ∃ e : X ⊗ A ⟶ A ⊗ X, X ◁ u ≫ e = (ρ_ X).hom ≫ (λ_ X).inv ≫ u ▷ X ∧
      X ◁ a ≫ c = (α_ X A M).inv ≫ e ▷ M ≫ (α_ A X M).hom ≫ A ◁ c ≫ a := by
    obtain h | h := h
    · exact ⟨(β_ X A).hom, by simp, h⟩
    · refine ⟨(β_ A X).inv, by simp, ?_⟩
      rw [BraidCommute] at h
      rw [h]
      simp
  calc _ = X ◁ (λ_ M).inv ≫ X ◁ u ▷ M ≫ X ◁ a ≫ c := by simp [elementAct]
    _ = 𝟙 _ ⊗≫ (X ◁ u ≫ e) ▷ M ⊗≫ A ◁ c ≫ a := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ (X ⊗ M) ≫ A ◁ c) ≫ a := by rw [he]; monoidal
    _ = _ := by rw [← whisker_exchange, elementAct]; monoidal

omit [BraidedCategory B] in
/-- A central element of an algebra respects its action. -/
theorem elementAct_of_central {A : Mon B} {M : B} {u : 𝟙_ B ⟶ A.X} {a : A.X ⊗ M ⟶ M}
    (ha : IsAction A a) (hu : (ρ_ A.X).inv ≫ A.X ◁ u ≫ μ = (λ_ A.X).inv ≫ u ▷ A.X ≫ μ) :
    A.X ◁ elementAct u a ≫ a = a ≫ elementAct u a := by
  calc _ = 𝟙 _ ⊗≫ A.X ◁ u ▷ M ⊗≫ ((α_ _ _ M).hom ≫ A.X ◁ a ≫ a) := by
        rw [elementAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A.X).inv ≫ A.X ◁ u ≫ μ) ▷ M ≫ a := by rw [← ha.2]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ A.X ▷ M ≫ (μ ▷ M ≫ a) := by rw [hu]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ (A.X ⊗ M) ≫ A.X ◁ a) ≫ a := by rw [ha.2]; monoidal
    _ = _ := by rw [← whisker_exchange, elementAct]; monoidal

/-- The image of the unit under an endomorphism of bimodules respects signed actions. -/
theorem elementAct_of_isBimoduleEnd {A : Mon B} {M : B} {s : ℤˣ} {g : A.X ⟶ A.X}
    (hg : IsBimoduleEnd A g) {a : A.X ⊗ M ⟶ M} (ha : IsSignedAction A s a) :
    A.X ◁ elementAct (η ≫ g) a ≫ a = a ≫ elementAct (η ≫ g) a := by
  have h₁ : (ρ_ A.X).inv ≫ A.X ◁ (η ≫ g) ≫ μ = g := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg.1, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  have h₂ : (λ_ A.X).inv ≫ (η ≫ g) ▷ A.X ≫ μ = g := by
    rw [comp_whiskerRight, Category.assoc, hg.2, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact elementAct_of_central (ha.1 rfl) (h₁.trans h₂.symm)
  · refine elementAct_of_central (A := Mon.braidedOpposite A) (u := η ≫ g) (ha.2 rfl) ?_
    change (ρ_ A.X).inv ≫ A.X ◁ (η ≫ g) ≫ (β_ _ _).hom ≫ μ =
      (λ_ A.X).inv ≫ (η ≫ g) ▷ A.X ≫ (β_ _ _).hom ≫ μ
    have h₃ : (ρ_ A.X).inv ≫ A.X ◁ (η ≫ g) ≫ (β_ _ _).hom ≫ μ = g := by
      rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
      simpa using h₂
    have h₄ : (λ_ A.X).inv ≫ (η ≫ g) ▷ A.X ≫ (β_ _ _).hom ≫ μ = g := by
      rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
      simpa using h₁
    exact h₃.trans h₄.symm

end Elements

/-- A monoidal functor carries endomorphisms of bimodules to such. -/
theorem isBimoduleEnd_map {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : Mon D} {B : Mon C}
    (φ : F.mapMon.obj B ≅ A) {g : B.X ⟶ B.X} (h : IsBimoduleEnd B g) {g' : A.X ⟶ A.X}
    (hg : φ.hom.hom ≫ g' = F.map g ≫ φ.hom.hom) : IsBimoduleEnd A g' := by
  let e : F.obj B.X ≅ A.X := (Mon.forget D).mapIso φ
  have hμ : (Functor.LaxMonoidal.μ F _ _ ≫ F.map μ[B.X]) ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] :=
    IsMonHom.mul_hom φ.hom.hom
  have hg : e.hom ≫ g' = F.map g ≫ e.hom := hg
  have hr : (e.hom ⊗ₘ e.hom) ≫ μ ≫ g' = Functor.LaxMonoidal.μ F _ _ ≫ F.map (μ ≫ g) ≫ e.hom := by
    rw [← reassoc_of% hμ, hg, F.map_comp, Category.assoc]
  refine ⟨(cancel_epi (e.hom ⊗ₘ e.hom)).1 ?_, (cancel_epi (e.hom ⊗ₘ e.hom)).1 ?_⟩
  · rw [hr, ← h.1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hg,
      F.map_comp, ← Category.id_comp e.hom, ← tensorHom_comp_tensorHom_assoc, Category.id_comp,
      ← hμ, id_tensorHom]
    simp
  · rw [hr, ← h.2, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, hg,
      F.map_comp, ← Category.id_comp e.hom, ← tensorHom_comp_tensorHom_assoc, Category.id_comp,
      ← hμ, tensorHom_id]
    simp

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- Endomorphisms of the algebra of a wall as a bimodule are such in the product of more regions. -/
theorem isBimoduleEnd_wallFunctor {S R : Finset ι} (hR : S ⊆ R) (w : WallAmong P S)
    {g : w.1.surface.obj ⟶ w.1.surface.obj}
    (hg : IsBimoduleEnd (w.mon E) ((wallFunctor P E S w.2.1 w.2.2).map g)) :
    IsBimoduleEnd (WallAmong.mon E ⟨w.1, hR w.2.1, hR w.2.2⟩)
      ((wallFunctor P E R (hR w.2.1) (hR w.2.2)).map g) := by
  let ω := wallInclusionIso P E hR w.2.1 w.2.2
  have := isMonoidal_wallInclusionIso P E hR w.2.1 w.2.2
  exact isBimoduleEnd_map (regionInclusion E hR)
    (Functor.mapMonCompIso.symm.app ⟨w.1.surface.obj⟩ ≪≫
      (Functor.mapMonNatIso ω).app ⟨w.1.surface.obj⟩) hg (by
      change (𝟙 _ ≫ ω.hom.app w.1.surface.obj) ≫ _ = _ ≫ 𝟙 _ ≫ ω.hom.app w.1.surface.obj
      rw [Category.id_comp]
      exact (ω.hom.naturality g).symm)

end FurtherNotions.RTDefect

end
