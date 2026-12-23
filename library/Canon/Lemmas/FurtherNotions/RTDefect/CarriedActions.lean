/-
Actions that monoidal functors carry.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleMap

/-!
# Actions under monoidal functors

A monoidal functor `F` carries an action of an algebra on an object.  Here are the comparisons of
the results for composite functors and along isomorphisms.

* `FurtherNotions.RTDefect.whiskerRight_comp_imageAct`: two functors in turn.
* `FurtherNotions.RTDefect.exists_map_action`, `FurtherNotions.RTDefect.map_action_comp`: actions that come
  from another category.
* `FurtherNotions.RTDefect.inv_whiskerRight_mul_comp`,
  `FurtherNotions.RTDefect.inv_whiskerRight_braiding_mul_comp`,
  `FurtherNotions.RTDefect.mul_comp_of_assoc`: the actions of an isomorphic algebra.
-/

open CategoryTheory MonoidalCategory FurtherTheory.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherNotions.RTDefect

variable {B B' B'' : Type*} [Category* B] [Category* B'] [Category* B''] [MonoidalCategory B]
  [MonoidalCategory B'] [MonoidalCategory B'']

/-- The image of an action under two functors in turn. -/
theorem whiskerRight_comp_imageAct [BraidedCategory B] [BraidedCategory B'] [BraidedCategory B'']
    (F : B ⥤ B') (G : B' ⥤ B'') [F.Braided] [G.Braided] {A M : B} (a : A ⊗ M ⟶ M) {Y : B'} {Z : B''}
    (u : Y ⟶ F.obj A) (w : Z ⟶ G.obj Y) :
    (w ≫ G.map u) ▷ _ ≫ imageAct (F ⋙ G) a = w ▷ _ ≫ imageAct G (u ▷ _ ≫ imageAct F a) := by
  simp [imageAct, comp_μ]

/-- An action on an object that comes from another category comes from there too. -/
theorem exists_map_action (G : B ⥤ B') [G.Monoidal] [G.Full] {A X : B} {X' : B'} (e : G.obj X ≅ X')
    (g : G.obj A ⊗ G.obj X ⟶ X') : ∃ a : A ⊗ X ⟶ X, μ G _ _ ≫ G.map a ≫ e.hom = g :=
  ⟨G.preimage (δ G _ _ ≫ g ≫ e.inv), by simp⟩

/-- An action that comes from another category, carried in two steps or at once. -/
theorem map_action_comp {G : B ⥤ B'} {I : B' ⥤ B''} {F : B ⥤ B''} [G.Monoidal] [I.Monoidal]
    [F.Monoidal] (σ : G ⋙ I ≅ F) [NatTrans.IsMonoidal σ.hom] {A X : B} {A' X' : B'} {A'' : B''}
    {a : A ⊗ X ⟶ X} {a' : A' ⊗ X' ⟶ X'} {f : G.obj A ⟶ A'} {e : G.obj X ⟶ X'}
    (h : μ G _ _ ≫ G.map a ≫ e = (f ⊗ₘ e) ≫ a') (ω : I.obj A' ≅ A'') :
    μ F _ _ ≫ F.map a ≫ σ.inv.app X ≫ I.map e =
      ((σ.inv.app A ≫ I.map f ≫ ω.hom) ⊗ₘ (σ.inv.app X ≫ I.map e)) ≫
        ω.inv ▷ _ ≫ μ I _ _ ≫ I.map a' := by
  have h₁ : μ F A X ≫ σ.inv.app (A ⊗ X) =
      (σ.inv.app A ⊗ₘ σ.inv.app X) ≫ μ I _ _ ≫ I.map (μ G A X) :=
    (NatTrans.IsMonoidal.tensor (τ := σ.inv) A X).trans (by rw [comp_μ])
  have h₂ : F.map a ≫ σ.inv.app X = σ.inv.app (A ⊗ X) ≫ I.map (G.map a) := σ.inv.naturality a
  rw [reassoc_of% h₂, reassoc_of% h₁, ← I.map_comp, ← I.map_comp, h, I.map_comp, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open MonObj

/-- An isomorphism of algebras, as one of modules over its target. -/
theorem inv_whiskerRight_mul_comp {A A' : Mon B} (f : A ≅ A') :
    (f.inv.hom ▷ A.X ≫ μ[A.X]) ≫ f.hom.hom = A'.X ◁ f.hom.hom ≫ μ[A'.X] := by
  have h : f.inv.hom ≫ f.hom.hom = 𝟙 A'.X := congrArg Mon.Hom.hom f.inv_hom_id
  rw [Category.assoc, IsMonHom.mul_hom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h,
    Category.id_comp, id_tensorHom]

/-- An isomorphism of algebras, as one of modules over the opposite of its target. -/
theorem inv_whiskerRight_braiding_mul_comp [BraidedCategory B] {A A' : Mon B} (f : A ≅ A') :
    (f.inv.hom ▷ A.X ≫ (β_ A.X A.X).hom ≫ μ[A.X]) ≫ f.hom.hom =
      A'.X ◁ f.hom.hom ≫ (β_ A'.X A'.X).hom ≫ μ[A'.X] := by
  have h : f.inv.hom ≫ f.hom.hom = 𝟙 A'.X := congrArg Mon.Hom.hom f.inv_hom_id
  rw [Category.assoc, Category.assoc, IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.id_comp, id_tensorHom]

/-- An algebra `A` isomorphic to `M` acts on `M` by `n`.  If this is associative, `n` is the product
up to what it does to the unit. -/
theorem mul_comp_of_assoc {M A : Mon B} (f : M ≅ A) {n : M.X ⊗ M.X ⟶ M.X} {t : M.X ⟶ M.X}
    (hn : M.X ◁ η[M.X] ≫ n = (ρ_ M.X).hom ≫ t)
    (h : μ[A.X] ▷ M.X ≫ f.inv.hom ▷ M.X ≫ n =
      (α_ _ _ _).hom ≫ A.X ◁ (f.inv.hom ▷ M.X ≫ n) ≫ f.inv.hom ▷ M.X ≫ n) :
    μ[M.X] ≫ t = M.X ◁ t ≫ n := by
  have hf : f.hom.hom ≫ f.inv.hom = 𝟙 M.X := congrArg Mon.Hom.hom f.hom_inv_id
  have h₁ : (f.hom.hom ⊗ₘ f.hom.hom) ≫ μ[A.X] ≫ f.inv.hom = μ[M.X] := by
    rw [← IsMonHom.mul_hom_assoc, hf, Category.comp_id]
  have h₂ := congrArg ((ρ_ (M.X ⊗ M.X)).inv ≫ (M.X ⊗ M.X) ◁ η[M.X] ≫
    (f.hom.hom ⊗ₘ f.hom.hom) ▷ M.X ≫ ·) h
  simp only [← comp_whiskerRight_assoc, h₁] at h₂
  rw [whisker_exchange_assoc, hn, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc] at h₂
  have h₃ : (f.hom.hom ⊗ₘ f.hom.hom) ▷ M.X ≫ (α_ _ _ _).hom ≫ A.X ◁ (f.inv.hom ▷ M.X ≫ n) ≫
      f.inv.hom ▷ M.X ≫ n = (α_ _ _ _).hom ≫ M.X ◁ n ≫ n := by
    rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id, hf,
      tensorHom_comp_tensorHom_assoc, hf, Category.comp_id, id_tensorHom_id, Category.id_comp,
      id_tensorHom]
  rw [h₂, h₃, tensor_whiskerLeft]
  simp [← whiskerLeft_comp_assoc, hn]

end FurtherNotions.RTDefect
