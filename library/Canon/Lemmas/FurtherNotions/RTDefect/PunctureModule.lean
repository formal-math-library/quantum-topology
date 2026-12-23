/-
The actions of the walls at a puncture.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.StrandEnds
import Canon.Lemmas.FurtherNotions.RTDefect.LineMultimodule

/-!
# The walls at a puncture act

The object at a puncture is a module over the algebra of every positive wall and over the opposite
algebra of every negative one.

## Main results

* `FurtherNotions.RTDefect.isSignedAction_actions`: the walls at a puncture act.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

section Actions

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

omit [BraidedCategory B] in
/-- An action may be carried along an isomorphism. -/
theorem isAction_conj {A : Mon B} {M N : B} {a : A.X ⊗ M ⟶ M} (h : IsAction A a) (e : M ≅ N) :
    IsAction A (A.X ◁ e.inv ≫ a ≫ e.hom) := by
  refine ⟨?_, ?_⟩
  · rw [← whisker_exchange_assoc, reassoc_of% h.1]
    simp
  · rw [← whisker_exchange_assoc, reassoc_of% h.2, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
    monoidal

/-- The twist turns a multiplication after a crossing into one after the inverse crossing. -/
theorem conj_braiding_comp {θ : 𝟭 B ≅ 𝟭 B} (h : IsTwist θ) {X : B} (m : X ⊗ X ⟶ X) :
    X ◁ θ.hom.app X ≫ ((β_ X X).hom ≫ m) ≫ θ.inv.app X =
      θ.inv.app X ▷ X ≫ (β_ X X).inv ≫ m := by
  have h₁ : m ≫ θ.hom.app X = θ.hom.app (X ⊗ X) ≫ m := θ.hom.naturality m
  have h₂ : θ.inv.app X ▷ X ≫ (θ.hom.app X ⊗ₘ θ.hom.app X) = X ◁ θ.hom.app X := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    simp
  rw [← cancel_mono (θ.hom.app X)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [h₁, h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← h₂]
  simp

/-- An algebra acts on itself from both sides. -/
theorem isSignedAction_regularAct {θ : 𝟭 B ≅ 𝟭 B} (h : IsTwist θ) (first : Bool) (s : ℤˣ)
    (A : Mon B) : IsSignedAction A s (regularAct θ first s A) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨MonObj.one_mul _, MonObj.mul_assoc _⟩
  · rintro rfl
    let A' := Mon.braidedOpposite A
    have h₀ : IsAction A' ((β_ A.X A.X).hom ≫ MonObj.mul) :=
      ⟨MonObj.one_mul A'.X, MonObj.mul_assoc A'.X⟩
    cases first
    · have h₁ : regularAct θ false (-1) A = (β_ A.X A.X).hom ≫ MonObj.mul := by
        simp [regularAct, strandCrossing]
      exact (congrArg (IsAction A') h₁).mpr h₀
    · have h₁ := conj_braiding_comp h (MonObj.mul (X := A.X))
      exact (congrArg (IsAction A') h₁).mp (isAction_conj h₀ (θ.symm.app A.X))

end Actions

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The walls at a puncture act on its object. -/
theorem isSignedAction_actions {R : Finset ι} (X : StrandLabel P E R) {e : WallAction P E X.obj}
    (he : e ∈ X.actions) : IsSignedAction (e.1.mon E) e.2.1 e.2.2 := by
  match X with
  | .inl x =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact (lineMultimodule x.1 x.2).2.1 i
  | .inr w =>
    rcases List.mem_pair.1 he with rfl | rfl <;>
      exact isSignedAction_regularAct (regionProduct E R).isTwist _ _ _

/-- So do the walls at a puncture behind the equator and in front of it. -/
theorem isSignedAction_of_mem_ends {d : EquatorialSphere P E} {b : Bool}
    {i : Fin (d.marks b).length} {behind : Bool} {e : ℕ × WallAction P E (d.obj b i)}
    (he : e ∈ d.ends b i behind) : IsSignedAction (e.2.1.mon E) e.2.2.1 e.2.2.2 :=
  isSignedAction_actions _ (List.mem_of_mem_drop (List.of_mem_zip he).2)

end FurtherNotions.RTDefect

end
