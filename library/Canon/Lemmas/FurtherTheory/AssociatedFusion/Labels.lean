/-
The labels of the fusion categories associated with orthogonal and symplectic groups.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Associated

/-!
# The labels of an associated fusion category

* `TubaWenzl.IsAssociatedFusionCategory.exists_labelling`: for some second rank the simple objects
  of a fusion category associated with `O(N)` or `Sp(N)` are labelled by one of the label sets of
  section 6.2 of Tuba and Wenzl, the generator by the one box.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.AssociatedFusion

namespace TubaWenzl

universe v u

/-- **The labels of section 6.2.** -/
theorem IsAssociatedFusionCategory.exists_labelling {A : Type u} [Category.{v} A] [Abelian A]
    [Linear ℂ A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A]
    [BraidedCategory A] {symplectic : Bool} {N : ℕ} {q : ℂ} {V : A}
    (h : IsAssociatedFusionCategory symplectic N q V) :
    ∃ (M : ℕ) (S : Set YoungDiagram),
      (symplectic = false ∧ (S = completedLabels N M ∨ S = orthoSymplecticLabels N M) ∨
        symplectic = true ∧ (S = symplecticLabels N M ∨ S = orthoSymplecticLabels M N)) ∧
      S.Finite ∧ ∃ X : YoungDiagram → A, IsBoxRuleLabelling S X ∧ Nonempty (X oneBox ≅ V) := by
  obtain ⟨_, hN, r, l, hl, -, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  have hfin : (GrothendieckRing.simpleClasses A).Finite :=
    GrothendieckRing.finite_simpleClasses ℂ A
  rcases hG with ⟨rfl, hNl, hr⟩ | ⟨rfl, hNl, hr⟩
  · obtain ⟨M, S, hS, hX⟩ := exists_labels_orthogonal hN hfin hl hd hNl hr hK
    exact ⟨M, S, Or.inl ⟨rfl, hS⟩, hX.finite hfin, hX⟩
  · obtain ⟨M, S, hS, hX⟩ := exists_labels_symplectic hN hl hd hNl hr hK
    exact ⟨M, S, Or.inr ⟨rfl, hS⟩, hX.finite hfin, hX⟩

end TubaWenzl
