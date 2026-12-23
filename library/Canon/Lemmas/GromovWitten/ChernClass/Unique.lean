/-
Existence and uniqueness of the Chern classes of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ProductBundle

/-!
# Existence and uniqueness of Chern classes

An orbibundle of weights one over a compact Hausdorff space has exactly one family of Chern classes:
the coefficients of its equivariant Euler class.

## Main results

* `GromovWitten.Orbibundle.existsUnique_isChernClasses`.
-/

open AlgebraicTopology Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- The cohomology of the empty space. -/
theorem subsingleton_complexCohomology {X : Type} [TopologicalSpace X] [IsEmpty X] :
    Subsingleton (ComplexCohomology X) := by
  have h (n : ℕ) : Subsingleton (singularCochain X ℂ n) := ⟨fun _ _ => funext fun σ =>
    (IsEmpty.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))).elim⟩
  have h' (n : ℕ) : Subsingleton (singularCohomologyB ℂ X ℂ n) :=
    Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  exact ⟨fun _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩

/-- The Chern classes of a bundle over the empty space. -/
theorem isChernClasses_of_isEmpty {V B : Type} [TopologicalSpace V] [TopologicalSpace B]
    [MulAction ℂ V] [IsEmpty B] (p : C(V, B)) (r : ℕ) (c : ℕ → ComplexCohomology B) :
    IsChernClasses p r c := by
  have := subsingleton_complexCohomology (X := B)
  have : IsEmpty V := Function.isEmpty p
  have : IsEmpty (ProjectiveCompletion V) :=
    ⟨fun x => Quot.inductionOn x fun q => isEmptyElim q.1.1⟩
  have := subsingleton_complexCohomology (X := ProjectiveCompletion V)
  refine ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩,
    ⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim⟩, 0, isEmptyElim,
    ⟨0, Subsingleton.elim _ _, Submodule.zero_mem _, isEmptyElim⟩, Subsingleton.elim _ _⟩

/-- **An orbibundle has exactly one family of Chern classes.** -/
theorem Orbibundle.existsUnique_isChernClasses {B : Type} [TopologicalSpace B] [CompactSpace B]
    [T2Space B] {D r : ℕ} {chart : B → OrbifoldChart D B} {w : Fin r → ℕ} (E : Orbibundle chart w)
    (hw : ∀ i, w i = 1) : ∃! c, IsChernClasses E.proj r c := by
  cases isEmpty_or_nonempty B
  · have := subsingleton_complexCohomology (X := B)
    exact ⟨0, isChernClasses_of_isEmpty _ _ _, fun _ _ => Subsingleton.elim _ _⟩
  exact ⟨_, (FixedMaps.isChernClasses_iff_eulerOfRank E hw).2 fun _ => rfl, fun c hc =>
    funext ((FixedMaps.isChernClasses_iff_eulerOfRank E hw).1 hc)⟩

end GromovWitten
