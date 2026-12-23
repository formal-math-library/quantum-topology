import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Extending homotopies along invertible edges

In a quasicategory a homotopy given on a simplicial subset with all the vertices, together with
one of its ends, extends as soon as its edges at the first vertices of the new simplices (for the
end `0`), or at their last vertices (for the end `1`), are invertible.

## Main results

* `InfinityCat.exists_extension_zero_of_invertible`.
* `InfinityCat.exists_extension_one_of_invertible`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X] {B : SSet.{u}}

/-- An invertible edge of a quasicategory is coCartesian over the point. -/
theorem isCoCartesianEdge_of_invertible {e : X _⦋1⦌} (he : X.IsInvertibleEdge e) :
    IsCoCartesianEdge (stdSimplex.isTerminalObj₀.from X) e :=
  fun n σ₀ τ w hd => by
    have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
      stdSimplex.isTerminalObj₀).1 inferInstance
    have := HomInitial.quasicategory_point.{u}
    obtain ⟨I⟩ := he
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨I.ofEq hd.symm⟩

/-- A homotopy given on a simplicial subset `A` with all the vertices, and its end `0`, extend
when its edges over the first vertices of the new simplices are invertible. -/
theorem exists_extension_zero_of_invertible (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X) (w : B ⟶ X)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → X.IsInvertibleEdge (SSet.yonedaEquiv (lift (𝟙 Δ[1])
        (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) ≫ g))) :
    ∃ l : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ l = w := by
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨l, h₁, h₂, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from X) A hA
    g w (stdSimplex.isTerminalObj₀.from _) hgw (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b hb hbA =>
      isCoCartesianEdge_of_invertible (hedge n b hb hbA)
  exact ⟨l, h₁, h₂⟩

/-- A homotopy given on a simplicial subset `A` with all the vertices, and its end `1`, extend
when its edges over the last vertices of the new simplices are invertible. -/
theorem exists_extension_one_of_invertible (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X) (w : B ⟶ X)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → X.IsInvertibleEdge (SSet.yonedaEquiv (lift (𝟙 Δ[1])
        (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩) ≫ g))) :
    ∃ l : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l = w := by
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 inferInstance
  have := HomInitial.quasicategory_point.{u}
  obtain ⟨l, h₁, h₂, -⟩ := exists_lift_homotopy_one (p := stdSimplex.isTerminalObj₀.from X) A hA
    g w (stdSimplex.isTerminalObj₀.from _) hgw (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b hb hbA => by
      obtain ⟨I⟩ := hedge n b hb hbA
      exact ⟨I.ofEq rfl⟩
  exact ⟨l, h₁, h₂⟩

end InfinityCat
