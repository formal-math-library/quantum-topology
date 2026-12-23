import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.CofibreArrows
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.SquareColimit
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Suspension is right exact

A functorial choice of suspension squares in a quasicategory with finite colimits exhibits its
suspension as a pushout of the identity and two functors with zero values, so suspension is right
exact.

## Main results

* `InfinityCat.isRightExact_suspensionCorner`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J : SSet.{u}} [Quasicategory J]

/-- **Suspension is right exact**, as are the other corners of a functorial choice of suspension
squares. -/
theorem isRightExact_suspensionCorner (hJ : SSet.HasFiniteColimits J)
    {σ : J ⟶ (suspensionDiagrams J : SSet.{u})}
    (h₀ : σ ≫ (suspensionDiagrams J).ι ≫ SSet.evalAt J (unitSquareVertex 0 0) = 𝟙 J)
    (q : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    SSet.IsRightExact (σ ≫ (suspensionDiagrams J).ι ≫ SSet.evalAt J q) := by
  let g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom J).obj J := flipHom (σ ≫ (suspensionDiagrams J).ι)
  have hg : ∀ q, σ ≫ (suspensionDiagrams J).ι ≫ SSet.evalAt J q = homOfVertex (g.app _ q) :=
    fun q => by
      rw [← flipHom_comp_evalAt, flipHom_flipHom, Category.assoc]
  have hval : ∀ q x, (homOfVertex (g.app _ q)).app _ x = (homOfVertex (σ.app _ x).1).app _ q :=
    fun q x => by
      rw [← hg]
      exact evalAt_app_eq_homOfVertex_app (σ.app _ x).1 q
  have hmem := fun x => (mem_suspensionDiagrams_iff _).1 (σ.app _ x).2
  have hzero : ∀ q, (∀ x, IsZeroVertex J ((homOfVertex (σ.app _ x).1).app _ q)) →
      SSet.IsRightExact (homOfVertex (g.app _ q)) := fun q hq =>
    (isRightExact_and_isStronglyInitial_of_values hJ fun x => by
      rw [evalAt_app_eq_homOfVertex_app, hval]
      exact isStronglyInitial_of_isHomInitial (hq x).1).1
  have h₀₀ : SSet.IsRightExact (homOfVertex (g.app _ (unitSquareVertex 0 0))) := by
    rw [← hg, h₀]
    exact (isEquivalence_identity J).isRightExact
  have h₁₀ := hzero (unitSquareVertex 1 0) fun x => (hmem x).2
  have h₀₁ := hzero (unitSquareVertex 0 1) fun x => (hmem x).1.1
  rw [hg]
  obtain ⟨i, j, rfl⟩ : ∃ i j, q = unitSquareVertex i j := ⟨_, _, eq_unitSquareVertex q⟩
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  refine isRightExact_of_isColimitCocone hJ (L := squareSpan)
    (h := squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ g) (isColimitCocone_of_evalAt ?_ fun x => ?_)
    fun l => ?_
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const]
    rfl
  · have e : g ≫ SSet.evalAt J x = homOfVertex (σ.app _ x).1 := flipHom_comp_evalAt _ x
    simp only [Category.assoc]
    rw [e, evalAt_app_eq_homOfVertex_app, hval]
    exact (isPushoutSquare_iff_squareSpan _).1 (hmem x).1.2
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp]
    by_cases hl : l ∈ spanFirstCorner.obj (op ⦋0⦌)
    · have e : l.1 = unitSquareVertex 0 0 :=
        (congrArg (fun φ : (spanFirstCorner.{u} : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) ⟨l, hl⟩)
          spanFirstCorner_ι_comp).trans (const_app_vertex _ _)
      exact (congrArg (fun q => SSet.IsRightExact (homOfVertex (g.app _ q))) e).mpr h₀₀
    · rcases eq_of_notMem_spanFirstCorner hl with h | h
      · exact (congrArg (fun q => SSet.IsRightExact (homOfVertex (g.app _ q))) h).mpr h₁₀
      · exact (congrArg (fun q => SSet.IsRightExact (homOfVertex (g.app _ q))) h).mpr h₀₁

end InfinityCat
