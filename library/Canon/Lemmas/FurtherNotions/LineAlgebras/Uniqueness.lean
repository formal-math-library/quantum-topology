/-
Algebras on the line are determined by their values on intervals.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.FurtherNotions.LineAlgebras.IntervalOrders

/-!
# Algebras on the line are determined by their values on intervals

A disk of the line is the disjoint union of its components, so the value of an `E₁`-algebra there is
the tensor product of its values on the components.

## Main results

* `FurtherNotions.LineAlgebras.areNaturallyEquivalentOver_of_intervals`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The inclusion of the components is coCartesian. -/
theorem isCoCartesianEdge_ofComponents (X : Fam.{u} (univ : Set ℝ)) :
    IsCoCartesianEdge (IntervalOp.proj univ) (ComposableArrows.mk₁ (ofComponents X)) := by
  refine Fam.isCoCartesianEdge_of_mem_eq _ fun j => subset_antisymm (fun x hx => ?_)
    (iUnion₂_subset fun a ha => (ofComponents X).down.2.2 a j ha)
  obtain ⟨a, ha, hxa⟩ := (isDecomposition_ofComponents X).2 j x hx
  exact mem_iUnion₂.2 ⟨a, ha, hxa⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {B B' : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V}

/-- **Algebras on the line that agree on the families of intervals are equivalent.** -/
theorem areNaturallyEquivalentOver_of_intervals (hB : IsAlgebra univ q B)
    (hB' : IsAlgebra univ q B')
    (h : AreNaturallyEquivalentOver q (intervals ≫ B) (intervals ≫ B')) :
    AreNaturallyEquivalentOver q B B' := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hco : ∀ {B : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V}, IsAlgebra univ q B → ∀ k,
      IsCoCartesianEdge q (SSet.yonedaEquiv
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerveHomotopy counit ≫ B)) := fun {B} hB k => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    refine (congrArg (IsCoCartesianEdge q) (congrArg (B.app _)
      (component_nerveHomotopy counit X))).mpr (hB.2.1.2 _ (isCoCartesianEdge_ofComponents X))
  have h₀ : ∀ B : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V,
      ι₀ ≫ nerveHomotopy counit ≫ B = componentsMap ≫ intervals ≫ B :=
    fun B => (ι₀_nerveHomotopy_assoc counit B).trans rfl
  have h₁ : ∀ B : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V, ι₁ ≫ nerveHomotopy counit ≫ B = B :=
    fun B => (ι₁_nerveHomotopy_assoc counit B).trans (Category.id_comp B)
  have := hB.1.isCoCartesianFibration.areNaturallyEquivalentOver_ends (nerveHomotopy counit ≫ B)
    (nerveHomotopy counit ≫ B')
    (congrArg (nerveHomotopy counit ≫ ·) (hB.2.1.1.trans hB'.2.1.1.symm)) (hco hB) (hco hB')
    (by rw [h₀, h₀]; exact CatTransfer.areNaturallyEquivalentOver_comp_left componentsMap h)
  rwa [h₁, h₁] at this

end FurtherNotions.LineAlgebras

end
