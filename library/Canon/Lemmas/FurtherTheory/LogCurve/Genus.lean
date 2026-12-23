/-
The genus from a basis of holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.Coefficient

/-!
# Holomorphic forms as functions

Holomorphic one-forms are determined by their coefficients in the preferred charts, so that a basis
of these functions gives the dimension of the space of forms.

## Main definitions

* `FurtherTheory.Marking.coefficient`: the coefficients of holomorphic forms.

## Main results

* `FurtherTheory.Marking.finrank_eq_of_basis`: the number of elements of a basis is the genus.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface StableMappingClass.Moduli
open FurtherTheory.RiemannRelations
open scoped Topology Manifold

namespace FurtherTheory.Marking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficients of a holomorphic form in the preferred charts. -/
def coefficient (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    holomorphicOneForms X →ₗ[ℂ] X → ℂ where
  toFun θ p := θ.1 (chartMem p) (chartAt ℂ p p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- They determine the form. -/
theorem coefficient_injective : Function.Injective (coefficient X) := fun θ φ h =>
  Subtype.ext <| by
    rw [← formOf_coefficient θ.2, ← formOf_coefficient φ.2]
    exact congrArg formOf h

variable [RiemannSurface X] {g : ℕ} {η : Fin g → X → ℂ}

/-- The form of the coefficients of holomorphic forms has these coefficients. -/
theorem coefficient_sum
    (hη : ∀ i p, AnalyticAt ℂ (chartCoeff (η i) p) (extChartAt 𝓘(ℂ) p p)) (c : Fin g → ℂ) :
    coefficient X (∑ i, c i • ⟨formOf (η i), formOf_mem (hη i)⟩) = ∑ i, c i • η i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (c i • ·) (funext fun p => formOf_self (η i) p)

/-- A basis of the holomorphic forms has as many elements as the genus. -/
theorem finrank_eq_of_basis
    (hη : ∀ i p, AnalyticAt ℂ (chartCoeff (η i) p) (extChartAt 𝓘(ℂ) p p))
    (hs : ∀ f, (∀ p, AnalyticAt ℂ (chartCoeff f p) (extChartAt 𝓘(ℂ) p p)) →
      ∃! c : Fin g → ℂ, f = ∑ i, c i • η i) :
    Module.finrank ℂ (holomorphicOneForms X) = g := by
  set b : Fin g → holomorphicOneForms X := fun i => ⟨formOf (η i), formOf_mem (hη i)⟩
  have hli : LinearIndependent ℂ b := Fintype.linearIndependent_iff.2 fun c hc i => by
    obtain ⟨d, -, hd⟩ := hs 0 fun p => (analyticAt_const (v := (0 : ℂ))).congr
      (Eventually.of_forall fun z => (zero_mul _).symm)
    have h1 := hd c (by show 0 = ∑ i, c i • η i; rw [← coefficient_sum hη, hc, map_zero])
    have h2 := hd 0 (by simp)
    exact congrFun (h1.trans h2.symm) i
  have hsp : ⊤ ≤ Submodule.span ℂ (range b) := fun θ _ => by
    obtain ⟨c, hc, -⟩ := hs (coefficient X θ) (analyticAt_chartCoeff θ.2)
    rw [coefficient_injective (hc.trans (coefficient_sum hη c).symm)]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end FurtherTheory.Marking

end
