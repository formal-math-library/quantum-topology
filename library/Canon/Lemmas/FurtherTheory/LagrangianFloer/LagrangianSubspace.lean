/-
Lagrangian subspaces of a complex symplectic vector space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Lagrangian subspaces

A subspace of half the dimension on which a nondegenerate alternating form vanishes is its own
orthogonal complement.

## Main definitions

* `FurtherTheory.LagrangianFloer.bilinForm`: the bilinear form of an alternating form of degree two.

## Main results

* `FurtherTheory.LagrangianFloer.exists_eq_of_orthogonal`
-/

open Module

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The bilinear form of an alternating form of degree two. -/
def bilinForm (s : E [⋀^Fin 2]→L[ℂ] ℂ) : LinearMap.BilinForm ℂ E :=
  have e : ∀ a b c : E, Function.update ![a, b] 1 c = ![a, c] := fun a b c => by
    ext i
    fin_cases i <;> rfl
  LinearMap.mk₂ ℂ (fun a b => s ![a, b]) (fun a a' _ => s.vecCons_add _ a a')
    (fun c a _ => s.vecCons_smul _ c a)
    (fun a b b' => by
      have h := s.map_update_add ![a, b] 1 b b'
      rwa [e, e, e] at h)
    (fun c a b => by
      have h := s.map_update_smul ![a, b] 1 c b
      rwa [e, e] at h)

/-- The bilinear form is alternating. -/
theorem bilinForm_isAlt (s : E [⋀^Fin 2]→L[ℂ] ℂ) : (bilinForm s).IsAlt := fun a =>
  s.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

/-- **Lagrangian subspaces**: a subspace of half the dimension on which a nondegenerate form vanishes
contains all vectors that are orthogonal to it. -/
theorem exists_eq_of_orthogonal [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {s : E [⋀^Fin 2]→L[ℂ] ℂ} (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) {D : F →L[ℂ] E}
    (hD : Function.Injective D) (hdim : finrank ℂ E = 2 * finrank ℂ F)
    (h : ∀ v w, s ![D v, D w] = 0) {w : E} (hw : ∀ v, s ![D v, w] = 0) : ∃ v, D v = w := by
  have hB : LinearMap.BilinForm.Nondegenerate (bilinForm s) :=
    (bilinForm_isAlt s).isRefl.nondegenerate_iff_separatingLeft.2 hs
  have h1 : LinearMap.range D.toLinearMap ≤
      LinearMap.BilinForm.orthogonal (bilinForm s) (LinearMap.range D.toLinearMap) := by
    rintro _ ⟨v, rfl⟩ _ ⟨u, rfl⟩
    exact h u v
  have h2 : finrank ℂ (LinearMap.range D.toLinearMap) = finrank ℂ F :=
    LinearMap.finrank_range_of_inj hD
  have h3 := Submodule.eq_of_le_of_finrank_eq h1 (by
    rw [LinearMap.BilinForm.finrank_orthogonal hB, h2]
    omega)
  have h4 : w ∈ LinearMap.BilinForm.orthogonal (bilinForm s) (LinearMap.range D.toLinearMap) := by
    rintro _ ⟨v, rfl⟩
    exact hw v
  rw [← h3] at h4
  exact h4

end FurtherTheory.LagrangianFloer

end
