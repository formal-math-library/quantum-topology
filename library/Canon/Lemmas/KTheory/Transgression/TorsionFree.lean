/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexSection
import Canon.Lemmas.SingularCohomology.CoefficientMap

/-!
# Real classes of a base with a contractible total space

When the simplices of a space `B` have compatible lifts to a contractible space up to a dimension
`n`, an integral class of degree `n + 1` on `B` is determined by its real image.

## Main results

* `Supplements.eq_zero_of_coefficientClassMap_eq_zero`
-/

open AlgebraicTopology

noncomputable section

namespace Supplements

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- On a contractible space each cocycle of positive degree bounds. -/
theorem exists_singularCoboundary_eq [ContractibleSpace E] {R : Type} [CommRing R] {n : ℕ}
    (φ : singularCocyclesB R E R (n + 1)) : ∃ ψ, singularCoboundary R E R n ψ = φ.1 := by
  have := subsingleton_singularCohomology_of_contractibleSpace R E R n.succ_ne_zero
  have h := singularCohomologyB.mk_eq_mk_iff.1 (this.elim (Submodule.Quotient.mk φ) 0)
  exact (congrArg (· ∈ singularCoboundariesB R E R (n + 1)) (sub_zero φ.1)).mp h

/-- **An integral class with the real image zero is zero** when the simplices of the base have
compatible lifts to a contractible space up to the dimension below its degree. -/
theorem eq_zero_of_coefficientClassMap_eq_zero [ContractibleSpace E] {p : C(E, B)} {n : ℕ}
    (S : SimplexSection p (n + 1)) {lam : singularCohomologyB ℤ B ℤ (n + 1 + 1)}
    (h : coefficientClassMap (Int.castRingHom ℝ) (n + 1 + 1) lam = 0) : lam = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ lam
  obtain ⟨η, hη⟩ : (coefficientCocycleMap (Int.castRingHom ℝ) (n + 1 + 1) α).1 ∈
      singularCoboundariesB ℝ B ℝ (n + 1 + 1) :=
    (congrArg (· ∈ singularCoboundariesB ℝ B ℝ (n + 1 + 1)) (sub_zero _)).mp
      (singularCohomologyB.mk_eq_mk_iff.1 h)
  -- the pull-back to the total space bounds
  obtain ⟨β, hβ⟩ := exists_singularCoboundary_eq (singularCocycleMap ℤ ℤ (n + 1 + 1) p α)
  obtain ⟨c, hc⟩ := exists_singularCoboundary_eq (R := ℝ) (n := n)
    ⟨singularCochainMap ℝ ℝ (n + 1) p η - fun s => Int.castRingHom ℝ (β s), by
      rw [mem_singularCocycles_iff, map_sub, singularCoboundary_comp_ringHom, hβ,
        ← singularCochainMap_singularCoboundary, hη]
      exact sub_self _⟩
  let β' : singularCochain B ℤ (n + 1) := fun s =>
    β (SingularSimplex.ofMap (S.lift (n + 1) (SingularSimplex.toMap s)))
  let c' : singularCochain B ℝ n := fun s =>
    c (SingularSimplex.ofMap (S.lift n (SingularSimplex.toMap s)))
  have key : η = (fun s => Int.castRingHom ℝ (β' s)) + singularCoboundary ℝ B ℝ n c' := by
    funext s
    obtain ⟨σ, rfl⟩ : ∃ σ', SingularSimplex.ofMap σ' = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    have h₁ := congrFun hc (SingularSimplex.ofMap (S.lift (n + 1) σ))
    have h₂ : singularCochainMap ℝ ℝ (n + 1) p η (SingularSimplex.ofMap (S.lift (n + 1) σ)) =
        η (SingularSimplex.ofMap σ) :=
      congrArg (fun k => η (SingularSimplex.ofMap k)) (S.comp_lift (n + 1) le_rfl σ)
    have h₃ : singularCoboundary ℝ B ℝ n c' (SingularSimplex.ofMap σ) =
        singularCoboundary ℝ E ℝ n c (SingularSimplex.ofMap (S.lift (n + 1) σ)) := by
      rw [singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun k => (-1 : ℤ) ^ (i : ℕ) • c (SingularSimplex.ofMap k))
        (S.lift_face n n.lt_succ_self σ i).symm
    exact (sub_eq_iff_eq_add'.1 (h₂ ▸ h₁.symm)).trans (congrArg _ h₃.symm)
  refine singularCohomologyB.mk_eq_mk_iff.2 ⟨β', (Eq.trans ?_ (sub_zero α.1).symm)⟩
  have h₁ := hη
  rw [key, map_add, singularCoboundary_comp_ringHom, singularCoboundary_singularCoboundary,
    add_zero] at h₁
  exact funext fun s => Int.cast_injective (congrFun h₁ s)

end Supplements
