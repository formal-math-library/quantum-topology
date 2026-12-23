/-
The weight space of an extremal vector of an integrable highest weight module is a line.
-/
import Canon.Lemmas.Crystal.ExtremalLongest
import Canon.Lemmas.Crystal.ExtremalWord

/-!
# The weight space of an extremal vector

The braid operators of a reduced word carry the weight space of its extremal vector into that of
the highest weight, which is a line.

## Main results

* `FloerLinks.Webster.exists_eq_smul_extremalVector`: the statement.
-/

universe u

open QuantumGroup

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The weight space of the extremal vector of a reduced word is a line. -/
theorem exists_eq_smul_extremalVector (hC : C.IsFiniteType) (n : I → ℕ) {l : List I}
    (hl : C.IsReducedWord l) {ν : I →₀ ℕ}
    (hν : IntegrableModule.RootForm.extremalVector C n l ∈
      IntegrableModule.RootForm.weightSpace C n ν)
    {z : IntegrableModule.RootForm C n} (hz : z ∈ IntegrableModule.RootForm.weightSpace C n ν) :
    ∃ c : RatFunc ℚ, z = c • IntegrableModule.RootForm.extremalVector C n l := by
  obtain ⟨ν', -, -, hS⟩ := IntegrableModule.RootForm.prod_braidOp_extremalVector C n hC hl
  let P := (l.reverse.map (IntegrableModule.RootForm.braidOp C n)).prod
  let wt := IntegrableModule.RootForm.rootWeight C n
  have key : ∀ j, ∀ y ∈ IntegrableModule.RootForm.weightSpace C n ν,
      IntegrableModule.opTorus C n (RootDatum.rootLattice C) wt
          (C.wordProd l.reverse (Finsupp.single j 1)) (P y) =
        ((RatFunc.X : RatFunc ℚ) ^ IntegrableModule.torusExp C (RootDatum.rootLattice C) wt
          ((RootDatum.rootLattice C).root j) ν) • P y := fun j y hy => by
    have h := LinearMap.congr_fun
      (IntegrableModule.RootForm.prod_map_braidOp_mul_opK C n hC l.reverse j) y
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [← IntegrableModule.opTorus_root C n (RootDatum.rootLattice C) (wt := wt)
        (IntegrableModule.RootForm.rootWeight_root C n) j,
      IntegrableModule.opTorus_of_mem C n _ wt _ hy, map_smul] at h
    exact h.symm
  have hz0 : P z ∈ IntegrableModule.RootForm.weightSpace C n 0 := by
    refine IntegrableModule.RootForm.mem_weightSpace_zero_of_opTorus_wordProd C n hC l.reverse
      fun j => ?_
    have h := key j _ hν
    rw [hS, IntegrableModule.opTorus_of_mem C n _ wt _
      (IntegrableModule.vector_mem_weightSpace C n)] at h
    rw [smul_left_injective (RatFunc ℚ) (IntegrableModule.vector_ne_zero C n) h]
    exact key j z hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((IntegrableModule.weightSpace_zero C n).le hz0)
  refine ⟨c, IntegrableModule.RootForm.prod_map_braidOp_injective C n hC l.reverse ?_⟩
  rw [map_smul, hS]
  exact hc.symm

end FloerLinks.Webster
