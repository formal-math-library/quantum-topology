/-
The value of a cup product on a homology class through the cap product.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.AlgebraicTopology.CohomologyRing

/-!
# Cup products on homology classes

The value of `U ∪ m` on a class `w` is the value of `U` on the cap product `m ∩ w`.

## Main results

* `FurtherTheorems.JohnsonMassey.kronecker_cupProduct_eq_of_isCapProduct`: the adjunction.
* `FurtherTheorems.JohnsonMassey.kronecker_cupProduct_comm`: classes of degree one and two commute.
-/

open CategoryTheory AlgebraicTopology

namespace FurtherTheorems.JohnsonMassey

variable {Z : Type} [TopologicalSpace Z]

/-- The chain of a cycle of the singular chain complex has no boundary. -/
theorem singularChainBoundary_iCycles {d : ℕ} (c : (singularChainComplexB ℤ Z).cycles d) :
    singularChainBoundary Z d (singularChainLinearEquivFinsupp ℤ Z d
      (((singularChainComplexB ℤ Z).iCycles d).hom c)) = 0 := by
  cases d with
  | zero => rfl
  | succ n =>
    have h : (((singularChainComplexB ℤ Z).d (n + 1) n).hom
        (((singularChainComplexB ℤ Z).iCycles (n + 1)).hom c)) = 0 :=
      congrArg (fun f => f.hom c) ((singularChainComplexB ℤ Z).iCycles_d (n + 1) n)
    exact (LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp n)
      _).trans ((congrArg (singularChainLinearEquivFinsupp ℤ Z n) h).trans (map_zero _))

/-- The value of the cup product `U ∪ m` on `w` is the value of `U` on the cap product `m ∩ w`. -/
theorem kronecker_cupProduct_eq_of_isCapProduct {p q : ℕ} (U : singularCohomologyB ℤ Z ℤ p)
    {m : singularCohomologyB ℤ Z ℤ q} {w : (singularHomologyB ℤ (p + q)).obj (TopCat.of Z)}
    {y : (singularHomologyB ℤ p).obj (TopCat.of Z)} (h : IsCapProduct m w y) :
    singularCohomologyB.kronecker ℤ Z ℤ (p + q) (cupProductB (LinearMap.mul ℤ ℤ) U m) w =
      singularCohomologyB.kronecker ℤ Z ℤ p U y := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ U
  obtain ⟨α, c, rfl, rfl, rfl⟩ := h
  obtain ⟨c', hc', hcl⟩ := exists_cycles_singularChainEval_eq_cochainCup
    (α : singularCochain Z ℤ q) α.2 _ (singularChainBoundary_iCycles c)
  rw [← hcl]
  exact (singularCocycleEval_homologyπ ℤ _ c).trans ((hc' φ).symm.trans
    (singularCocycleEval_homologyπ ℤ φ c').symm)

/-- Classes of degree one and two of a space commute. -/
theorem kronecker_cupProduct_comm (u : singularCohomologyB ℤ Z ℤ 1)
    (m : singularCohomologyB ℤ Z ℤ 2) (w : (singularHomologyB ℤ 3).obj (TopCat.of Z)) :
    singularCohomologyB.kronecker ℤ Z ℤ 3 (cupProductB (LinearMap.mul ℤ ℤ) (p := 2) (q := 1) m u)
        w =
      singularCohomologyB.kronecker ℤ Z ℤ 3
        (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u m) w := by
  have h := gradedMonoid_mk_cupProductB_comm (LinearMap.mul ℤ ℤ) (p := 2) (q := 1) m u
  have h' := eq_of_heq (Sigma.mk.inj h).2
  rw [show ((-1 : ℤ) ^ (2 * 1)) = 1 by norm_num, one_smul] at h'
  refine (congrArg (fun z => singularCohomologyB.kronecker ℤ Z ℤ 3 z w) h').trans ?_
  rw [show (LinearMap.mul ℤ ℤ).flip = LinearMap.mul ℤ ℤ from
    LinearMap.ext fun x => LinearMap.ext fun y => mul_comm y x]

end FurtherTheorems.JohnsonMassey
