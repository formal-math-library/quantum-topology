/-
The hypotheses of the operator calculus for the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.CalcU
import Canon.Lemmas.KacMoody.StandardDatum

/-!
# The 2-category of Khovanov and Lauda and its matrix `Q`

The operator calculus of `Canon.Lemmas.KacMoody.CalcU` applies to every presentation whose
relations contain the common relations and the relations of the second duality. This file
records that the relations of the 2-category `KacMoody.U` do (`KacMoody.U.hasCoreRel`,
`KacMoody.U.hasLeftRel`), and the two properties of the matrix of Khovanov and Lauda used with
it: `Q_ji(u, v) = Q_ij(v, u)` (`KacMoody.standardDatum_swap`) and the coefficient of
`u ^ (-a_ij)` in `Q_ij` is a unit (`KacMoody.isUnit_coeff_standardDatum`). That the other
monomials of `Q_ij` have a smaller power of `u` is `KacMoody.standardDatum_support` of
`Canon.Lemmas.KacMoody.SerreLift`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The relations of the 2-category of Khovanov and Lauda contain the common relations. -/
instance U.hasCoreRel :
    HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_left⟩

/-- The relations of the 2-category of Khovanov and Lauda contain the relations of the second
duality. -/
instance U.hasLeftRel :
    HasLeftRel α h Q c (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_right⟩

variable (k) (C : QuantumGroup.CartanDatum I)

/-- The matrix of Khovanov and Lauda satisfies `Q_ji(u, v) = Q_ij(v, u)`. -/
theorem standardDatum_swap (i j : I) :
    standardDatum k C j i =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (standardDatum k C i j) := by
  classical
  by_cases hij : i = j
  · subst hij
    simp [standardDatum]
  · have hji : j ≠ i := fun e => hij e.symm
    by_cases h0 : C.cartan i j = 0
    · have h0' : C.cartan j i = 0 := (cartan_eq_zero_comm C i j).1 h0
      simp [standardDatum, hij, hji, h0, h0']
    · have h0' : C.cartan j i ≠ 0 := fun e => h0 ((cartan_eq_zero_comm C i j).2 e)
      simp [standardDatum, hij, hji, h0, h0', add_comm]

/-- For `i ≠ j` the coefficient of `u ^ (-a_ij)` in the entry `Q_ij` of the matrix of Khovanov
and Lauda is a unit. -/
theorem isUnit_coeff_standardDatum {i j : I} (hij : i ≠ j) :
    IsUnit ((standardDatum k C i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)) := by
  classical
  by_cases h0 : C.cartan i j = 0
  · simp [standardDatum, hij, h0]
  · have hpos : (-C.cartan i j).toNat ≠ 0 := by
      have := C.cartan_nonpos i j hij
      omega
    have hne : Finsupp.single (1 : Fin 2) (-C.cartan j i).toNat ≠
        Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat := fun e => by
      have h1 := DFunLike.congr_fun e (0 : Fin 2)
      simp at h1
      exact hpos h1.symm
    simp [standardDatum, hij, h0, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      hne]

end KacMoody
