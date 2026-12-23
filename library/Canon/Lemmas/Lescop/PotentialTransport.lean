/-
The potential polynomial under relabellings of a diagram.
-/
import Canon.Lemmas.Lescop.StateSumTransport
import Canon.Lescop.Formula
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The potential polynomial: uniqueness and relabellings

A diagram with an arc has at most one potential polynomial, and a relabelling that keeps the
directions carries the potential polynomial to that of the relabelled diagram, with the same
mixed derivative.

## Main results

* `Lescop.IsPotentialPolynomial.unique`
* `Lescop.exists_isPotentialPolynomial_of_isoCarrying`
-/

noncomputable section

namespace Lescop

open Diagram LinkPoly AddMonoidAlgebra

/-- A variable differs from its inverse. -/
theorem componentVariable_sub_inv_ne_zero (D : PD) (a : D.Component) :
    (componentVariable D a : AddMonoidAlgebra ℤ (D.Component → ℤ)) -
      ((componentVariable D a)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun P => P.coeff (Pi.single a 1)) (sub_eq_zero.1 h)
  have hne : (-Pi.single a 1 : D.Component → ℤ) ≠ Pi.single a 1 := fun e => by
    simpa using congrFun e a
  simp [componentVariable, hne] at h1

/-- A diagram with an arc or a circle has at most one potential polynomial. -/
theorem IsPotentialPolynomial.unique {D : PD} {o : D.Orientation}
    {P P' : AddMonoidAlgebra ℤ (D.Component → ℤ)} (hne : Nonempty (D.Dart ⊕ Fin D.loops))
    (h : IsPotentialPolynomial D o P) (h' : IsPotentialPolynomial D o P') : P = P' :=
  mul_right_cancel₀ (componentVariable_sub_inv_ne_zero D _)
    ((h hne.some).symm.trans (h' hne.some))

/-- A bijection of the components carries the potential polynomial of a diagram to that of
another one, with the same mixed derivative, if each state sum of the latter is one of the former
read at the variables carried along. -/
theorem exists_isPotentialPolynomial_of_componentEquiv {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (ε : D.Component ≃ D'.Component)
    (hsum : ∀ b : D.Dart ⊕ Fin D.loops, ∃ b' : D'.Dart ⊕ Fin D'.loops,
      Sum.elim D'.componentOf D'.loopComponent b' =
          ε (Sum.elim D.componentOf D.loopComponent b) ∧
        potentialSum D' o' (fun d => componentVariable D (ε.symm (D'.componentOf d))) b' =
          potentialSum D o (fun d => componentVariable D (D.componentOf d)) b)
    {P : AddMonoidAlgebra ℤ (D'.Component → ℤ)} (hP : IsPotentialPolynomial D' o' P) :
    ∃ Q, IsPotentialPolynomial D o Q ∧ mixedDerivative Q = mixedDerivative P := by
  let Φ : AddMonoidAlgebra ℤ (D'.Component → ℤ) →+* AddMonoidAlgebra ℤ (D.Component → ℤ) :=
    mapDomainRingHom ℤ (AddMonoidHom.mk' (fun v => v ∘ ε) fun _ _ => rfl)
  have hvar : ∀ a, Units.map Φ.toMonoidHom (componentVariable D' a) =
      componentVariable D (ε.symm a) := fun a => Units.ext <| by
    have hv : (Pi.single a 1 : D'.Component → ℤ) ∘ ε = Pi.single (ε.symm a) 1 :=
      funext fun j => by simp [Pi.single_apply, ε.eq_symm_apply]
    simp [Φ, componentVariable, hv]
  refine ⟨Φ P, fun b => ?_, ?_⟩
  · obtain ⟨b', hb, hb'⟩ := hsum b
    have key := congrArg Φ (hP b')
    rw [map_potentialSum_hom, map_mul, map_sub, hb] at key
    simp only [hvar] at key
    rw [hb'] at key
    refine key.trans ?_
    rw [← ε.symm_apply_apply (Sum.elim D.componentOf D.loopComponent b), ← hvar,
      ε.symm_apply_apply]
    rfl
  · simp only [mixedDerivative, Φ, mapDomainRingHom_apply, mapDomain, coeff_ofCoeff,
      AddMonoidHom.mk'_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
    exact Finsupp.sum_congr fun v _ => congrArg _ (Fintype.prod_equiv ε _ _ fun _ => rfl)

/-- A relabelling that keeps the directions keeps the potential polynomial, the names of the
variables carried along, and with it the mixed derivative. -/
theorem exists_isPotentialPolynomial_of_isoCarrying {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (hiso : PD.IsoCarrying D D' o.out o'.out)
    {P : AddMonoidAlgebra ℤ (D'.Component → ℤ)} (hP : IsPotentialPolynomial D' o' P) :
    ∃ Q, IsPotentialPolynomial D o Q ∧ mixedDerivative Q = mixedDerivative P := by
  obtain ⟨e, r, h, hout'⟩ := hiso.exists_isIsoVia
  have hout : ∀ d, o'.out (h.dartEquiv d) = o.out d := fun d => by
    rw [hout', h.mapOrientation_out]
  refine exists_isPotentialPolynomial_of_componentEquiv (componentEquiv h)
    (fun b => ⟨Sum.map h.dartEquiv (finCongr h.loops_eq) b, ?_, ?_⟩) hP
  · rcases b with b | k <;> rfl
  · rw [potentialSum_dartEquiv h hout _ fun d => by rw [D'.componentOf_opp]]
    congr 1
    funext d
    simp [← componentEquiv_componentOf h]

end Lescop

end
