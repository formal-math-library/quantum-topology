import Canon.Lemmas.Hopf.SubalgebraHopf

/-!
# The base change of a form of a Hopf algebra

A flat subalgebra over a smaller ring that is stable under the structure maps is a Hopf algebra over
this ring, and so is every base change of it. The structure maps of the base change are computed in
the given Hopf algebra.
-/

open TensorProduct Coalgebra

namespace Published3

variable {A K H B T : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [HopfAlgebra K H] [Algebra A H] [IsScalarTower A K H]
  (S : Subalgebra A H) [Module.Flat A S]
  (hΔ : ∀ x : S, comul (R := K) (x : H) ∈ (S.tensorVal (K := K)).range)
  (hε : ∀ x : S, counit (R := K) (x : H) ∈ (algebraMap A K).range)
  (hS : ∀ x : S, HopfAlgebra.antipode K (x : H) ∈ S)
  [CommRing B] [Algebra A B] [Ring T] [Algebra B T] (e : B ⊗[A] S ≃ₐ[B] T)

/-- The base change of a form `S` of a Hopf algebra `H` is a Hopf algebra. -/
@[reducible]
noncomputable def hopfAlgebraOfForm : HopfAlgebra B T :=
  letI := S.hopfAlgebraOfFractionRing hΔ hε hS
  HopfAlgebra.ofAlgEquiv e

/-- The comultiplication, computed in `H`. -/
theorem comul_hopfAlgebraOfForm {ι : Type*} (s : Finset ι) (u v : ι → S) {x : S}
    (h : comul (R := K) (x : H) = ∑ i ∈ s, (u i : H) ⊗ₜ (v i : H)) :
    letI := hopfAlgebraOfForm S hΔ hε hS e
    comul (R := B) (e (1 ⊗ₜ x)) = ∑ i ∈ s, e (1 ⊗ₜ u i) ⊗ₜ e (1 ⊗ₜ v i) := by
  let := S.hopfAlgebraOfFractionRing hΔ hε hS
  refine HopfAlgebra.comul_ofAlgEquiv_tmul e s u v (S.tensorVal_injective (K := K) ?_) 1
  refine (Subalgebra.tensorVal_comulOfFractionRing _ _ _).trans (h.trans ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (Subalgebra.tensorVal_tmul _ _ _).symm

/-- The counit, computed in `H`. -/
theorem counit_hopfAlgebraOfForm {x : S} {a : A} (h : counit (R := K) (x : H) = algebraMap A K a) :
    letI := hopfAlgebraOfForm S hΔ hε hS e
    counit (R := B) (e (1 ⊗ₜ x)) = algebraMap A B a := by
  let := S.hopfAlgebraOfFractionRing hΔ hε hS
  refine (HopfAlgebra.counit_ofAlgEquiv_tmul e 1 x).trans ?_
  rw [Algebra.smul_def, mul_one]
  refine congrArg _ (IsFractionRing.injective A K ?_)
  exact (Subalgebra.algebraMap_counitOfFractionRing S hε x).trans h

/-- The antipode, computed in `H`. -/
theorem antipode_hopfAlgebraOfForm {x y : S} (h : HopfAlgebra.antipode K (x : H) = y) :
    letI := hopfAlgebraOfForm S hΔ hε hS e
    HopfAlgebra.antipode B (e (1 ⊗ₜ x)) = e (1 ⊗ₜ y) := by
  let := S.hopfAlgebraOfFractionRing hΔ hε hS
  refine (HopfAlgebra.antipode_ofAlgEquiv_tmul e 1 x).trans ?_
  exact congrArg (fun z => e (1 ⊗ₜ z)) (Subtype.ext h)

end Published3
