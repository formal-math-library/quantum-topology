/-
The triplet of a quasitriangular Hopf algebra as the triplet of a morphism out of the double.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms

/-!
# The quasitriangular triplet

The pairings of the triplet of a universal R-matrix are those of the triplet of
`f ⊗ h ↦ (f ⊗ id) R * h`, and for a semisimple Hopf algebra all three of its algebras are
semisimple.

## Main results

* `HandleCalculus.quasitriangularTriplet_pairings`.
* `HandleCalculus.isSemisimpleRing_cop`, `HandleCalculus.isSemisimpleRing_opCop_dual`,
  `HandleCalculus.isSemisimpleRing_quasitriangularTriplet`.
-/

noncomputable section

open TensorProduct

namespace HandleCalculus

universe u

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The triplet of `f ⊗ h ↦ (f ⊗ id) R * h` has the pairings of the triplet of `R`. -/
theorem quasitriangularTriplet_pairings {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R)
    (φ : Hopf.DrinfeldDouble k H →ₐc[k] H)
    (hφ : ∀ (l : Module.Dual k H) (h : H),
      φ (Hopf.DrinfeldDouble.dualInclusion k H l * Hopf.DrinfeldDouble.inrBialgHom k H h) =
        TensorProduct.lid k H (l.rTensor H R) * h) :
    (Hopf.doubleTriplet φ).pairAB = (Hopf.quasitriangularTriplet hR).pairAB ∧
      (Hopf.doubleTriplet φ).pairBC = (Hopf.quasitriangularTriplet hR).pairBC ∧
        (Hopf.doubleTriplet φ).pairCA = (Hopf.quasitriangularTriplet hR).pairCA := by
  have h1 : (φ : Hopf.DrinfeldDouble k H →ₗ[k] H) ∘ₗ Hopf.DrinfeldDouble.inl k H =
      Hopf.evalFst k H R := LinearMap.ext fun f => by
    have h := hφ (Hopf.Dual.linearEquiv k H f) 1
    rw [map_one, mul_one, mul_one] at h
    exact h
  have h2 : (φ : Hopf.DrinfeldDouble k H →ₗ[k] H) ∘ₗ Hopf.DrinfeldDouble.inr k H =
      LinearMap.id := LinearMap.ext fun x => by
    have h := hφ (Coalgebra.counit (R := k) (A := H)) x
    rw [hR.lid_counit_rTensor, one_mul, map_mul] at h
    refine Eq.trans ?_ h
    conv_lhs => rw [← one_mul ((_ : H →ₗ[k] H) x)]
    exact congrArg (· * _) (map_one φ).symm
  refine ⟨rfl, ?_, ?_⟩
  · exact congrArg Hopf.rightPairing h2
  · exact congrArg Hopf.leftPairing h1

variable [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H]

variable (k H) in
/-- The co-opposite of a semisimple Hopf algebra is semisimple. -/
theorem isSemisimpleRing_cop : IsSemisimpleRing (Hopf.Cop k H) :=
  Hopf.isSemisimpleRing_of_involutive
    (isInvolutory_cop (Hopf.isInvolutory_of_isSemisimpleRing k H))
    (finrank_ne_zero k (Hopf.Cop k H))

variable (k H) in
/-- The dual with opposite product and coproduct of a semisimple Hopf algebra is semisimple. -/
theorem isSemisimpleRing_opCop_dual : IsSemisimpleRing (Hopf.OpCop k (Hopf.Dual k H)) :=
  Hopf.isSemisimpleRing_of_involutive (H := Hopf.OpCop k (Hopf.Dual k H))
    (fun x => Hopf.Dual.isInvolutory (Hopf.isInvolutory_of_isSemisimpleRing k H) x)
    (finrank_ne_zero k (Hopf.OpCop k (Hopf.Dual k H)))

/-- The three algebras of the triplet of a universal R-matrix of a semisimple Hopf algebra are
semisimple. -/
theorem isSemisimpleRing_quasitriangularTriplet {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algA ∧
      IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algB ∧
        IsSemisimpleRing (Hopf.quasitriangularTriplet hR).algC :=
  ⟨isSemisimpleRing_opCop_dual k H, isSemisimpleRing_cop k H, isSemisimpleRing_dual k H⟩

end HandleCalculus
