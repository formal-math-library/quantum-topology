import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Links3.Proofs.Hopf.QuasitriangularQuasiHopf
import Canon.Published3.Hopf.TwistedRMatrix

/-!
# Twists of algebras of formal series

Let `A` be an algebra over a commutative ring `k`.  The proofs take twists of structures on `A⟦X⟧`
as series over `A ⊗ A`.  The official notions are those of the algebra `A⟦X⟧` over `k⟦X⟧`, for the
tensor product completed at the ideal `(X)`, which is identified with the algebra of these series.
The proofs twist by `F = J⁻¹` where the official notions twist by `J`.

## Main results

* `Published3.Links.SeriesTwist.isTwist_iff`: the twists.
* `Published3.Links.SeriesTwist.twistComul_eq`: the twisted comultiplication.
* `Published3.Links.SeriesTwist.twistRMatrix_eq`: the twisted R-matrix.
-/

noncomputable section

namespace Published3.Links.SeriesTwist

open PowerSeries Hadic AdicSeries QuasitriangularQuasiHopf
open scoped TensorProduct

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

variable (k A) in
/-- The identification of the completed tensor square of `A⟦X⟧` with the series over `A ⊗ A`. -/
def toSeries : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ≃+*
    PowerSeries (⨂[k] _ : Fin 2, A) :=
  (AlgEquiv.ofBijective (lift (two k A))
    (lift_bijective (completionLift_two_bijective k A))).toRingEquiv.trans
      FormalSeries.toPowerSeries

/-- On constant series the identification sends `a ⊗ b` to the constant series `a ⊗ b`. -/
theorem toSeries_tmul (a : Fin 2 → A) :
    toSeries k A (AdicAlgebra.of (𝔪 k) _ (FormalSeries.const (a 0) ⊗ₜ FormalSeries.const (a 1))) =
      PowerSeries.C (PiTensorProduct.tprod k a) :=
  congrArg FormalSeries.toPowerSeries ((lift_of _ _).trans (const_tprod_two a))

variable (J : (AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A))ˣ)

/-- **Twists.**  An invertible element is a twist for a counit of `A` exactly when it is one for the
extension of the counit to `A⟦X⟧`. -/
theorem isTwist_iff (ε : A →ₐ[k] k) :
    Canon.HAdic.IsTwist ε (Units.mapEquiv (toSeries k A).toMulEquiv J) ↔
      Hopf.QuasiBialgebra.IsTwist.completed (extendCounit ε) J := by
  have hε : ∀ a, extendCounit ε (FormalSeries.const a) = C (ε a) := PowerSeries.map_C _
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [← one_injective.eq_iff, lift_map, one_counit_left hε, lift_comp, map_one]
    exact h.1
  · rw [← one_injective.eq_iff, lift_map, one_counit_right hε, lift_comp, map_one]
    exact h.2
  · have h1 := congrArg (lift (one k A)) h.1
    rw [lift_map, one_counit_left hε, lift_comp, map_one] at h1
    exact h1
  · have h1 := congrArg (lift (one k A)) h.2
    rw [lift_map, one_counit_right hε, lift_comp, map_one] at h1
    exact h1

/-- **The twisted comultiplication.**  On `A` the twist by `J⁻¹` is the official twist by `J` of the
comultiplication of `A⟦X⟧`. -/
theorem twistComul_eq {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)}
    {Δ' : FormalSeries A →ₐ[k⟦X⟧]
      AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)}
    (hΔ : ∀ a, toSeries k A (Δ' (FormalSeries.const a)) = Δ a) (a : A) :
    Canon.HAdic.twistComul Δ (Units.mapEquiv (toSeries k A).toMulEquiv J⁻¹) a =
      toSeries k A (twistComul J Δ' (FormalSeries.const a)) := by
  change toSeries k A J⁻¹.val * Δ a * toSeries k A J.val = toSeries k A (J⁻¹.val * _ * J.val)
  rw [map_mul, map_mul, hΔ]

/-- **The twisted R-matrix.**  The twist by `J⁻¹` is the official twist by `J`. -/
theorem twistRMatrix_eq
    (R : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    Canon.HAdic.twistRMatrix (Units.mapEquiv (toSeries k A).toMulEquiv J⁻¹) (toSeries k A R) =
      toSeries k A (twistRMatrix J R) := by
  have h : toSeries k A (AdicAlgebra.map (𝔪 k)
      (Algebra.TensorProduct.comm k⟦X⟧ (FormalSeries A) (FormalSeries A)).toAlgHom J⁻¹.val) =
        Canon.HAdic.flip (toSeries k A J⁻¹.val) :=
    congrArg FormalSeries.toPowerSeries (lift_map_placeLegs two_comm J⁻¹.val)
  rw [twistRMatrix, map_mul, map_mul, h]
  rfl

end Published3.Links.SeriesTwist
