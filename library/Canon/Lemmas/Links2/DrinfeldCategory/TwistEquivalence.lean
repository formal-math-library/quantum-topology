/-
The series R₂₁ R in a twist equivalence.
-/
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm.Comul
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.QuantumGroup.UhKillingFirstOrder
import Canon.Published2.DrinfeldCategory.TwistEquivalence

/-!
# The double braiding in a twist equivalence

* `Published2.DrinfeldCategory.IsTwistEquivalence.comm_mul_rMatrix`: the image of `R₂₁ R` is
  `F exp(ℏ t / 2)² F⁻¹`.
* `Published2.DrinfeldCategory.IsTwistEquivalence.rMatrix_mul_comul`: the R-matrix exchanges the
  coproduct and the opposite coproduct.
-/

universe u v w

namespace Published2.DrinfeldCategory

open Hadic Hadic.FormalSeries PowerSeries TensorProduct UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {R : completedTensor k A A}
  {g : Type w} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}
  {Φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)⟦X⟧}
  {ψ : A ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)}
  {F : ((⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)⟦X⟧)ˣ}

/-- In a twist equivalence for a symmetric tensor `t`, the series of the image of `R₂₁ R` is the
conjugate by the twist `F` of the square of `exp(ℏ t / 2)`. -/
theorem IsTwistEquivalence.comm_mul_rMatrix (h : IsTwistEquivalence Δ ε R t Φ ψ F)
    (ht : TensorProduct.comm k g g t = t) :
    toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom (completedTensorComm k A A R * R))) =
      F.1 * (expHalf k g t * expHalf k g t) * F⁻¹.1 := by
  have h1 : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom F⁻¹.1 *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom F.1 = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_mul, map_mul, toPowerSeries_tensorSquare_map_completedTensorComm, h.rMatrix,
    map_mul, map_mul, map_legs_swap_map_legs_swap, map_legs_swap_expHalf k g ht]
  simp only [mul_assoc]
  rw [← mul_assoc (PowerSeries.map _ F⁻¹.1), h1, one_mul]

/-- In a twist equivalence for an invariant tensor `t` the R-matrix exchanges the coproduct and the
opposite coproduct. -/
theorem IsTwistEquivalence.rMatrix_mul_comul (h : IsTwistEquivalence Δ ε R t Φ ψ F)
    (ht : LieAlgebra.IsSymmInvariantTensor k t) (x : A) :
    R * Δ x = completedTensorComm k A A (Δ x) * R := by
  have hinj : Function.Injective fun z => toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
      (completedTensorMap k ψ.toAlgHom ψ.toAlgHom z)) :=
    toPowerSeries.injective.comp ((tensorSquare_bijective k _).1.comp
      (Function.LeftInverse.injective (g := completedTensorMap k ψ.symm.toAlgHom ψ.symm.toAlgHom)
        fun z => by
          have hψ : ψ.symm.toAlgHom.comp ψ.toAlgHom = AlgHom.id k⟦X⟧ A :=
            AlgHom.ext ψ.symm_apply_apply
          rw [← AlgHom.comp_apply, ← completedTensorMap_comp, hψ, completedTensorMap_id,
            AlgHom.id_apply]))
  refine hinj ?_
  have hc := commute_map_comul_of_mem_invariants k g (coeff_expHalf_mem_invariants k g ht.2)
    (toPowerSeries (ψ x))
  have h1 : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom F⁻¹.1 *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom F.1 = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  simp only [map_mul]
  rw [toPowerSeries_tensorSquare_map_completedTensorComm, h.rMatrix, h.comul, map_mul, map_mul,
    map_legs_swap_map_comul]
  simp only [mul_assoc]
  rw [Units.inv_mul_cancel_left, ← mul_assoc (PowerSeries.map _ F⁻¹.1), h1, one_mul, hc.left_comm]

end Published2.DrinfeldCategory
