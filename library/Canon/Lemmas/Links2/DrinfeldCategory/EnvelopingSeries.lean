/-
The coproduct and the counit of the series over an enveloping algebra, coefficient by coefficient.
-/
import Canon.Lemmas.Hadic.AbelianEnveloping

/-!
# The coproduct and the counit of the series over an enveloping algebra

* `Published2.DrinfeldCategory.map_counit_toPowerSeries`: the counit acts on the coefficients.
* `Published2.DrinfeldCategory.toPowerSeries_tensorSquare_comul`: the coproduct acts on the coefficients.
* `Published2.DrinfeldCategory.exists_toPowerSeries_tensorSquare_eq`: every series over the tensor square
  comes from the completed tensor square.
-/

universe u

namespace Published2.DrinfeldCategory

open Hadic Hadic.FormalSeries PowerSeries TensorProduct UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The counit of `U(g)[[ℏ]]` is the counit of `U(g)` on every coefficient. -/
theorem map_counit_toPowerSeries (x : EnvelopingSeries k g) :
    PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom (toPowerSeries x) =
      EnvelopingSeries.counit k g x := by
  let e : EnvelopingSeries k g →ₐ[k⟦X⟧] k⟦X⟧ :=
    { toRingHom := (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom).comp
        (toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
      commutes' := fun r => by
        change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
          (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) r) = r
        ext n
        simp [PowerSeries.coeff_map] }
  have he : e = EnvelopingSeries.counit k g := EnvelopingSeries.algHom_ext_gen fun x => by
    rw [EnvelopingSeries.counit_gen]
    exact (PowerSeries.map_C _ _).trans
      ((congrArg _ (UniversalEnvelopingAlgebra.counit_apply_ι k g x)).trans (map_zero _))
  exact DFunLike.congr_fun he x

/-- The identity maps induce the identity of the completed tensor square. -/
theorem completedTensorMap_refl (z : completedTensor k (EnvelopingSeries k g) (EnvelopingSeries k g)) :
    completedTensorMap k (AlgEquiv.refl (R := k⟦X⟧) (A₁ := EnvelopingSeries k g)).toAlgHom
      (AlgEquiv.refl (R := k⟦X⟧) (A₁ := EnvelopingSeries k g)).toAlgHom z = z :=
  DFunLike.congr_fun (completedTensorMap_id k) z

/-- The coproduct of `U(g)[[ℏ]]` is the coproduct of `U(g)` on every coefficient. -/
theorem toPowerSeries_tensorSquare_comul (x : EnvelopingSeries k g) :
    toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g) (EnvelopingSeries.comul k g x)) =
      PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom (toPowerSeries x) :=
  congrArg toPowerSeries ((AlgEquiv.ofBijective _ (tensorSquare_bijective k _)).apply_symm_apply _)

/-- Every series over the tensor square of `U(g)` comes from the completed tensor square of
`U(g)[[ℏ]]`. -/
theorem exists_toPowerSeries_tensorSquare_eq
    (Z : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)⟦X⟧) :
    ∃ R, toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g) R) = Z := by
  obtain ⟨R, hR⟩ := (tensorSquare_bijective k (UniversalEnvelopingAlgebra k g)).2 (toPowerSeries.symm Z)
  exact ⟨R, by rw [hR, RingEquiv.apply_symm_apply]⟩

end Published2.DrinfeldCategory
