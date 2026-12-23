import Canon.Lemmas.Quantization.TwistQUE
import Canon.Published.Quantization.EnvelopingTwist

/-!
# Two forms of the twist of an enveloping algebra

Write `U = U(g)`. The twist of `U⟦ℏ⟧` is written here in two ways. One takes an invertible series
`G` over `U ⊗ U`, with the comultiplication `a ↦ G Δ(a) G⁻¹` on the elements of `U` and the series
`G₂₁ exp(ℏ t / 2) G⁻¹`. The other takes an invertible series `J` over the tensor square of `U`
indexed by `Fin 2`, with the comultiplication `x ↦ J⁻¹ Δ(x) J` on the series over `U` and the series
`J₂₁⁻¹ exp(ℏ t / 2) J`. They agree for `J = G⁻¹`, the two tensor squares being identified. Since the
identification is an isomorphism, every `J` comes from exactly one `G`.

## Main definitions

* `Published.Links.EnvelopingTwist.seriesPair`: the isomorphism of the two algebras of series.
* `Published.Links.EnvelopingTwist.invPair`: the bijection `G ↦ J = G⁻¹` of the invertible series.

## Main results

* `Published.Links.EnvelopingTwist.seriesPair_twistComulHom`: the two comultiplications agree on
  `U`.
* `Published.Links.EnvelopingTwist.coeff_twistedComul`: the comultiplication on series is the
  extension of the one on `U`, coefficient by coefficient.
* `Published.Links.EnvelopingTwist.seriesPair_twistRSeries`: the two R-matrices agree.
-/

open scoped TensorProduct
open PowerSeries (coeff)
open UniversalEnvelopingAlgebra

namespace Published.Links.EnvelopingTwist

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The isomorphism between the series over `U ⊗ U` and the series over the tensor square indexed by
`Fin 2`, which carries `a ⊗ b` to `a` in the first factor times `b` in the second one in each
coefficient. -/
noncomputable def seriesPair :
    PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) ≃ₐ[k]
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
  AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom (tensorPair k g))
    (PowerSeries.mapAlgHom
      (AlgEquiv.ofBijective (tensorPair k g) (tensorPair_bijective k g)).symm.toAlgHom)
    (AlgHom.ext fun X => PowerSeries.ext fun n => by
      simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
      exact (AlgEquiv.ofBijective (tensorPair k g) (tensorPair_bijective k g)).apply_symm_apply _)
    (AlgHom.ext fun X => PowerSeries.ext fun n => by
      simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
      exact (AlgEquiv.ofBijective (tensorPair k g) (tensorPair_bijective k g)).symm_apply_apply _)

variable {k g}

theorem coeff_seriesPair
    (X : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    coeff n (seriesPair k g X) = tensorPair k g (coeff n X) :=
  rfl

variable (k g) in
/-- The bijection that sends an invertible series `G` over `U ⊗ U` to the invertible series `J` over
the tensor square indexed by `Fin 2` that corresponds to `G⁻¹`. -/
noncomputable def invPair :
    (PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ ≃
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
  (Equiv.inv _).trans (Units.mapEquiv (seriesPair k g).toMulEquiv).toEquiv

variable (G : (PowerSeries
  (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ)

theorem val_inv_invPair : ((invPair k g G)⁻¹).val = seriesPair k g G.val :=
  rfl

/-- **The two twisted comultiplications agree.** For an invertible series `G` over `U ⊗ U` and the
series `J` that corresponds to `G⁻¹`, the map `UniversalEnvelopingAlgebra.twistComulHom`, which is
`a ↦ G Δ(a) G⁻¹`, is the restriction to `U` of `Published.Quantization.twistedComul`, which is
`x ↦ J⁻¹ Δ(x) J`. -/
theorem seriesPair_twistComulHom (a : UniversalEnvelopingAlgebra k g) :
    seriesPair k g (twistComulHom G a) =
      Quantization.twistedComul k g (invPair k g G) (PowerSeries.C a) := by
  change _ = ((invPair k g G)⁻¹).val * PowerSeries.map (comul k g).toRingHom (PowerSeries.C a) *
    seriesPair k g (G⁻¹).val
  rw [val_inv_invPair, twistComulHom_apply, map_mul, map_mul, PowerSeries.map_C]
  congr 2
  ext n
  rw [coeff_seriesPair, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · exact tensorPair_comulAlgHom k g a
  · exact map_zero _

/-- The coefficients of `Published.Quantization.twistedComul` at a series `x` over `U` are those of
the extension of `UniversalEnvelopingAlgebra.twistComulHom` to series. So the two twisted
comultiplications determine each other. -/
theorem coeff_twistedComul (x : PowerSeries (UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    coeff n (Quantization.twistedComul k g (invPair k g G) x) =
      ∑ p ∈ Finset.antidiagonal n, tensorPair k g (coeff p.1 (twistComulHom G (coeff p.2 x))) := by
  refine (PowerSeries.coeff_mul_map_mul (comul k g).toRingHom _ _ x n).trans
    (Finset.sum_congr rfl fun p _ => ?_)
  rw [← coeff_seriesPair, seriesPair_twistComulHom, ← PowerSeries.map_C]
  rfl

/-- **The two twisted R-matrices agree.** For an invertible series `G` over `U ⊗ U` and the series
`J` that corresponds to `G⁻¹`, the series `UniversalEnvelopingAlgebra.twistRSeries`, which is
`G₂₁ exp(ℏ t / 2) G⁻¹`, is the official twisted R-matrix `J₂₁⁻¹ exp(ℏ t / 2) J`. -/
theorem seriesPair_twistRSeries [Algebra ℚ k] (t : g ⊗[k] g) :
    seriesPair k g (twistRSeries G t) =
      Quantization.twistedRMatrix k g (invPair k g G) (expHalf k g t) := by
  change _ = PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
    ((invPair k g G)⁻¹).val * expHalf k g t * seriesPair k g (G⁻¹).val
  rw [val_inv_invPair, twistRSeries, map_mul, map_mul, expHalf_eq_halfExp, ← tensorPair_map_ι,
    ← PowerSeries.map_halfExp]
  congr 2
  ext n
  exact tensorPair_comm k g _

end Published.Links.EnvelopingTwist
