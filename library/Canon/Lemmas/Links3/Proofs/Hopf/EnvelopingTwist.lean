import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Lie.TensorPower
import Canon.Lemmas.Links3.Proofs.Hopf.SeriesTwist
import Canon.Lie.LegPair
import Canon.Published.Quantization.EnvelopingTwist

/-!
# Twists of enveloping algebras and of Hopf algebras

The twists of a Hopf algebra `H` over a complete ring, `Published3.twistComul` and
`Published3.twistRMatrix`, take a twist in the completion of `H ⊗ H`.  Those of the enveloping
algebra of a Lie algebra `g`, `Published.Quantization.twistedComul` and
`Published.Quantization.twistedRMatrix`, take a series over `U(g) ⊗ U(g)`.  For `H = U(g)⟦X⟧` the
completion is the algebra of these series, and the twists are the same.  So is the associator of the
twist of a quasi-bialgebra on `U(g)⟦X⟧` with the comultiplication of `U(g)`.

## Main results

* `Published3.Links.SeriesTwist.twistedComul_eq`
* `Published3.Links.SeriesTwist.twistedRMatrix_eq`
* `Published3.Links.SeriesTwist.twistedAssociator_eq`
-/

noncomputable section

namespace Published3.Links.SeriesTwist

open AdicSeries Hadic QuasitriangularQuasiHopf UniversalEnvelopingAlgebra
open Published.Quantization (twistedComul twistedRMatrix)
open scoped PowerSeries TensorProduct

section General

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- **The twisted associator** of an algebra of formal series whose comultiplication is that of `A`
on the coefficients, as a series over `A ⊗ A ⊗ A`. -/
theorem toPowerSeries_associator {Q : Hopf.AdicQuasiBialgebra (𝔪 k) (FormalSeries A)}
    {Δ : A →ₐ[k] ⨂[k] _ : Fin 2, A}
    (hΔ : ∀ x, toSeries k A (Q.comul x) =
      PowerSeries.map Δ.toRingHom (FormalSeries.toPowerSeries x))
    {Δ₁ Δ₂ : (⨂[k] _ : Fin 2, A) →ₐ[k] ⨂[k] _ : Fin 3, A}
    (h₁ : extend (Canon.HAdic.comulLeg ((Canon.constSeries k _).comp Δ) (0 : Fin 2)) =
      FormalSeries.map Δ₁)
    (h₂ : extend (Canon.HAdic.comulLeg ((Canon.constSeries k _).comp Δ) (1 : Fin 2)) =
      FormalSeries.map Δ₂)
    {J : (AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A))ˣ}
    {Δ' : FormalSeries A →ₐ[k⟦X⟧]
      AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)}
    {Φ' : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)}
    (h : Q.IsTwistedBy J Δ' Φ') :
    FormalSeries.toPowerSeries (lift (three k A) Φ') =
      PowerSeries.map (Canon.placeLegs (k := k) (A := A) (Fin.succEmb 2)).toRingHom
          (toSeries k A J⁻¹.val) *
        PowerSeries.map Δ₂.toRingHom (toSeries k A J⁻¹.val) *
        FormalSeries.toPowerSeries (lift (three k A) Q.associator.val) *
        PowerSeries.map Δ₁.toRingHom (toSeries k A J.val) *
        PowerSeries.map (Canon.placeLegs (k := k) (A := A) Fin.castSuccEmb).toRingHom
          (toSeries k A J.val) := by
  have hΔ' : ∀ a, lift (two k A) (Q.comul a) = extend ((Canon.constSeries k _).comp Δ) a :=
    fun a => by
      have e : extend ((Canon.constSeries k _).comp Δ) = FormalSeries.map Δ :=
        FormalSeries.algHom_ext fun b => by
          rw [extend_const, FormalSeries.map_const]
          rfl
      rw [e]
      exact FormalSeries.toPowerSeries.injective (hΔ a)
  have e : Φ' = AdicAlgebra.oneTensor (𝔪 k) (FormalSeries A) J⁻¹.val *
      AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Q.comul J⁻¹.val * Q.associator.val *
      AdicAlgebra.comulLeft (𝔪 k) Q.comul J.val *
      AdicAlgebra.tensorOne (𝔪 k) (FormalSeries A) J.val := h.associator
  have l₁ : lift (three k A) (AdicAlgebra.oneTensor (𝔪 k) (FormalSeries A) J⁻¹.val) =
      FormalSeries.map (Canon.placeLegs (Fin.succEmb 2)) (lift (two k A) J⁻¹.val) :=
    lift_map_placeLegs (three_includeRight_map.trans (congrArg (fun σ =>
      (FormalSeries.map (Canon.placeLegs σ)).comp (two k A)) (Function.Embedding.ext fun i => by
        fin_cases i <;> rfl))) _
  have l₂ : lift (three k A) (AdicAlgebra.tensorOne (𝔪 k) (FormalSeries A) J.val) =
      FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) (lift (two k A) J.val) :=
    lift_map_placeLegs (three_includeLeft.trans (congrArg (fun σ =>
      (FormalSeries.map (Canon.placeLegs σ)).comp (two k A)) (Function.Embedding.ext fun i => by
        fin_cases i <;> rfl))) _
  rw [e]
  simp only [map_mul]
  rw [three_comulRight hΔ', three_comulLeft hΔ', h₁, h₂, l₁, l₂]
  rfl

end General

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Leg notation on the tensor powers of the enveloping algebra is that of any algebra. -/
theorem legs_eq_placeLegs {m n : ℕ} (σ : Fin m ↪ Fin n) :
    legs k g σ = Canon.placeLegs (A := UniversalEnvelopingAlgebra k g) σ :=
  PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, legs_singleAlgHom, Canon.placeLegs,
      Canon.tensorPowerLift_single]

/-- The comultiplication in one of two factors, on this factor. -/
theorem comulAt_single_self (j : Fin 2) (σ : Fin 2 ↪ Fin 3) (h₀ : σ 0 = j.castSucc)
    (h₁ : σ 1 = j.succ) (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g j (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) j a) = legs k g σ (comul k g a) := by
  have h : (comulAt k g j).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) j) =
      (legs k g σ).comp (comul k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g j (legι k g 2 j x) =
      legs k g σ (lift k (legSum k g 2 Finset.univ) (ι k x))
    rw [lift_ι_apply, legSum_apply, Fin.sum_univ_two, map_add,
      legs_apply_legι, legs_apply_legι, h₀, h₁]
    fin_cases j
    · exact comulAt_zero_legι_zero k g x
    · exact comulAt_one_legι_one k g x
  exact AlgHom.congr_fun h a

/-- The comultiplication in one of two factors, on the other factor. -/
theorem comulAt_single_of_ne {i j : Fin 2} (h : i ≠ j) (a : UniversalEnvelopingAlgebra k g) :
    comulAt k g j (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) (j.castSucc.succAbove i) a := by
  have e : (comulAt k g j).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) (j.castSucc.succAbove i) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g j (legι k g 2 i x) = legι k g 3 (j.castSucc.succAbove i) x
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
    · exact comulAt_one_legι_zero k g x
    · exact comulAt_zero_legι_one k g x
  exact AlgHom.congr_fun e a

/-- The comultiplication of the enveloping algebra in one of two factors, on series. -/
theorem extend_comulLeg_comul (j : Fin 2) :
    extend (Canon.HAdic.comulLeg ((Canon.constSeries k _).comp (comul k g)) j) =
      FormalSeries.map (comulAt k g j) := by
  refine series_algHom_ext fun i a => ?_
  conv_rhs => rw [leg_const, FormalSeries.map_const]
  rcases eq_or_ne i j with rfl | h
  · let σ : Fin 2 ↪ Fin 3 := ⟨![i.castSucc, i.succ], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢⟩
    rw [extend_comulLeg_self _ i σ rfl rfl, comulAt_single_self i σ rfl rfl, extend_const,
      legs_eq_placeLegs]
    exact FormalSeries.map_const _ _
  · rw [extend_comulLeg_of_ne _ h, leg_const, comulAt_single_of_ne h]

variable (J : (AdicAlgebra.completion (𝔪 k) (FormalSeries (UniversalEnvelopingAlgebra k g) ⊗[k⟦X⟧]
    FormalSeries (UniversalEnvelopingAlgebra k g)))ˣ)

/-- **The twisted comultiplication** of the enveloping algebra is that of the Hopf algebra
`U(g)⟦X⟧`, whose comultiplication `Δ` is the one of `U(g)` on the coefficients. -/
theorem twistedComul_eq
    {Δ : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] AdicAlgebra.completion (𝔪 k)
      (FormalSeries (UniversalEnvelopingAlgebra k g) ⊗[k⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra k g))}
    (hΔ : ∀ x, toSeries k _ (Δ x) =
      PowerSeries.map (comul k g).toRingHom (FormalSeries.toPowerSeries x))
    (x : FormalSeries (UniversalEnvelopingAlgebra k g)) :
    twistedComul k g (Units.mapEquiv (toSeries k _).toMulEquiv J) (FormalSeries.toPowerSeries x) =
      toSeries k _ (twistComul J Δ x) := by
  change toSeries k _ J⁻¹.val * _ * toSeries k _ J.val = toSeries k _ (J⁻¹.val * Δ x * J.val)
  rw [map_mul, map_mul, hΔ]

/-- **The twisted R-matrix** of the enveloping algebra is that of the Hopf algebra `U(g)⟦X⟧`. -/
theorem twistedRMatrix_eq (R : AdicAlgebra.completion (𝔪 k)
    (FormalSeries (UniversalEnvelopingAlgebra k g) ⊗[k⟦X⟧]
      FormalSeries (UniversalEnvelopingAlgebra k g))) :
    twistedRMatrix k g (Units.mapEquiv (toSeries k _).toMulEquiv J) (toSeries k _ R) =
      toSeries k _ (twistRMatrix J R) := by
  have h : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      Canon.placeLegs (A := UniversalEnvelopingAlgebra k g) ⟨![1, 0], by decide⟩ := by
    rw [legs_eq_placeLegs]
    exact congrArg _ (Function.Embedding.ext fun i => by fin_cases i <;> rfl)
  rw [← twistRMatrix_eq, twistedRMatrix, h]
  rfl

/-- **The twisted associator** of the enveloping algebra is that of the quasi-bialgebra `U(g)⟦X⟧`
whose comultiplication is the one of `U(g)` on the coefficients. -/
theorem twistedAssociator_eq
    {Q : Hopf.AdicQuasiBialgebra (𝔪 k) (FormalSeries (UniversalEnvelopingAlgebra k g))}
    (hΔ : ∀ x, toSeries k _ (Q.comul x) =
      PowerSeries.map (comul k g).toRingHom (FormalSeries.toPowerSeries x))
    {Δ' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] AdicAlgebra.completion (𝔪 k)
      (FormalSeries (UniversalEnvelopingAlgebra k g) ⊗[k⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra k g))}
    {Φ' : AdicAlgebra.completion (𝔪 k) ((FormalSeries (UniversalEnvelopingAlgebra k g) ⊗[k⟦X⟧]
      FormalSeries (UniversalEnvelopingAlgebra k g)) ⊗[k⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra k g))}
    (h : Q.IsTwistedBy J Δ' Φ') :
    twistedAssociator k g (Units.mapEquiv (toSeries k _).toMulEquiv J)
        (FormalSeries.toPowerSeries (lift (three k _) Q.associator.val)) =
      FormalSeries.toPowerSeries (lift (three k _) Φ') := by
  rw [toPowerSeries_associator hΔ (extend_comulLeg_comul 0) (extend_comulLeg_comul 1) h,
    ← legs_eq_placeLegs, ← legs_eq_placeLegs]
  rfl

end Published3.Links.SeriesTwist
