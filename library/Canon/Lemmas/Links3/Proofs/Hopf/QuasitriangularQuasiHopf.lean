import Canon.Lemmas.Hadic.FormalSeriesContraction
import Canon.Lemmas.Links3.Proofs.Hopf.AdicSeriesMap

/-!
# Quasitriangular quasi-Hopf algebras of formal series

Let `A` be an algebra over a commutative ring `k`. The proofs take a quasitriangular quasi-Hopf
algebra structure on `A⟦X⟧` as series over the tensor powers of `A`. These are the structures of the
official notion for the ring `k⟦X⟧`, its ideal `(X)` and the algebra `A⟦X⟧`.

## Main results

* `Published3.Links.QuasitriangularQuasiHopf.isQuasitriangularQuasiHopf_iff`
-/

open PowerSeries Hadic
open scoped TensorProduct

noncomputable section

namespace Published3.Links.QuasitriangularQuasiHopf

open AdicSeries

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

section Antipode

/-- An antiautomorphism over `k` that fixes the variable is linear over `k⟦X⟧`. -/
theorem isAntiAutomorphism_smul {S : PowerSeries A ≃ₗ[k] PowerSeries A}
    (hS : Canon.HAdic.IsAntiAutomorphism S) (r : k⟦X⟧) (x : FormalSeries A) :
    FormalSeries.toPowerSeries.symm (S (FormalSeries.toPowerSeries (r • x))) =
      r • FormalSeries.toPowerSeries.symm (S (FormalSeries.toPowerSeries x)) := by
  let T : FormalSeries A → FormalSeries A := fun y =>
    FormalSeries.toPowerSeries.symm (S (FormalSeries.toPowerSeries y))
  have hadd : ∀ y z, T (y + z) = T y + T z := fun y z => by
    simp only [T, map_add]
  have hC : ∀ (c : k) y, T (C c • y) = C c • T y := fun c y =>
    FormalSeries.toPowerSeries.injective (by
      change S (FormalSeries.toPowerSeries (C c • y)) = _
      rw [toPowerSeries_C_smul, toPowerSeries_C_smul, map_smul]
      rfl)
  have hX : ∀ y, T ((X : k⟦X⟧) • y) = (X : k⟦X⟧) • T y := fun y =>
    FormalSeries.toPowerSeries.injective (by
      change S (FormalSeries.toPowerSeries ((X : k⟦X⟧) • y)) = _
      rw [FormalSeries.toPowerSeries_smul, FormalSeries.toPowerSeries_smul, map_X, hS.2.1, hS.2.2]
      exact (PowerSeries.commute_X _).eq)
  have key : ∀ (n : ℕ) (r : k⟦X⟧), ∃ y, T (r • x) - r • T x = (X : k⟦X⟧) ^ n • y := fun n => by
    induction n with
    | zero => exact fun r => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro r
      obtain ⟨y, hy⟩ := ih (PowerSeries.mk fun p => coeff (p + 1) r)
      refine ⟨y, ?_⟩
      have e := eq_X_mul_shift_add_const r
      have h₁ : T (r • x) - r • T x = (X : k⟦X⟧) •
          (T ((PowerSeries.mk fun p => coeff (p + 1) r) • x) -
            (PowerSeries.mk fun p => coeff (p + 1) r) • T x) := by
        conv_lhs => rw [e, add_smul, add_smul, hadd, hC, mul_smul, hX, mul_smul]
        rw [smul_sub]
        abel
      rw [h₁, hy, smul_smul, pow_succ']
  exact sub_eq_zero.1 ((isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => key n r)

/-- The identification of the completion of `A⟦X⟧` with it is injective. -/
theorem zero_injective : Function.Injective (zero k A) := by
  have h : zero k A = (toCompletionEquiv k (FormalSeries A)).symm.toAlgHom.comp
      (toHadic (FormalSeries A)).toAlgHom := AdicSeries.algHom_ext <| AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, zero, lift_of]
    exact ((toCompletionEquiv k (FormalSeries A)).symm_apply_apply a).symm
  rw [h]
  exact (toCompletionEquiv k (FormalSeries A)).symm.injective.comp
    (toHadic (FormalSeries A)).injective

variable {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)} {ε : A →ₐ[k] k}
  {Δ' : FormalSeries A →ₐ[k⟦X⟧]
    AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)}
  {ε' : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The law of an antipode in the completed tensor square, on constant series. -/
theorem antipode_two_iff
    (hΔ : ∀ a, FormalSeries.toPowerSeries (lift (two k A) (Δ' (FormalSeries.const a))) = Δ a)
    (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a))
    {f g : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A} {x : FormalSeries A}
    {φ : Fin 2 → A →ₗ[k] PowerSeries A}
    (h₀ : ∀ a, φ 0 a = FormalSeries.toPowerSeries (f (FormalSeries.const a) * x))
    (h₁ : ∀ a, φ 1 a = FormalSeries.toPowerSeries (g (FormalSeries.const a))) :
    (∀ a, AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo f x g) (Δ' a) =
      AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • x)) ↔
      ∀ a, Canon.HAdic.contract φ (Δ a) = ε a • FormalSeries.toPowerSeries x := by
  have hc : ∀ a, Canon.HAdic.contract φ (Δ a) = FormalSeries.toPowerSeries (zero k A
      (AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo f x g) (Δ' (FormalSeries.const a)))) :=
    fun a => by rw [← hΔ, contract_two h₀ h₁]
  have hr : ∀ a, zero k A (AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • x)) = ε' a • x := fun a =>
    lift_of _ _
  constructor
  · intro h a
    rw [hc, h, hr, hε, toPowerSeries_C_smul]
  · intro h a
    refine zero_injective (Eq.trans ?_ (hr a).symm)
    refine LinearMap.congr_fun (f := (zero k A).toLinearMap ∘ₗ
      AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo f x g) ∘ₗ Δ'.toLinearMap)
      (g := (LinearMap.toSpanSingleton k⟦X⟧ (FormalSeries A) x) ∘ₗ ε'.toLinearMap)
      (FormalSeries.linearMap_ext_const fun a => FormalSeries.toPowerSeries.injective ?_) a
    refine (hc a).symm.trans ((h a).trans ?_)
    rw [← toPowerSeries_C_smul, ← hε]
    rfl

/-- The law of an antipode in the completed tensor cube. -/
theorem antipode_three_iff {f g h : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A} {x y : FormalSeries A}
    {φ : Fin 3 → A →ₗ[k] PowerSeries A}
    (h₀ : ∀ a, φ 0 a = FormalSeries.toPowerSeries (f (FormalSeries.const a) * x))
    (h₁ : ∀ a, φ 1 a = FormalSeries.toPowerSeries (g (FormalSeries.const a) * y))
    (h₂ : ∀ a, φ 2 a = FormalSeries.toPowerSeries (h (FormalSeries.const a)))
    (z : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree f x g y h) z = 1 ↔
      Canon.HAdic.contract φ (FormalSeries.toPowerSeries (lift (three k A) z)) = 1 := by
  rw [contract_three h₀ h₁ h₂, ← zero_injective.eq_iff, map_one,
    ← FormalSeries.toPowerSeries.injective.eq_iff, map_one]

end Antipode

section Main

variable {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)}
  {Δ' : FormalSeries A →ₐ[k⟦X⟧]
    AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)}

/-- The map `id ⊗ Δ` on the completed tensor square. -/
theorem three_comulRight (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    lift (three k A) (AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Δ' x) =
      extend (Canon.HAdic.comulLeg Δ (1 : Fin 2)) (lift (two k A) x) :=
  lift_comulRight (one k A) hΔ x

/-- The map `Δ ⊗ id` on the completed tensor square. -/
theorem three_comulLeft (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    lift (three k A) (AdicAlgebra.comulLeft (𝔪 k) Δ' x) =
      extend (Canon.HAdic.comulLeg Δ (0 : Fin 2)) (lift (two k A) x) := by
  refine lift_tensorMap (Ψ := one k A) (Ψ' := two k A) (F := Δ') (j := 0) (fun a => ?_) x
  have h : FormalSeries.map (Canon.placeLegs (k := k) (A := A) (Function.Embedding.refl (Fin 2))) =
      AlgHom.id k⟦X⟧ _ := series_algHom_ext fun i a => map_placeLegs_leg _ i _
  rw [one, extend_comulLeg_self Δ 0 (Function.Embedding.refl (Fin 2)) rfl rfl, h, hΔ]
  rfl

/-- The map `id ⊗ id ⊗ Δ` on the completed tensor cube. -/
theorem four_comulRight (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    lift (four k A) (AdicAlgebra.comulRight (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) Δ' x) =
      extend (Canon.HAdic.comulLeg Δ (2 : Fin 3)) (lift (three k A) x) :=
  lift_comulRight (two k A) hΔ x

/-- The map `Δ ⊗ id ⊗ id` on the completed tensor cube. -/
theorem four_comulLeft (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    lift (four k A) (AdicAlgebra.tensorMap (𝔪 k)
      ((AdicAlgebra.comulLeft (𝔪 k) Δ').comp
        (AdicAlgebra.of (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)))
      (AdicAlgebra.of (𝔪 k) (FormalSeries A)) x) =
      extend (Canon.HAdic.comulLeg Δ (0 : Fin 3)) (lift (three k A) x) :=
  lift_tensorMap (Ψ := two k A) (Ψ' := three k A) (j := 0) (fun a => by
    rw [AlgHom.comp_apply, three_comulLeft hΔ, lift_of]) x

/-- The map `id ⊗ Δ ⊗ id` on the completed tensor cube. -/
theorem four_comulMiddle (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    lift (four k A) (AdicAlgebra.tensorMap (𝔪 k)
      ((AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Δ').comp
        (AdicAlgebra.of (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)))
      (AdicAlgebra.of (𝔪 k) (FormalSeries A)) x) =
      extend (Canon.HAdic.comulLeg Δ (1 : Fin 3)) (lift (three k A) x) :=
  lift_tensorMap (Ψ := two k A) (Ψ' := three k A) (j := 1) (fun a => by
    rw [AlgHom.comp_apply, three_comulRight hΔ, lift_of]) x

/-- The series of the tensor square determine the elements of its completion. -/
theorem two_injective : Function.Injective (lift (two k A)) :=
  (lift_bijective (completionLift_two_bijective k A)).1

/-- The series of the tensor cube determine the elements of its completion. -/
theorem three_injective : Function.Injective (lift (three k A)) :=
  (lift_bijective (completionLift_three_bijective k A)).1

/-- The series of `A⟦X⟧` determine the elements of its completion. -/
theorem one_injective : Function.Injective (lift (one k A)) :=
  (lift_bijective (completionLift_one_bijective k A)).1

/-- The series of the fourth tensor power determine the elements of its completion. -/
theorem four_injective : Function.Injective (lift (S := ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A)
    ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) (four k A)) :=
  (lift_bijective (completionLift_four_bijective k A)).1

/-- Linear maps out of `A⟦X⟧` are equal when they agree on constant series. -/
theorem forall_const_iff {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [IsHausdorff (𝔪 k) M]
    (F G : FormalSeries A →ₗ[k⟦X⟧] M) :
    (∀ a, F a = G a) ↔ ∀ a, F (FormalSeries.const a) = G (FormalSeries.const a) :=
  ⟨fun h _ => h _, fun h => LinearMap.congr_fun (FormalSeries.linearMap_ext_const h)⟩

variable {ε : A →ₐ[k] k} {ε' : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The law of coassociativity up to `Φ`. -/
theorem comul_associator_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (Φ : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    (∀ a, AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Δ' (Δ' a) * Φ =
      Φ * AdicAlgebra.comulLeft (𝔪 k) Δ' (Δ' a)) ↔
    ∀ a, Canon.HAdic.extend (Canon.comulSecond Δ) (Δ a) *
        FormalSeries.toPowerSeries (lift (three k A) Φ) =
      FormalSeries.toPowerSeries (lift (three k A) Φ) *
        Canon.HAdic.extend (Canon.comulFirst Δ) (Δ a) := by
  rw [comulSecond_eq, comulFirst_eq]
  refine Iff.trans (forall_congr' fun a => ?_) ((forall_const_iff
    (LinearMap.mulRight k⟦X⟧ (lift (three k A) Φ) ∘ₗ
      (extend (Canon.HAdic.comulLeg Δ 1)).toLinearMap ∘ₗ (extend Δ).toLinearMap)
    (LinearMap.mulLeft k⟦X⟧ (lift (three k A) Φ) ∘ₗ
      (extend (Canon.HAdic.comulLeg Δ 0)).toLinearMap ∘ₗ (extend Δ).toLinearMap)).trans
        (forall_congr' fun a => ?_))
  · rw [← three_injective.eq_iff, map_mul, map_mul, three_comulRight hΔ, three_comulLeft hΔ, hΔ]
    rfl
  · change extend _ (extend Δ (FormalSeries.const a)) * _ =
      _ * extend _ (extend Δ (FormalSeries.const a)) ↔ _
    rw [extend_const]
    rfl

/-- An injective identification reflects an identity of products. -/
theorem mul_eq_iff {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    {F : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)} (hF : Function.Injective (lift F))
    (x y p q r : AdicAlgebra.completion (𝔪 k) S) :
    x * y = p * q * r ↔ lift F x * lift F y = lift F p * lift F q * lift F r := by
  rw [← hF.eq_iff, map_mul, map_mul, map_mul]

/-- The pentagon law. -/
theorem pentagon_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (Φ : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    AdicAlgebra.comulRight (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) Δ' Φ *
        AdicAlgebra.tensorMap (𝔪 k) ((AdicAlgebra.comulLeft (𝔪 k) Δ').comp
          (AdicAlgebra.of (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)))
          (AdicAlgebra.of (𝔪 k) (FormalSeries A)) Φ =
      AdicAlgebra.map (𝔪 k) (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight :
            FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A)
          (AlgHom.id k⟦X⟧ (FormalSeries A))) (AlgHom.id k⟦X⟧ (FormalSeries A))) Φ *
        AdicAlgebra.tensorMap (𝔪 k) ((AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Δ').comp
          (AdicAlgebra.of (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)))
          (AdicAlgebra.of (𝔪 k) (FormalSeries A)) Φ *
        AdicAlgebra.map (𝔪 k) (Algebra.TensorProduct.includeLeft :
          (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧]
            ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧]
              FormalSeries A) Φ ↔
    Canon.HAdic.extend (Canon.HAdic.comulLeg Δ (2 : Fin 3))
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) *
        Canon.HAdic.extend (Canon.HAdic.comulLeg Δ (0 : Fin 3))
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) =
      PowerSeries.mapAlgHom (Canon.placeLegs ⟨![(1 : Fin 4), 2, 3], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) *
        Canon.HAdic.extend (Canon.HAdic.comulLeg Δ (1 : Fin 3))
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) *
        PowerSeries.mapAlgHom (Canon.placeLegs ⟨![(0 : Fin 4), 1, 2], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) := by
  refine (mul_eq_iff four_injective _ _ _ _ _).trans ?_
  have e₁ := congrArg₂ (· * ·) (four_comulRight hΔ Φ) (four_comulLeft hΔ Φ)
  have e₂ := lift_map_placeLegs
    (S := (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
    (T := ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
    four_includeRight_map Φ
  have e₃ := lift_map_placeLegs
    (S := (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
    (T := ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
    four_includeLeft Φ
  exact Iff.of_eq (congrArg₂ Eq e₁ (congrArg₂ (· * ·) (congrArg₂ (· * ·) e₂
    (four_comulMiddle hΔ Φ)) e₃))

/-- The left counit law. -/
theorem counit_comul_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) :
    (∀ a, AdicAlgebra.map (𝔪 k) ((Algebra.TensorProduct.lid k⟦X⟧ (FormalSeries A)).toAlgHom.comp
        (Algebra.TensorProduct.map ε' (AlgHom.id k⟦X⟧ (FormalSeries A)))) (Δ' a) =
      AdicAlgebra.of (𝔪 k) (FormalSeries A) a) ↔
    ∀ a, PowerSeries.mapAlgHom (Canon.HAdic.counitLeg ε 0) (Δ a) =
      Canon.legSeries 0 (PowerSeries.C a) := by
  refine Iff.trans (forall_congr' fun a => ?_) ((forall_const_iff
    ((FormalSeries.map (Canon.HAdic.counitLeg ε 0)).toLinearMap ∘ₗ (extend Δ).toLinearMap)
    (one k A).toLinearMap).trans (forall_congr' fun a => ?_))
  · rw [← one_injective.eq_iff, lift_map, one_counit_left hε, lift_comp, lift_of, hΔ]
    rfl
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extend_const]
    rfl

/-- The right counit law. -/
theorem comul_counit_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) :
    (∀ a, AdicAlgebra.map (𝔪 k)
        ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (FormalSeries A)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (FormalSeries A)) ε')) (Δ' a) =
      AdicAlgebra.of (𝔪 k) (FormalSeries A) a) ↔
    ∀ a, PowerSeries.mapAlgHom (Canon.HAdic.counitLeg ε 1) (Δ a) =
      Canon.legSeries 0 (PowerSeries.C a) := by
  refine Iff.trans (forall_congr' fun a => ?_) ((forall_const_iff
    ((FormalSeries.map (Canon.HAdic.counitLeg ε 1)).toLinearMap ∘ₗ (extend Δ).toLinearMap)
    (one k A).toLinearMap).trans (forall_congr' fun a => ?_))
  · rw [← one_injective.eq_iff, lift_map, one_counit_right hε, lift_comp, lift_of, hΔ]
    rfl
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extend_const]
    rfl

/-- The normalisation of the associator. -/
theorem counit_associator_iff (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a))
    (Φ : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    AdicAlgebra.map (𝔪 k) (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (FormalSeries A)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (FormalSeries A)) ε'))
        (AlgHom.id k⟦X⟧ (FormalSeries A))) Φ = 1 ↔
    PowerSeries.mapAlgHom (Canon.HAdic.counitLeg ε 1)
      (FormalSeries.toPowerSeries (lift (three k A) Φ)) = 1 := by
  rw [← two_injective.eq_iff, lift_map, two_counit_middle hε, lift_comp, map_one]
  rfl

/-- The law of the R-matrix for the comultiplication. -/
theorem rMatrix_comul_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (R : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    (∀ a, R * Δ' a = AdicAlgebra.map (𝔪 k)
      (Algebra.TensorProduct.comm k⟦X⟧ (FormalSeries A) (FormalSeries A)).toAlgHom (Δ' a) * R) ↔
    ∀ a, Canon.HAdic.flip (Δ a) * FormalSeries.toPowerSeries (lift (two k A) R) =
      FormalSeries.toPowerSeries (lift (two k A) R) * Δ a := by
  refine Iff.trans (forall_congr' fun a => ?_) ((forall_const_iff
    (LinearMap.mulRight k⟦X⟧ (lift (two k A) R) ∘ₗ
      (FormalSeries.map (Canon.placeLegs ⟨![1, 0], by decide⟩)).toLinearMap ∘ₗ
        (extend Δ).toLinearMap)
    (LinearMap.mulLeft k⟦X⟧ (lift (two k A) R) ∘ₗ (extend Δ).toLinearMap)).trans
      (forall_congr' fun a => ?_))
  · rw [← two_injective.eq_iff, map_mul, map_mul, lift_map_placeLegs two_comm, hΔ]
    exact eq_comm
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extend_const,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rfl

/-- An injective identification reflects an expression as a product. -/
theorem eq_mul_iff {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    {F : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)} (hF : Function.Injective (lift F))
    (x p q r s t : AdicAlgebra.completion (𝔪 k) S) : x = p * q * r * s * t ↔
      lift F x = lift F p * lift F q * lift F r * lift F s * lift F t := by
  rw [← hF.eq_iff, map_mul, map_mul, map_mul, map_mul]

/-- The first hexagon law. -/
theorem hexagon_fst_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (Φ Φ' : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A))
    (R : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    AdicAlgebra.comulLeft (𝔪 k) Δ' R =
      AdicAlgebra.map (𝔪 k) ((Hopf.swapLast k⟦X⟧ (FormalSeries A)).comp
          (Hopf.swapFirst k⟦X⟧ (FormalSeries A))) Φ *
        AdicAlgebra.map (𝔪 k) (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A)
          (AlgHom.id k⟦X⟧ (FormalSeries A))) R *
        AdicAlgebra.map (𝔪 k) (Hopf.swapLast k⟦X⟧ (FormalSeries A)) Φ' *
        AdicAlgebra.oneTensor (𝔪 k) (FormalSeries A) R * Φ ↔
    Canon.HAdic.extend (Canon.comulFirst Δ) (FormalSeries.toPowerSeries (lift (two k A) R)) =
      PowerSeries.mapAlgHom (Canon.placeLegs ⟨![2, 0, 1], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) *
        Canon.HAdic.leg13 (FormalSeries.toPowerSeries (lift (two k A) R)) *
        PowerSeries.mapAlgHom (Canon.placeLegs ⟨![0, 2, 1], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ')) *
        Canon.HAdic.leg23 (FormalSeries.toPowerSeries (lift (two k A) R)) *
        FormalSeries.toPowerSeries (lift (three k A) Φ) := by
  refine (eq_mul_iff three_injective _ _ _ _ _ _).trans ?_
  rw [comulFirst_eq, three_comulLeft hΔ, lift_swapLast_swapFirst,
    lift_map_placeLegs three_includeLeft_map, lift_map_placeLegs three_swapLast,
    AdicAlgebra.oneTensor, lift_map_placeLegs three_includeRight_map]
  rfl

/-- The second hexagon law. -/
theorem hexagon_snd_iff (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (Φ Φ' : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A))
    (R : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    AdicAlgebra.comulRight (𝔪 k) (FormalSeries A) Δ' R =
      AdicAlgebra.map (𝔪 k) ((Hopf.swapFirst k⟦X⟧ (FormalSeries A)).comp
          (Hopf.swapLast k⟦X⟧ (FormalSeries A))) Φ' *
        AdicAlgebra.map (𝔪 k) (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A)
          (AlgHom.id k⟦X⟧ (FormalSeries A))) R *
        AdicAlgebra.map (𝔪 k) (Hopf.swapFirst k⟦X⟧ (FormalSeries A)) Φ *
        AdicAlgebra.tensorOne (𝔪 k) (FormalSeries A) R * Φ' ↔
    Canon.HAdic.extend (Canon.comulSecond Δ) (FormalSeries.toPowerSeries (lift (two k A) R)) =
      PowerSeries.mapAlgHom (Canon.placeLegs ⟨![1, 2, 0], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ')) *
        Canon.HAdic.leg13 (FormalSeries.toPowerSeries (lift (two k A) R)) *
        PowerSeries.mapAlgHom (Canon.placeLegs ⟨![1, 0, 2], by decide⟩)
          (FormalSeries.toPowerSeries (lift (three k A) Φ)) *
        Canon.HAdic.leg12 (FormalSeries.toPowerSeries (lift (two k A) R)) *
        FormalSeries.toPowerSeries (lift (three k A) Φ') := by
  refine (eq_mul_iff three_injective _ _ _ _ _ _).trans ?_
  rw [comulSecond_eq, three_comulRight hΔ, lift_swapFirst_swapLast,
    lift_map_placeLegs three_includeLeft_map, lift_map_placeLegs three_swapFirst,
    AdicAlgebra.tensorOne, lift_map_placeLegs three_includeLeft]
  rfl

/-- The laws of an antipode. -/
theorem antipode_laws_iff
    (hΔ : ∀ a, FormalSeries.toPowerSeries (lift (two k A) (Δ' (FormalSeries.const a))) = Δ a)
    (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) {S : PowerSeries A ≃ₗ[k] PowerSeries A}
    {T : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A}
    (hT : ∀ a, FormalSeries.toPowerSeries (T a) = S (FormalSeries.toPowerSeries a))
    (α β : FormalSeries A) (Φ Φ' : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    ((∀ a, AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo T α LinearMap.id) (Δ' a) =
        AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • α)) ∧
      (∀ a, AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo LinearMap.id β T) (Δ' a) =
        AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • β)) ∧
      AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree LinearMap.id β T α LinearMap.id) Φ = 1 ∧
      AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree T α LinearMap.id β T) Φ' = 1) ↔
    (∀ x, Canon.HAdic.contract ![(LinearMap.mulRight k (FormalSeries.toPowerSeries α)).comp
          (S.toLinearMap.comp Canon.HAdic.const), Canon.HAdic.const] (Δ x) =
        ε x • FormalSeries.toPowerSeries α) ∧
      (∀ x, Canon.HAdic.contract ![(LinearMap.mulRight k (FormalSeries.toPowerSeries β)).comp
          Canon.HAdic.const, S.toLinearMap.comp Canon.HAdic.const] (Δ x) =
        ε x • FormalSeries.toPowerSeries β) ∧
      Canon.HAdic.contract ![(LinearMap.mulRight k (FormalSeries.toPowerSeries β)).comp
          Canon.HAdic.const, (LinearMap.mulRight k (FormalSeries.toPowerSeries α)).comp
          (S.toLinearMap.comp Canon.HAdic.const), Canon.HAdic.const]
        (FormalSeries.toPowerSeries (lift (three k A) Φ)) = 1 ∧
      Canon.HAdic.contract ![(LinearMap.mulRight k (FormalSeries.toPowerSeries α)).comp
          (S.toLinearMap.comp Canon.HAdic.const),
          (LinearMap.mulRight k (FormalSeries.toPowerSeries β)).comp Canon.HAdic.const,
          S.toLinearMap.comp Canon.HAdic.const]
        (FormalSeries.toPowerSeries (lift (three k A) Φ')) = 1 := by
  have h₁ : ∀ a, (S.toLinearMap.comp Canon.HAdic.const) a =
      FormalSeries.toPowerSeries (T (FormalSeries.const a)) := fun a => (hT _).symm
  have h₂ : ∀ a, ((LinearMap.mulRight k (FormalSeries.toPowerSeries α)).comp
      (S.toLinearMap.comp Canon.HAdic.const)) a =
      FormalSeries.toPowerSeries (T (FormalSeries.const a) * α) := fun a => by
    rw [map_mul, ← h₁]
    rfl
  exact and_congr (antipode_two_iff hΔ hε h₂ fun _ => rfl)
    (and_congr (antipode_two_iff hΔ hε (fun _ => rfl) h₁)
      (and_congr (antipode_three_iff (fun _ => rfl) h₂ (fun _ => rfl) Φ)
        (antipode_three_iff h₂ (fun _ => rfl) h₁ Φ')))

/-- The existence of an antipode. -/
theorem exists_antipode_iff
    (hΔ : ∀ a, FormalSeries.toPowerSeries (lift (two k A) (Δ' (FormalSeries.const a))) = Δ a)
    (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) (Φ Φ' : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    (∃ (S : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A) (α β : FormalSeries A),
      S 1 = 1 ∧ (∀ a b : FormalSeries A, S (a * b) = S b * S a) ∧
      (∀ a, AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo S α LinearMap.id) (Δ' a) =
        AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • α)) ∧
      (∀ a, AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo LinearMap.id β S) (Δ' a) =
        AdicAlgebra.of (𝔪 k) (FormalSeries A) (ε' a • β)) ∧
      AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree LinearMap.id β S α LinearMap.id) Φ = 1 ∧
      AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree S α LinearMap.id β S) Φ' = 1 ∧
      Function.Bijective S) ↔
    ∃ (S : PowerSeries A ≃ₗ[k] PowerSeries A) (α β : PowerSeries A),
      Canon.HAdic.IsAntiAutomorphism S ∧
      (∀ x, Canon.HAdic.contract ![(LinearMap.mulRight k α).comp
        (S.toLinearMap.comp Canon.HAdic.const), Canon.HAdic.const] (Δ x) = ε x • α) ∧
      (∀ x, Canon.HAdic.contract ![(LinearMap.mulRight k β).comp Canon.HAdic.const,
        S.toLinearMap.comp Canon.HAdic.const] (Δ x) = ε x • β) ∧
      Canon.HAdic.contract ![(LinearMap.mulRight k β).comp Canon.HAdic.const,
        (LinearMap.mulRight k α).comp (S.toLinearMap.comp Canon.HAdic.const), Canon.HAdic.const]
        (FormalSeries.toPowerSeries (lift (three k A) Φ)) = 1 ∧
      Canon.HAdic.contract ![(LinearMap.mulRight k α).comp (S.toLinearMap.comp Canon.HAdic.const),
        (LinearMap.mulRight k β).comp Canon.HAdic.const, S.toLinearMap.comp Canon.HAdic.const]
        (FormalSeries.toPowerSeries (lift (three k A) Φ')) = 1 := by
  constructor
  · rintro ⟨T, α, β, hT₁, hTm, l₁, l₂, l₃, l₄, hb⟩
    let S : PowerSeries A ≃ₗ[k] PowerSeries A := LinearEquiv.ofBijective (overBase T)
      (FormalSeries.toPowerSeries.bijective.comp
        (hb.comp FormalSeries.toPowerSeries.symm.bijective))
    refine ⟨S, FormalSeries.toPowerSeries α, FormalSeries.toPowerSeries β, ⟨?_, ?_, ?_⟩,
      (antipode_laws_iff hΔ hε (S := S) (T := T) (fun _ => rfl) α β Φ Φ').1 ⟨l₁, l₂, l₃, l₄⟩⟩
    · exact congrArg FormalSeries.toPowerSeries hT₁
    · exact fun x y => congrArg FormalSeries.toPowerSeries
        (hTm (FormalSeries.toPowerSeries.symm x) (FormalSeries.toPowerSeries.symm y))
    · change FormalSeries.toPowerSeries (T (FormalSeries.toPowerSeries.symm X)) = X
      rw [FormalSeries.toPowerSeries_symm_X_eq_smul (k := k), map_smul, hT₁,
        ← FormalSeries.toPowerSeries_symm_X_eq_smul, RingEquiv.apply_symm_apply]
  · rintro ⟨S, α, β, hS, l⟩
    let T : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A :=
      { toFun := fun a => FormalSeries.toPowerSeries.symm (S (FormalSeries.toPowerSeries a))
        map_add' := fun a b => by rw [map_add, map_add, map_add]
        map_smul' := isAntiAutomorphism_smul hS }
    obtain ⟨α, rfl⟩ := FormalSeries.toPowerSeries.surjective α
    obtain ⟨β, rfl⟩ := FormalSeries.toPowerSeries.surjective β
    obtain ⟨l₁, l₂, l₃, l₄⟩ := (antipode_laws_iff hΔ hε (S := S) (T := T) (fun _ => rfl) α β
      Φ Φ').2 l
    exact ⟨T, α, β, congrArg FormalSeries.toPowerSeries.symm hS.1, fun a b =>
      congrArg FormalSeries.toPowerSeries.symm (hS.2.1 _ _), l₁, l₂, l₃, l₄,
      FormalSeries.toPowerSeries.symm.bijective.comp
        (S.bijective.comp FormalSeries.toPowerSeries.bijective)⟩

variable (ε) in
/-- The extension of the counit to series. -/
def extendCounit : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧ where
  toRingHom := (PowerSeries.map ε.toRingHom).comp (FormalSeries.toPowerSeries (S := A)).toRingHom
  commutes' r := by
    ext n
    exact ε.commutes (coeff n r)

variable (Δ ε) (Φ : (PowerSeries (⨂[k] _ : Fin 3, A))ˣ) (R : PowerSeries (⨂[k] _ : Fin 2, A))

/-- The condition of the proof holds exactly when the series come from a structure of the official
notion. -/
theorem isQuasitriangularQuasiHopf_iff :
    Canon.HAdic.IsQuasitriangularQuasiHopf Δ ε Φ R ↔
      ∃ Q : Hopf.QuasitriangularQuasiHopfAlgebra (Ideal.span {(X : k⟦X⟧)}) (FormalSeries A),
        (∀ a, FormalSeries.toPowerSeries (lift (two k A) (Q.comul (FormalSeries.const a))) = Δ a) ∧
        (∀ a, Q.counit (FormalSeries.const a) = C (ε a)) ∧
        FormalSeries.toPowerSeries (lift (three k A) Q.associator.val) = Φ.val ∧
        FormalSeries.toPowerSeries (lift (two k A) Q.rMatrix.val) = R := by
  constructor
  · intro h
    let e₂ := AlgEquiv.ofBijective (lift (two k A))
      (lift_bijective (completionLift_two_bijective k A))
    let e₃ := AlgEquiv.ofBijective (lift (three k A))
      (lift_bijective (completionLift_three_bijective k A))
    let Δ' := e₂.symm.toAlgHom.comp (extend Δ)
    have hΔ' : ∀ a, lift (two k A) (Δ' a) = extend Δ a := fun a => e₂.apply_symm_apply _
    have hΔ : ∀ a, FormalSeries.toPowerSeries (lift (two k A) (Δ' (FormalSeries.const a))) = Δ a :=
      fun a => by
        rw [hΔ', extend_const]
        rfl
    let Φ' : (AdicAlgebra.completion (𝔪 k)
        ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A))ˣ :=
      Units.map (e₃.symm.toRingHom.comp
        (FormalSeries.toPowerSeries (S := ⨂[k] _ : Fin 3, A)).symm.toRingHom).toMonoidHom Φ
    have hΦ : FormalSeries.toPowerSeries (lift (three k A) Φ'.val) = Φ.val :=
      congrArg FormalSeries.toPowerSeries (e₃.apply_symm_apply _)
    have hΦ' : FormalSeries.toPowerSeries (lift (three k A) Φ'⁻¹.val) = Φ⁻¹.val :=
      congrArg FormalSeries.toPowerSeries (e₃.apply_symm_apply _)
    let R' : (AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A))ˣ :=
      Units.map (e₂.symm.toRingHom.comp
        (FormalSeries.toPowerSeries (S := ⨂[k] _ : Fin 2, A)).symm.toRingHom).toMonoidHom
          h.isUnit.unit
    have hR : FormalSeries.toPowerSeries (lift (two k A) R'.val) = R :=
      congrArg FormalSeries.toPowerSeries (e₂.apply_symm_apply _)
    have hε : ∀ a, extendCounit ε (FormalSeries.const a) = C (ε a) := PowerSeries.map_C _
    have p₁ := (comul_associator_iff hΔ' Φ'.val).2 (by
      rw [hΦ]
      exact h.quasi_coassoc)
    have p₂ := (pentagon_iff hΔ' Φ'.val).2 (by
      rw [hΦ]
      exact h.pentagon)
    have p₃ := (counit_associator_iff hε Φ'.val).2 (by
      rw [hΦ]
      exact h.counit_associator)
    have p₄ := (exists_antipode_iff hΔ hε Φ'.val Φ'⁻¹.val).2 (by
      rw [hΦ, hΦ']
      exact h.antipode)
    have p₅ := (rMatrix_comul_iff hΔ' R'.val).2 (by
      rw [hR]
      exact h.flip_comul_mul)
    have p₆ := (hexagon_fst_iff hΔ' Φ'.val Φ'⁻¹.val R'.val).2 (by
      rw [hΦ, hΦ', hR]
      exact h.hexagon_first)
    have p₇ := (hexagon_snd_iff hΔ' Φ'.val Φ'⁻¹.val R'.val).2 (by
      rw [hΦ, hΦ', hR]
      exact h.hexagon_second)
    exact ⟨⟨⟨Δ', extendCounit ε, Φ', p₁, p₂, (counit_comul_iff hΔ' hε).2 h.counit_left,
      (comul_counit_iff hΔ' hε).2 h.counit_right, p₃⟩, p₄, R', p₅, p₆, p₇⟩, hΔ, hε, hΦ, hR⟩
  · rintro ⟨Q, hΔ, hε, hΦ, hR⟩
    have hΔ' : ∀ a, lift (two k A) (Q.comul a) = extend Δ a := by
      have e : (lift (two k A)).comp Q.comul = extend Δ := FormalSeries.algHom_ext fun a => by
        rw [AlgHom.comp_apply, extend_const, ← hΔ]
        rfl
      exact fun a => AlgHom.congr_fun e a
    have hΦ' : FormalSeries.toPowerSeries (lift (three k A) Q.associator⁻¹.val) = Φ⁻¹.val := by
      have e : Units.map ((FormalSeries.toPowerSeries (S := ⨂[k] _ : Fin 3, A)).toRingHom.comp
          (lift (three k A)).toRingHom).toMonoidHom Q.associator = Φ := Units.ext hΦ
      rw [← e]
      rfl
    have h₁ := (comul_associator_iff hΔ' Q.associator.val).1 Q.comul_associator
    have h₂ := (pentagon_iff hΔ' Q.associator.val).1 Q.pentagon
    have h₃ := (counit_associator_iff hε Q.associator.val).1 Q.counit_associator
    have h₄ := (exists_antipode_iff hΔ hε Q.associator.val Q.associator⁻¹.val).1 Q.exists_antipode
    have h₅ := (rMatrix_comul_iff hΔ' Q.rMatrix.val).1 Q.rMatrix_comul
    have h₆ := (hexagon_fst_iff hΔ' Q.associator.val Q.associator⁻¹.val Q.rMatrix.val).1
      Q.hexagon_fst
    have h₇ := (hexagon_snd_iff hΔ' Q.associator.val Q.associator⁻¹.val Q.rMatrix.val).1
      Q.hexagon_snd
    rw [hΦ] at h₁ h₂ h₃ h₄ h₆ h₇
    rw [hΦ'] at h₄ h₆ h₇
    rw [hR] at h₅ h₆ h₇
    refine ⟨h₁, h₂, (counit_comul_iff hΔ' hε).1 Q.counit_comul,
      (comul_counit_iff hΔ' hε).1 Q.comul_counit, h₃, h₄, ?_, h₅, h₆, h₇⟩
    rw [← hR]
    exact (Q.rMatrix.isUnit.map (lift (two k A))).map FormalSeries.toPowerSeries

end Main

end Published3.Links.QuasitriangularQuasiHopf
