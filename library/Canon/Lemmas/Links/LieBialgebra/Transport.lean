/-
Carrying a quantized enveloping algebra along a series of linear automorphisms.
-/
import Canon.Lemmas.Quantization.BimonQUE
import Canon.Lemmas.Quantization.EvalIntertwine
import Canon.Lemmas.Quantization.TwistQUE

/-!
# Carrying a quantized enveloping algebra along a series of automorphisms

A series `φ` of linear maps of `U(L)` that begins with the identity is an automorphism of
`U(L)[[ħ]]`. It carries a quantized enveloping algebra to another one. The exponential series of a
coderivation of `U(L)` changes only the multiplication, and that of a derivation changes only the
comultiplication.

## Main results

* `QUEAlgebra.exists_transport`: the structure carried along a series of automorphisms.
* `QUEAlgebra.exists_comul_eq_const`: the comultiplication does not determine the multiplication.
* `QUEAlgebra.exists_mul_eq_const`: the multiplication does not determine the comultiplication.
-/

open FormalHom FormalLinearMap TensorProduct

universe u v

namespace QUEAlgebra

variable {k : Type u} [CommRing k]

/-- A series and its inverse cancel. -/
theorem seriesComp_cancel {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup X] [Module k X] {ψ : ℕ → (X →ₗ[k] W)} {φ : ℕ → (W →ₗ[k] X)}
    (h : seriesComp ψ φ = seriesConst LinearMap.id) (f : ℕ → (V →ₗ[k] W)) :
    seriesComp ψ (seriesComp φ f) = f := by
  rw [← seriesComp_assoc, h, id_seriesComp]

variable {g : Type v} [LieRing g] [LieAlgebra k g]

open CategoryTheory in
/-- The exchange of the two middle factors is natural. -/
theorem tensorTensorTensorComm_seriesTensor
    (a b c d : ℕ → (UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)) :
    seriesComp (seriesConst (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)
        (seriesTensor (seriesTensor a b) (seriesTensor c d)) =
      seriesComp (seriesTensor (seriesTensor a c) (seriesTensor b d))
        (seriesConst (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap) := by
  let F (f : ℕ → (UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)) :
    FormalHom.SeriesModule.envObj k g ⟶ FormalHom.SeriesModule.envObj k g := ⟨f⟩
  have h := congrArg FormalHom.SeriesModule.Hom.series
    (MonoidalCategory.tensorμ_natural (F a) (F b) (F c) (F d))
  rw [FormalHom.SeriesModule.series_comp, FormalHom.SeriesModule.series_comp,
    FormalHom.SeriesModule.series_tensorμ] at h
  simp only [FormalHom.SeriesModule.series_tensorHom] at h
  rw [seriesConst_eq_const]
  exact h

/-- The inverse of the left unit identification is natural. -/
theorem id_seriesTensor_lid_symm {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : ℕ → (V →ₗ[k] W)) :
    seriesComp (seriesTensor (seriesConst LinearMap.id) f)
        (seriesConst (TensorProduct.lid k V).symm.toLinearMap) =
      seriesComp (seriesConst (TensorProduct.lid k W).symm.toLinearMap) f := by
  rw [id_seriesTensor, seriesComp_seriesConst, seriesConst_seriesComp]
  rfl

/-- The inverse of the right unit identification is natural. -/
theorem seriesTensor_id_rid_symm {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : ℕ → (V →ₗ[k] W)) :
    seriesComp (seriesTensor f (seriesConst LinearMap.id))
        (seriesConst (TensorProduct.rid k V).symm.toLinearMap) =
      seriesComp (seriesConst (TensorProduct.rid k W).symm.toLinearMap) f := by
  rw [seriesTensor_id, seriesComp_seriesConst, seriesConst_seriesComp]
  rfl

/-- The structure carried along the automorphism `φ` with the inverse `ψ`. -/
theorem exists_transport (A : QUEAlgebra k g)
    {φ ψ : ℕ → (UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)}
    (h₁ : seriesComp φ ψ = seriesConst LinearMap.id)
    (h₂ : seriesComp ψ φ = seriesConst LinearMap.id) (h₀ : φ 0 = LinearMap.id) :
    ∃ A' : QUEAlgebra k g, A'.mul = seriesComp φ (seriesComp A.mul (seriesTensor ψ ψ)) ∧
      A'.comul = seriesComp (seriesTensor φ φ) (seriesComp A.comul ψ) := by
  have h₀' : ψ 0 = LinearMap.id := by
    simpa [seriesComp, seriesConst, h₀] using congrFun h₁ 0
  have h₃ : seriesComp (seriesTensor ψ ψ) (seriesTensor φ φ) = seriesConst LinearMap.id := by
    rw [seriesTensor_comp_seriesTensor, h₂, seriesTensor_seriesConst, TensorProduct.map_id]
  refine ⟨{ mul := seriesComp φ (seriesComp A.mul (seriesTensor ψ ψ))
            unit := seriesComp φ A.unit
            comul := seriesComp (seriesTensor φ φ) (seriesComp A.comul ψ)
            counit := seriesComp A.counit ψ
            antipode := seriesComp φ (seriesComp A.antipode ψ)
            mul_zero := ?_
            unit_zero := ?_
            comul_zero := ?_
            counit_zero := ?_
            mul_assoc := ?_
            unit_mul := ?_
            mul_unit := ?_
            comul_mul := ?_
            comul_unit := ?_
            counit_mul := ?_
            counit_unit := ?_
            counit_comul := ?_
            comul_counit := ?_
            coassoc := ?_
            antipode_left := ?_
            antipode_right := ?_ }, rfl, rfl⟩
  · simp [seriesComp, seriesTensor, h₀, h₀', A.mul_zero]
  · simp [seriesComp, h₀, A.unit_zero]
  · simp [seriesComp, seriesTensor, h₀, h₀', A.comul_zero]
  · simp [seriesComp, h₀', A.counit_zero]
  · -- associativity
    have e₁ : seriesTensor (seriesComp A.mul (seriesTensor ψ ψ)) ψ =
        seriesComp (seriesTensor A.mul (seriesConst LinearMap.id))
          (seriesTensor (seriesTensor ψ ψ) ψ) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp]
    have e₂ : seriesTensor ψ (seriesComp A.mul (seriesTensor ψ ψ)) =
        seriesComp (seriesTensor (seriesConst LinearMap.id) A.mul)
          (seriesTensor ψ (seriesTensor ψ ψ)) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp]
    simp only [seriesComp_assoc]
    rw [← seriesComp_assoc (seriesTensor ψ ψ) (seriesTensor (seriesConst LinearMap.id) _),
      seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_cancel h₂,
      seriesComp_id, e₁, e₂, seriesComp_assoc, ← assoc_seriesTensor, ← seriesComp_assoc A.mul,
      A.mul_assoc]
    simp only [seriesComp_assoc]
  · -- left unit
    have e : seriesTensor A.unit ψ = seriesComp (seriesTensor A.unit (seriesConst LinearMap.id))
        (seriesTensor (seriesConst LinearMap.id) ψ) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp, seriesComp_id]
    rw [seriesComp_assoc, seriesComp_assoc, seriesTensor_comp_seriesTensor, seriesComp_cancel h₂,
      seriesComp_id, e, ← seriesComp_assoc A.mul, A.unit_mul, lid_seriesTensor,
      seriesComp_cancel h₁]
  · -- right unit
    have e : seriesTensor ψ A.unit = seriesComp (seriesTensor (seriesConst LinearMap.id) A.unit)
        (seriesTensor ψ (seriesConst LinearMap.id)) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp, seriesComp_id]
    rw [seriesComp_assoc, seriesComp_assoc, seriesTensor_comp_seriesTensor, seriesComp_cancel h₂,
      seriesComp_id, e, ← seriesComp_assoc A.mul, A.mul_unit, rid_seriesTensor,
      seriesComp_cancel h₁]
  · -- the comultiplication respects products
    have h₄ : seriesComp (seriesTensor (seriesTensor ψ ψ) (seriesTensor ψ ψ))
        (seriesTensor (seriesTensor φ φ) (seriesTensor φ φ)) = seriesConst LinearMap.id := by
      rw [seriesTensor_comp_seriesTensor, h₃, seriesTensor_seriesConst, TensorProduct.map_id]
    simp only [← seriesTensor_comp_seriesTensor, seriesComp_assoc]
    rw [seriesComp_cancel h₂, ← seriesComp_assoc A.comul, A.comul_mul,
      ← seriesComp_assoc (seriesTensor (seriesTensor ψ ψ) (seriesTensor ψ ψ)) (seriesConst _),
      ← tensorTensorTensorComm_seriesTensor]
    simp only [seriesComp_assoc]
    rw [seriesComp_cancel h₄]
  · -- the comultiplication respects the unit
    rw [seriesComp_assoc, seriesComp_assoc, seriesComp_cancel h₂, A.comul_unit, ← seriesComp_assoc,
      seriesTensor_comp_seriesTensor]
  · -- the counit respects products
    rw [seriesComp_assoc, seriesComp_cancel h₂, ← seriesComp_assoc, A.counit_mul, seriesComp_assoc,
      seriesTensor_comp_seriesTensor]
  · -- the counit respects the unit
    rw [seriesComp_assoc, seriesComp_cancel h₂, A.counit_unit]
  · -- left counit
    have e : seriesTensor A.counit φ = seriesComp (seriesTensor (seriesConst LinearMap.id) φ)
        (seriesTensor A.counit (seriesConst LinearMap.id)) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp, seriesComp_id]
    rw [← seriesComp_assoc, seriesTensor_comp_seriesTensor, seriesComp_assoc, h₂, seriesComp_id,
      id_seriesComp, e, seriesComp_assoc, ← seriesComp_assoc _ A.comul, A.counit_comul,
      ← seriesComp_assoc, id_seriesTensor_lid_symm, seriesComp_assoc, h₁, seriesComp_id]
  · -- right counit
    have e : seriesTensor φ A.counit = seriesComp (seriesTensor φ (seriesConst LinearMap.id))
        (seriesTensor (seriesConst LinearMap.id) A.counit) := by
      rw [seriesTensor_comp_seriesTensor, id_seriesComp, seriesComp_id]
    rw [← seriesComp_assoc, seriesTensor_comp_seriesTensor, seriesComp_assoc, h₂, seriesComp_id,
      id_seriesComp, e, seriesComp_assoc, ← seriesComp_assoc _ A.comul, A.comul_counit,
      ← seriesComp_assoc, seriesTensor_id_rid_symm, seriesComp_assoc, h₁, seriesComp_id]
  · -- coassociativity
    have e₁ : seriesComp (seriesTensor (seriesComp (seriesTensor φ φ) (seriesComp A.comul ψ))
        (seriesConst LinearMap.id)) (seriesTensor φ φ) =
        seriesComp (seriesTensor (seriesTensor φ φ) φ)
          (seriesTensor A.comul (seriesConst LinearMap.id)) := by
      rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_assoc,
        seriesComp_assoc, h₂, seriesComp_id, id_seriesComp, seriesComp_id]
    have e₂ : seriesComp (seriesTensor (seriesConst LinearMap.id)
        (seriesComp (seriesTensor φ φ) (seriesComp A.comul ψ))) (seriesTensor φ φ) =
        seriesComp (seriesTensor φ (seriesTensor φ φ))
          (seriesTensor (seriesConst LinearMap.id) A.comul) := by
      rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_assoc,
        seriesComp_assoc, h₂, seriesComp_id, id_seriesComp, seriesComp_id]
    rw [← seriesComp_assoc _ (seriesTensor φ φ), e₁, ← seriesComp_assoc _ (seriesTensor φ φ), e₂,
      seriesComp_assoc, seriesComp_assoc, ← seriesComp_assoc (seriesConst _), assoc_seriesTensor,
      seriesComp_assoc, ← seriesComp_assoc _ A.comul, ← seriesComp_assoc _ A.comul,
      ← seriesComp_assoc (seriesConst _), A.coassoc]
  · -- left antipode
    have e : seriesComp (seriesTensor ψ ψ) (seriesComp (seriesTensor
        (seriesComp φ (seriesComp A.antipode ψ)) (seriesConst LinearMap.id)) (seriesTensor φ φ)) =
        seriesTensor A.antipode (seriesConst LinearMap.id) := by
      rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_assoc,
        seriesComp_cancel h₂, seriesComp_assoc, h₂, seriesComp_id, id_seriesComp, h₂]
    rw [seriesComp_assoc, seriesComp_assoc, ← seriesComp_assoc _ (seriesTensor φ φ),
      ← seriesComp_assoc (seriesTensor ψ ψ), e, ← seriesComp_assoc _ A.comul,
      ← seriesComp_assoc A.mul, A.antipode_left, seriesComp_assoc, seriesComp_assoc]
  · -- right antipode
    have e : seriesComp (seriesTensor ψ ψ) (seriesComp (seriesTensor (seriesConst LinearMap.id)
        (seriesComp φ (seriesComp A.antipode ψ))) (seriesTensor φ φ)) =
        seriesTensor (seriesConst LinearMap.id) A.antipode := by
      rw [seriesTensor_comp_seriesTensor, seriesTensor_comp_seriesTensor, seriesComp_assoc,
        seriesComp_cancel h₂, seriesComp_assoc, h₂, seriesComp_id, id_seriesComp, h₂]
    rw [seriesComp_assoc, seriesComp_assoc, ← seriesComp_assoc _ (seriesTensor φ φ),
      ← seriesComp_assoc (seriesTensor ψ ψ), e, ← seriesComp_assoc _ A.comul,
      ← seriesComp_assoc A.mul, A.antipode_right, seriesComp_assoc, seriesComp_assoc]

/-- The enveloping algebra without deformation. -/
theorem exists_undeformed : ∃ A : QUEAlgebra k g,
    A.mul = const (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.comul = const Coalgebra.comul := by
  have h₁ : UniversalEnvelopingAlgebra.twistPair (k := k) (g := g) 1 = 1 := by
    simp [UniversalEnvelopingAlgebra.twistPair]
  obtain ⟨A, hm, -, hc⟩ := UniversalEnvelopingAlgebra.exists_queAlgebra_comul (k := k) (g := g) 1
    (by simp) (by simp) (by simp) (Φ := 1)
    (fun d => by rcases d with _ | d <;> simp [PowerSeries.coeff_one])
    (by simp [h₁, UniversalEnvelopingAlgebra.twistedAssociator])
  refine ⟨A, hm.trans (seriesConst_eq_const _), hc.trans ?_⟩
  refine funext fun n => LinearMap.ext fun a => ?_
  rw [UniversalEnvelopingAlgebra.twistComulSeries_apply]
  rcases n with _ | n
  · simp only [UniversalEnvelopingAlgebra.twistComulHom_apply, Units.val_one, one_mul, inv_one,
      mul_one, PowerSeries.coeff_zero_C, const_zero]
    rfl
  · simp [UniversalEnvelopingAlgebra.twistComulHom_apply]

section Exponential

variable [Algebra ℚ k]

/-- The term of index `0` of an exponential series. -/
theorem ofSeries_halfExp_zero {V : Type*} [AddCommGroup V] [Module k V] (a : Module.End k V) :
    ofSeries (PowerSeries.halfExp k a) 0 = LinearMap.id := by
  simp [ofSeries_apply, PowerSeries.coeff_halfExp, Module.End.one_eq_id]

/-- The term of index `1` of an exponential series. -/
theorem ofSeries_halfExp_one {V : Type*} [AddCommGroup V] [Module k V] (a : Module.End k V) :
    ofSeries (PowerSeries.halfExp k a) 1 = algebraMap ℚ k 2⁻¹ • a := by
  simp [ofSeries_apply, PowerSeries.coeff_halfExp]

variable {T : Module.End k (UniversalEnvelopingAlgebra k g)}
  {S : Module.End k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)}
  (hS : S = T.rTensor _ + T.lTensor _)

include hS

/-- The tensor square of an exponential series. -/
theorem seriesTensor_halfExp : seriesTensor (ofSeries (PowerSeries.halfExp k T))
    (ofSeries (PowerSeries.halfExp k T)) = ofSeries (PowerSeries.halfExp k S) := by
  have h : Commute (Module.End.rTensorAlgHom k _ (UniversalEnvelopingAlgebra k g) T)
      (Module.End.lTensorAlgHom k _ (UniversalEnvelopingAlgebra k g) T) :=
    TensorProduct.ext' fun a b => rfl
  have h₁ := PowerSeries.map_halfExp k
    (Module.End.rTensorAlgHom k _ (UniversalEnvelopingAlgebra k g)) T
  have h₂ := PowerSeries.map_halfExp k
    (Module.End.lTensorAlgHom k _ (UniversalEnvelopingAlgebra k g)) T
  rw [seriesTensor_eq_comp, rTensor_ofSeries, lTensor_ofSeries, ← ofSeries_mul, hS]
  refine congrArg ofSeries (.trans ?_ (PowerSeries.halfExp_add k h).symm)
  exact congrArg₂ (· * ·) h₁ h₂

/-- The enveloping algebra carried along the exponential series of an endomorphism `T`. -/
theorem exists_halfExp : ∃ A : QUEAlgebra k g,
    A.mul = comp (ofSeries (PowerSeries.halfExp k (-T)))
      (comp (const (LinearMap.mul' k _)) (ofSeries (PowerSeries.halfExp k S))) ∧
    A.comul = comp (ofSeries (PowerSeries.halfExp k (-S)))
      (comp (const Coalgebra.comul) (ofSeries (PowerSeries.halfExp k T))) := by
  obtain ⟨A, hm, hc⟩ := exists_undeformed (k := k) (g := g)
  obtain ⟨A', hm', hc'⟩ := A.exists_transport
    (φ := ofSeries (PowerSeries.halfExp k (-T))) (ψ := ofSeries (PowerSeries.halfExp k T))
    (by
      rw [seriesComp_eq_comp, ← ofSeries_mul, PowerSeries.halfExp_neg_mul, ofSeries_one,
        seriesConst_eq_const])
    (by
      rw [seriesComp_eq_comp, ← ofSeries_mul, PowerSeries.halfExp_mul_neg, ofSeries_one,
        seriesConst_eq_const])
    (ofSeries_halfExp_zero _)
  have hS' : -S = (-T).rTensor _ + (-T).lTensor _ := by
    rw [LinearMap.rTensor_neg, LinearMap.lTensor_neg, ← neg_add, hS]
  refine ⟨A', ?_, ?_⟩
  · rw [hm', hm, seriesTensor_halfExp hS]
    rfl
  · rw [hc', hc, seriesTensor_halfExp hS']
    rfl

/-- A coderivation `T` of `U(L)` gives a quantized enveloping algebra with the comultiplication of
`U(L)`. Its multiplication differs from that of `U(L)` if `T` is no derivation. -/
theorem exists_comul_eq_const (hT : Coalgebra.comul ∘ₗ T = S ∘ₗ Coalgebra.comul) :
    ∃ A : QUEAlgebra k g, A.comul = const Coalgebra.comul ∧
      A.mul 1 = algebraMap ℚ k 2⁻¹ • (LinearMap.mul' k _ ∘ₗ S - T ∘ₗ LinearMap.mul' k _) := by
  obtain ⟨A, hm, hc⟩ := exists_halfExp hS
  refine ⟨A, ?_, ?_⟩
  · rw [hc, const_comp_ofSeries_halfExp hT, ← FormalHom.comp_assoc, ← ofSeries_mul,
      PowerSeries.halfExp_neg_mul, ofSeries_one, const_id_comp]
  · rw [hm]
    simp [comp_apply, Finset.Nat.antidiagonal_succ, ofSeries_halfExp_zero, ofSeries_halfExp_one,
      LinearMap.comp_smul, LinearMap.smul_comp, sub_eq_add_neg]

/-- A derivation `T` of `U(L)` gives a quantized enveloping algebra with the multiplication of
`U(L)`. Its comultiplication differs from that of `U(L)` if `T` is no coderivation. -/
theorem exists_mul_eq_const (hT : LinearMap.mul' k _ ∘ₗ S = T ∘ₗ LinearMap.mul' k _) :
    ∃ A : QUEAlgebra k g, A.mul = const (LinearMap.mul' k _) ∧
      A.comul 1 = algebraMap ℚ k 2⁻¹ • (Coalgebra.comul ∘ₗ T - S ∘ₗ Coalgebra.comul) := by
  obtain ⟨A, hm, hc⟩ := exists_halfExp hS
  refine ⟨A, ?_, ?_⟩
  · rw [hm, const_comp_ofSeries_halfExp hT, ← FormalHom.comp_assoc, ← ofSeries_mul,
      PowerSeries.halfExp_neg_mul, ofSeries_one, const_id_comp]
  · rw [hc]
    simp [comp_apply, Finset.Nat.antidiagonal_succ, ofSeries_halfExp_zero, ofSeries_halfExp_one,
      LinearMap.comp_smul, LinearMap.smul_comp, sub_eq_add_neg]

end Exponential

end QUEAlgebra
