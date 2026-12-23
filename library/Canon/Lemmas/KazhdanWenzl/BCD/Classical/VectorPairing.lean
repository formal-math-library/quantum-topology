/-
The vector representation of a group preserving a bilinear form is a self-dual object whose
crossing squares to one.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Reductive
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The pairing of the vector representation

Let `ι : G →* Matrix d d ℂ` preserve the matrix `ω` on both sides, with `ω² = ε` and `ωᵀ = ε ω`
for a sign `ε` (`TubaWenzl.PreservesForm`).

* `TubaWenzl.polyLin`, `TubaWenzl.polyHom`: morphisms of polynomial representations as linear
  maps.
* `TubaWenzl.PreservesForm.exactPairing`: the tensor of `ω` and the form `ε ω` make the vector
  representation its own dual in the category of polynomial representations.
* `TubaWenzl.PreservesForm.crossingData`: the flip of the vector representation has the data
  `1`, `-1`, `ε` with loop value `ε · card d`.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl
open scoped Matrix TensorProduct

namespace TubaWenzl

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d] {ι : G →* Matrix d d ℂ}
  {U V W : (FDRep.IsPolynomial ι).FullSubcategory}

/-- The linear map of a morphism of polynomial representations. -/
noncomputable abbrev polyLin (f : V ⟶ W) : V.obj →ₗ[ℂ] W.obj := f.hom.hom.hom.hom

/-- A morphism of polynomial representations from an equivariant linear map. -/
noncomputable def polyHom (f : V.obj →ₗ[ℂ] W.obj)
    (hf : ∀ g v, f (V.obj.ρ g v) = W.obj.ρ g (f v)) : V ⟶ W :=
  ObjectProperty.homMk
    { hom := TensorCat.fgModuleCatHomOfLinearMap (V := V.obj.V) (W := W.obj.V) f
      comm := fun g => by
        apply FGModuleCat.hom_ext
        exact LinearMap.ext fun v => hf g v }

/-- A morphism of polynomial representations is determined by its linear map. -/
theorem polyLin_injective : Function.Injective (polyLin : (V ⟶ W) → _) := fun _ _ h =>
  ObjectProperty.hom_ext _ (TensorCat.fdRepLin_injective h)

/-- The form tensor of a matrix as a linear map. -/
noncomputable def cupLin (ω : Matrix d d ℂ) : ℂ →ₗ[ℂ] (d → ℂ) ⊗[ℂ] (d → ℂ) :=
  LinearMap.toSpanSingleton ℂ _
    (∑ a, ∑ b, ω a b • (Pi.single a (1 : ℂ) ⊗ₜ[ℂ] Pi.single b (1 : ℂ)))

/-- The bilinear form of a matrix as a linear map on the tensor square. -/
noncomputable def capLin (B : Matrix d d ℂ) : (d → ℂ) ⊗[ℂ] (d → ℂ) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (Matrix.toLinearMap₂' ℂ B)

/-- The value of the bilinear form. -/
theorem capLin_tmul (B : Matrix d d ℂ) (x y : d → ℂ) :
    capLin B (x ⊗ₜ[ℂ] y) = x ⬝ᵥ B *ᵥ y := by
  simp [capLin, Matrix.toLinearMap₂'_apply']

/-- The coordinates of a tensor square under a matrix. -/
theorem map_cupLin (M ω : Matrix d d ℂ) :
    TensorProduct.map M.mulVecLin M.mulVecLin (cupLin ω 1) = cupLin (M * ω * Mᵀ) 1 := by
  apply ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)).repr.injective
  ext ⟨a, b⟩
  simp [cupLin, Matrix.mul_apply, Pi.single_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The first zigzag of a matrix and a bilinear form inverse to it. -/
theorem capLin_cupLin {B ω : Matrix d d ℂ} (h : B * ω = 1) (x : d → ℂ) (c : ℂ) :
    TensorProduct.map (capLin B) LinearMap.id
        ((TensorProduct.assoc ℂ (d → ℂ) (d → ℂ) (d → ℂ)).symm.toLinearMap
          (TensorProduct.map LinearMap.id (cupLin ω) (x ⊗ₜ[ℂ] c))) = (1 : ℂ) ⊗ₜ[ℂ] (c • x) := by
  apply (TensorProduct.lid ℂ (d → ℂ)).injective
  ext f
  trans c * (x ᵥ* (B * ω)) f
  · simp [cupLin, capLin_tmul, TensorProduct.tmul_sum, Matrix.vecMul, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Pi.single_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [h, Matrix.vecMul_one]; simp

/-- The second zigzag of a matrix and a bilinear form inverse to it. -/
theorem cupLin_capLin {B ω : Matrix d d ℂ} (h : ω * B = 1) (x : d → ℂ) (c : ℂ) :
    TensorProduct.map LinearMap.id (capLin B)
        ((TensorProduct.assoc ℂ (d → ℂ) (d → ℂ) (d → ℂ)).toLinearMap
          (TensorProduct.map (cupLin ω) LinearMap.id (c ⊗ₜ[ℂ] x))) = (c • x) ⊗ₜ[ℂ] (1 : ℂ) := by
  apply (TensorProduct.rid ℂ (d → ℂ)).injective
  ext f
  trans c * ((ω * B) *ᵥ x) f
  · simp only [cupLin, TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply,
      LinearMap.id_apply, Finset.smul_sum, smul_smul, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul', map_sum, map_smul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul]
    simp [capLin_tmul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [h, Matrix.one_mulVec]; simp

/-- The group of `ι` preserves the matrix `ω` on both sides, and `ω` is symmetric or skew with
square `ε = ±1`. -/
structure PreservesForm (ι : G →* Matrix d d ℂ) (ω : Matrix d d ℂ) (ε : ℂ) : Prop where
  /-- The form tensor is fixed. -/
  mul_mul_transpose : ∀ g, ι g * ω * (ι g)ᵀ = ω
  /-- The bilinear form is fixed. -/
  transpose_mul_mul : ∀ g, (ι g)ᵀ * ω * ι g = ω
  /-- The square of the matrix. -/
  sq : ω * ω = ε • 1
  /-- The symmetry of the matrix. -/
  transpose : ωᵀ = ε • ω
  /-- The scalar is a sign. -/
  eps_sq : ε * ε = 1

namespace PreservesForm

variable {ω : Matrix d d ℂ} {ε : ℂ} (hF : PreservesForm ι ω ε)
include hF

/-- The coevaluation of the vector representation. -/
noncomputable def cup :
    𝟙_ (FDRep.IsPolynomial ι).FullSubcategory ⟶ polyVector ι ⊗ polyVector ι :=
  polyHom (cupLin ω) fun g (v : ℂ) => by
    change cupLin ω v = TensorProduct.map (ι g).mulVecLin (ι g).mulVecLin (cupLin ω v)
    have h : cupLin ω v = v • cupLin ω 1 := by simp [cupLin]
    rw [h, map_smul, map_cupLin, hF.mul_mul_transpose]

/-- The evaluation of the vector representation. -/
noncomputable def cap :
    polyVector ι ⊗ polyVector ι ⟶ 𝟙_ (FDRep.IsPolynomial ι).FullSubcategory :=
  polyHom (capLin (ε • ω)) fun g v => by
    change capLin (ε • ω) (TensorProduct.map (ι g).mulVecLin (ι g).mulVecLin v) =
      capLin (ε • ω) v
    refine LinearMap.congr_fun (TensorProduct.ext' (h := capLin (ε • ω))
      (g := capLin (ε • ω) ∘ₗ TensorProduct.map (ι g).mulVecLin (ι g).mulVecLin) fun x y => ?_) v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Matrix.mulVecLin_apply, capLin_tmul]
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul,
      hF.transpose_mul_mul]

omit hF in
/-- The linear map of the inverse associator. -/
theorem polyLin_associator_inv :
    polyLin (α_ U V W).inv = (TensorProduct.assoc ℂ U.obj V.obj W.obj).symm.toLinearMap :=
  TensorProduct.ext' fun u y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => rfl
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

omit hF in
/-- The linear map of the associator. -/
theorem polyLin_associator_hom :
    polyLin (α_ U V W).hom = (TensorProduct.assoc ℂ U.obj V.obj W.obj).toLinearMap :=
  TensorProduct.ext' fun y w => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]

/-- The vector representation is its own dual. -/
@[implicit_reducible]
noncomputable def exactPairing : ExactPairing (polyVector ι) (polyVector ι) where
  coevaluation' := hF.cup
  evaluation' := hF.cap
  coevaluation_evaluation' := by
    refine polyLin_injective (TensorProduct.ext' fun (x : d → ℂ) (c : ℂ) => ?_)
    change TensorProduct.map (capLin (ε • ω)) LinearMap.id
        (polyLin (α_ (polyVector ι) (polyVector ι) (polyVector ι)).inv
          (TensorProduct.map LinearMap.id (cupLin ω) (x ⊗ₜ[ℂ] c))) = (1 : ℂ) ⊗ₜ[ℂ] (c • x)
    rw [polyLin_associator_inv]
    exact capLin_cupLin (by rw [Matrix.smul_mul, hF.sq, smul_smul, hF.eps_sq, one_smul]) x c
  evaluation_coevaluation' := by
    refine polyLin_injective (TensorProduct.ext' fun (c : ℂ) (x : d → ℂ) => ?_)
    change TensorProduct.map LinearMap.id (capLin (ε • ω))
        (polyLin (α_ (polyVector ι) (polyVector ι) (polyVector ι)).hom
          (TensorProduct.map (cupLin ω) LinearMap.id (c ⊗ₜ[ℂ] x))) = (c • x) ⊗ₜ[ℂ] (1 : ℂ)
    rw [polyLin_associator_hom]
    exact cupLin_capLin (by rw [Matrix.mul_smul, hF.sq, smul_smul, hF.eps_sq, one_smul]) x c

/-- The flip of the vector representation has the eigenvalue `ε` on the form and squares to
one; the loop has the value `ε · card d`. -/
theorem crossingData :
    letI := hF.exactPairing
    SelfDual.CrossingData (k := ℂ) (polyVector ι) 1 (-1) ε (ε * Fintype.card d) := by
  let := hF.exactPairing
  have hsym : ∀ a b, ω b a = ε * ω a b := fun a b => by
    simpa using congrFun (congrFun hF.transpose a) b
  refine ⟨fun h => by simpa [h] using hF.eps_sq, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine polyLin_injective (LinearMap.ext_ring ?_)
    change capLin (ε • ω) (cupLin ω 1) = (ε * Fintype.card d) * 1
    have hE : ∑ a, ∑ b, ω a b * ω a b = (Fintype.card d : ℂ) := by
      have h := congrArg Matrix.trace (show ωᵀ * ω = 1 by
        rw [hF.transpose, Matrix.smul_mul, hF.sq, smul_smul, hF.eps_sq, one_smul])
      rw [Matrix.trace_one, Matrix.trace] at h
      rw [← h, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by simp [Matrix.mul_apply]
    rw [← hE, Finset.mul_sum, mul_one]
    simp only [cupLin, LinearMap.toSpanSingleton_apply, one_smul, map_sum, map_smul, capLin_tmul,
      Matrix.mulVec_single_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp [Matrix.col]; ring
  · linear_combination -hF.eps_sq
  · refine polyLin_injective (LinearMap.ext_ring ?_)
    change TensorProduct.comm ℂ (d → ℂ) (d → ℂ) (cupLin ω 1) = ε • cupLin ω 1
    simp only [cupLin, LinearMap.toSpanSingleton_apply, map_sum, map_smul,
      TensorProduct.comm_tmul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hsym a b]; congr 1; ring
  · refine polyLin_injective (TensorProduct.ext' fun (x y : d → ℂ) => ?_)
    change capLin (ε • ω) (y ⊗ₜ[ℂ] x) = ε * capLin (ε • ω) (x ⊗ₜ[ℂ] y)
    rw [capLin_tmul, capLin_tmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_smul, hF.transpose, dotProduct_comm]
    simp [Matrix.smul_mulVec, dotProduct_smul]
  · rw [add_neg_cancel, mul_zero, zero_smul, zero_smul, mul_neg, mul_one, neg_smul, one_smul,
      zero_sub, neg_neg, add_zero]
    exact polyLin_injective (TensorProduct.ext' fun _ _ => rfl)

end PreservesForm

end TubaWenzl
