/-
Products of forms on the states at the points of a disjoint union.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.ProductForm
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# Products of forms on a disjoint union

When the further points of a curve on a disjoint union are numbered from those in the two
summands, the states at its points are the tensor product of the states at the points of the two
summands, and a pair of forms gives the product form.  The operators of the connection split as
sums over the summands, and products respect propagation of vacua.

## Main definitions and results

* `LevelVacua.splitTensor`: the states at the points of the two summands.
* `LevelVacua.productForm`: the product of two forms.
* `LevelVacua.splitTensor_connectionOperator`: the operators split.
* `LevelVacua.IsPropagation.productForm`: products respect propagation.
-/

open Function BordismB CFT LieAlgebra FarTopology.ConformalBlocks
open scoped TensorProduct

noncomputable section

namespace LevelVacua

variable {S T : MarkedSurface} {m₁ m₂ n : ℕ}

variable {D : LevelData} {l : (S.union T).points → D.Label}
  {l₁ : S.points → D.Label} {l₂ : T.points → D.Label}

/-- The weights at the points of the first summand. -/
theorem pointWeight_splitIndex_inl (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex S m₁) :
    pointWeight D l (splitIndex S T v (.inl i)) = pointWeight D l₁ i := by
  rcases i with p | k
  · exact hl₁ p
  · rfl

/-- The weights at the points of the second summand. -/
theorem pointWeight_splitIndex_inr (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (i : PointIndex T m₂) :
    pointWeight D l (splitIndex S T v (.inr i)) = pointWeight D l₂ i := by
  rcases i with p | k
  · exact hl₂ p
  · rfl

variable (D) (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p) (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n)

/-- The states at the points of a union as a tensor product over the two summands. -/
def splitTensor :
    StateSpace D l n ≃ₗ[ℂ] StateSpace D l₁ m₁ ⊗[ℂ] StateSpace D l₂ m₂ :=
  (PiTensorProduct.reindex ℂ (fun i => D.module (pointWeight D l i))
      (splitIndex S T v).symm).trans
    ((PiTensorProduct.tmulEquivDep ℂ fun i =>
        D.module (pointWeight D l (splitIndex S T v i))).symm.trans
      (TensorProduct.congr
        (PiTensorProduct.congr fun i => moduleCast D (pointWeight_splitIndex_inl hl₁ v i))
        (PiTensorProduct.congr fun i => moduleCast D (pointWeight_splitIndex_inr hl₂ v i))))

/-- The splitting of a pure tensor. -/
theorem splitTensor_tprod (w : ∀ i, D.module (pointWeight D l i)) :
    splitTensor D hl₁ hl₂ v (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i =>
          moduleCast D (pointWeight_splitIndex_inl hl₁ v i) (w (splitIndex S T v (.inl i)))) ⊗ₜ
        PiTensorProduct.tprod ℂ (fun i =>
          moduleCast D (pointWeight_splitIndex_inr hl₂ v i) (w (splitIndex S T v (.inr i)))) :=
    by
  rw [splitTensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PiTensorProduct.reindex_tprod]
  refine (congrArg _ (PiTensorProduct.tmulEquivDep_symm_apply (R := ℂ) _
    fun i => w (splitIndex S T v i))).trans ?_
  rw [TensorProduct.congr_tmul]
  exact congrArg₂ (· ⊗ₜ ·) (PiTensorProduct.congr_tprod _ _) (PiTensorProduct.congr_tprod _ _)

/-- **The product of forms** on the states of the two summands, as a form on those of the
union. -/
def productForm :
    Module.Dual ℂ (StateSpace D l₁ m₁) ⊗[ℂ] Module.Dual ℂ (StateSpace D l₂ m₂) →ₗ[ℂ]
      Module.Dual ℂ (StateSpace D l n) :=
  (splitTensor D hl₁ hl₂ v).toLinearMap.dualMap ∘ₗ TensorProduct.dualDistrib ℂ _ _

/-- The value of a product on a pure tensor is the product of the values. -/
theorem productForm_tprod (Φ : Module.Dual ℂ (StateSpace D l₁ m₁))
    (Ψ : Module.Dual ℂ (StateSpace D l₂ m₂)) (w : ∀ i, D.module (pointWeight D l i)) :
    productForm D hl₁ hl₂ v (Φ ⊗ₜ Ψ) (PiTensorProduct.tprod ℂ w) =
      Φ (PiTensorProduct.tprod ℂ fun i =>
          moduleCast D (pointWeight_splitIndex_inl hl₁ v i) (w (splitIndex S T v (.inl i)))) *
        Ψ (PiTensorProduct.tprod ℂ fun i =>
          moduleCast D (pointWeight_splitIndex_inr hl₂ v i) (w (splitIndex S T v (.inr i)))) := by
  simp only [productForm, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe]
  rw [splitTensor_tprod, TensorProduct.dualDistrib_apply]

/-- The splitting turns an operator at one point of the first summand into that operator. -/
theorem splitTensor_update_inl [DecidableEq (PointIndex S m₁)]
    [DecidableEq (PointIndex (S.union T) n)] (F : ∀ w : D.Label, Module.End ℂ (D.module w))
    (i : PointIndex S m₁) (x : StateSpace D l n) :
    splitTensor D hl₁ hl₂ v (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (splitIndex S T v (.inl i)) (F _)) x) =
      LinearMap.rTensor _ (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _)))
        (splitTensor D hl₁ hl₂ v x) := by
  refine LinearMap.congr_fun (f := (splitTensor D hl₁ hl₂ v).toLinearMap ∘ₗ _)
    (g := LinearMap.rTensor _ _ ∘ₗ (splitTensor D hl₁ hl₂ v).toLinearMap) ?_ x
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, splitTensor_tprod, LinearMap.rTensor_tmul]
  refine congrArg₂ (fun a b => PiTensorProduct.tprod ℂ a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)
    (funext fun k => ?_) (funext fun k => ?_)
  · rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]
      exact moduleCast_natural F _ _
    · simp [hk]
  · simp

/-- The splitting turns an operator at one point of the second summand into that operator. -/
theorem splitTensor_update_inr [DecidableEq (PointIndex T m₂)]
    [DecidableEq (PointIndex (S.union T) n)] (F : ∀ w : D.Label, Module.End ℂ (D.module w))
    (i : PointIndex T m₂) (x : StateSpace D l n) :
    splitTensor D hl₁ hl₂ v (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (splitIndex S T v (.inr i)) (F _)) x) =
      LinearMap.lTensor _ (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _)))
        (splitTensor D hl₁ hl₂ v x) := by
  refine LinearMap.congr_fun (f := (splitTensor D hl₁ hl₂ v).toLinearMap ∘ₗ _)
    (g := LinearMap.lTensor _ _ ∘ₗ (splitTensor D hl₁ hl₂ v).toLinearMap) ?_ x
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, splitTensor_tprod, LinearMap.lTensor_tmul]
  refine congrArg₂ (fun a b => PiTensorProduct.tprod ℂ a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ b)
    (funext fun k => ?_) (funext fun k => ?_)
  · simp
  · rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]
      exact moduleCast_natural F _ _
    · simp [hk]

/-- **The operators of the connection split** into those of the two summands. -/
theorem splitTensor_connectionOperator (ℓ σ : PointIndex (S.union T) n → LaurentSeries ℂ)
    (x : StateSpace D l n) :
    splitTensor D hl₁ hl₂ v (connectionOperator D l ℓ σ x) =
      (LinearMap.rTensor (StateSpace D l₂ m₂) (connectionOperator D l₁
          (fun i => ℓ (i.map (MarkedSurface.sumInl S T) (leftEmb v)))
          (fun i => σ (i.map (MarkedSurface.sumInl S T) (leftEmb v)))) +
        LinearMap.lTensor (StateSpace D l₁ m₁) (connectionOperator D l₂
          (fun i => ℓ (i.map (MarkedSurface.sumInr S T) (rightEmb v)))
          (fun i => σ (i.map (MarkedSurface.sumInr S T) (rightEmb v)))))
        (splitTensor D hl₁ hl₂ v x) := by
  let := Classical.decEq (PointIndex S m₁)
  let := Classical.decEq (PointIndex T m₂)
  let := Classical.decEq (PointIndex (S.union T) n)
  have hsum : ∑ i, (σ i * ℓ i).coeff (-1) =
      (∑ i, (σ (splitIndex S T v (.inl i)) * ℓ (splitIndex S T v (.inl i))).coeff (-1)) +
        ∑ i, (σ (splitIndex S T v (.inr i)) * ℓ (splitIndex S T v (.inr i))).coeff (-1) := by
    rw [← (splitIndex S T v).sum_comp fun i => (σ i * ℓ i).coeff (-1), Fintype.sum_sum_type]
  have hop : splitTensor D hl₁ hl₂ v (motionOperator D l ℓ x) =
      LinearMap.rTensor (StateSpace D l₂ m₂)
          (motionOperator D l₁ fun i => ℓ (splitIndex S T v (.inl i)))
          (splitTensor D hl₁ hl₂ v x) +
        LinearMap.lTensor (StateSpace D l₁ m₁)
          (motionOperator D l₂ fun i => ℓ (splitIndex S T v (.inr i)))
          (splitTensor D hl₁ hl₂ v x) := by
    have e₁ := fun i => splitTensor_update_inl D hl₁ hl₂ v
      (fun w => fieldOperator D w (ℓ (splitIndex S T v (.inl i)))) i x
    have e₂ := fun i => splitTensor_update_inr D hl₁ hl₂ v
      (fun w => fieldOperator D w (ℓ (splitIndex S T v (.inr i)))) i x
    simp only [motionOperator, LinearMap.sum_apply, map_sum]
    rw [← (splitIndex S T v).sum_comp, Fintype.sum_sum_type]
    simp only [← LinearMap.coe_rTensorHom, ← LinearMap.coe_lTensorHom, map_sum,
      LinearMap.sum_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => e₁ i)
      (Finset.sum_congr rfl fun i _ => e₂ i)
  simp only [← splitIndex_inl, ← splitIndex_inr]
  simp only [connectionOperator, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.rTensor_smul,
    LinearMap.lTensor_smul, LinearMap.rTensor_id, LinearMap.lTensor_id, hsum, hop, mul_add,
    add_smul]
  abel

variable {D}

/-- **Products respect propagation of vacua.** -/
theorem IsPropagation.productForm {n' m₁' m₂' : ℕ} {v' : Fin m₁' ⊕ Fin m₂' ≃ Fin n'}
    {j : Fin n ↪ Fin n'} {j₁ : Fin m₁ ↪ Fin m₁'} {j₂ : Fin m₂ ↪ Fin m₂'}
    (hj₁ : ∀ k, v' (.inl (j₁ k)) = j (v (.inl k))) (hj₂ : ∀ k, v' (.inr (j₂ k)) = j (v (.inr k)))
    {Φ : Module.Dual ℂ (StateSpace D l₁ m₁)} {Φ' : Module.Dual ℂ (StateSpace D l₁ m₁')}
    {Ψ : Module.Dual ℂ (StateSpace D l₂ m₂)} {Ψ' : Module.Dual ℂ (StateSpace D l₂ m₂')}
    (hΦ : IsPropagation D j₁ l₁ Φ Φ') (hΨ : IsPropagation D j₂ l₂ Ψ Ψ') :
    IsPropagation D j l (LevelVacua.productForm D hl₁ hl₂ v (Φ ⊗ₜ Ψ))
      (LevelVacua.productForm D hl₁ hl₂ v' (Φ' ⊗ₜ Ψ')) := by
  intro w w' hp hk hnew
  rw [productForm_tprod, productForm_tprod]
  refine congrArg₂ (· * ·) (hΦ _ _ (fun p => ?_) (fun k => ?_) fun k hk' => ?_)
    (hΨ _ _ (fun p => ?_) (fun k => ?_) fun k hk' => ?_)
  · exact congrArg (moduleCast D (hl₁ p)) (hp (MarkedSurface.sumInl S T p))
  · show w' (.inr (v' (.inl (j₁ k)))) = w (.inr (v (.inl k)))
    rw [hj₁ k]
    exact hk _
  · refine hnew (v' (.inl k)) ?_
    rintro ⟨i, hi⟩
    obtain ⟨i | i, rfl⟩ := v.surjective i
    · exact hk' ⟨i, Sum.inl_injective (v'.injective ((hj₁ i).trans hi))⟩
    · exact Sum.inr_ne_inl (v'.injective ((hj₂ i).trans hi))
  · exact congrArg (moduleCast D (hl₂ p)) (hp (MarkedSurface.sumInr S T p))
  · show w' (.inr (v' (.inr (j₂ k)))) = w (.inr (v (.inr k)))
    rw [hj₂ k]
    exact hk _
  · refine hnew (v' (.inr k)) ?_
    rintro ⟨i, hi⟩
    obtain ⟨i | i, rfl⟩ := v.surjective i
    · exact Sum.inl_ne_inr (v'.injective ((hj₁ i).trans hi))
    · exact hk' ⟨i, Sum.inr_injective (v'.injective ((hj₂ i).trans hi))⟩

end LevelVacua

end
