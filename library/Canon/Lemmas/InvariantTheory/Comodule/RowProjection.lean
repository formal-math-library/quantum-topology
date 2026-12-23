import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.InvariantTheory.Comodule.Basic

/-!
# The projection to the rows for a comatrix

For a linearly reductive group the rows of elements of a comodule that transform by a comatrix are
the image of a projection, given by the integral.

## Main definitions and results

* `HopfAlgebra.rowCoefficient`: the coefficients of the projection.
* `HopfAlgebra.exists_rowProjection`: the projection.
-/

noncomputable section

open TensorProduct Coalgebra

namespace HopfAlgebra

variable {k H M : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]

/-- The coefficients of the projection to the rows for a comatrix. -/
def rowCoefficient (μ : H →ₗ[k] k) {n : ℕ} (c : Fin n → Fin n → H) (i j : Fin n) : H →ₗ[k] k :=
  μ ∘ₗ LinearMap.mulLeft k (antipode k (c i j))

variable {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

include hμ hc

/-- The contraction of the comultiplication with a coefficient of the projection. -/
theorem rid_lTensor_rowCoefficient (i j : Fin n) (h : H) :
    TensorProduct.rid k H ((rowCoefficient μ c i j).lTensor H (comul h)) =
      ∑ m, rowCoefficient μ c i m h • c m j := by
  let R (l : Fin n) : H := TensorProduct.rid k H ((rowCoefficient μ c i l).lTensor H (comul h))
  have h₁ (a b : H) (y : H ⊗[k] H) : TensorProduct.rid k H (μ.lTensor H ((a ⊗ₜ b) * y)) =
      a * TensorProduct.rid k H ((μ ∘ₗ LinearMap.mulLeft k b).lTensor H y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
  have h₂ (m : Fin n) : ∑ l, antipode k (c l m) * R l = rowCoefficient μ c i m h • (1 : H) := by
    refine Eq.trans ?_ (hμ.contract (antipode k (c i m) * h))
    rw [Bialgebra.comul_mul, Hopf.comul_antipode_eq_sum _ _ _ (hc.1 i m), Finset.sum_mul, map_sum,
      map_sum]
    exact Finset.sum_congr rfl fun l _ => (h₁ _ _ _).symm
  have h₃ (m : Fin n) : rowCoefficient μ c i m h • c m j =
      ∑ l, (antipode k (c l m) * c m j) * R l := by
    rw [← one_mul (c m j), ← smul_mul_assoc, ← h₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h₃]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hc.sum_antipode_mul]
  simp [R]

/-- **The projection to the rows for a comatrix** of a linearly reductive group. -/
theorem exists_rowProjection (ρ : RightComodule k H M) :
    ∃ π : (Fin n → M) →ₗ[k] (Fin n → M), (∀ z j, π z j =
        ∑ i, TensorProduct.rid k M ((rowCoefficient μ c i j).lTensor M (ρ.coact (z i)))) ∧
      (∀ z j, ρ.coact (π z j) = ∑ i, π z i ⊗ₜ c i j) ∧
        ∀ z, (∀ j, ρ.coact (z j) = ∑ i, z i ⊗ₜ c i j) → π z = z := by
  let φ := rowCoefficient μ c
  let π : (Fin n → M) →ₗ[k] (Fin n → M) := LinearMap.pi fun j => ∑ i,
    (TensorProduct.rid k M).toLinearMap ∘ₗ (φ i j).lTensor M ∘ₗ ρ.coact ∘ₗ LinearMap.proj i
  have hπ (z j) : π z j = ∑ i, TensorProduct.rid k M ((φ i j).lTensor M (ρ.coact (z i))) := by
    simp [π]
  refine ⟨π, hπ, fun z j => ?_, fun z hz => funext fun j => ?_⟩
  · have h₁ (i : Fin n) (y : M ⊗[k] H) :
        ((TensorProduct.rid k H).toLinearMap ∘ₗ (φ i j).lTensor H).lTensor M
          ((comul (R := k) (A := H)).lTensor M y) =
            ∑ m, TensorProduct.rid k M ((φ i m).lTensor M y) ⊗ₜ c m j := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        refine (congrArg (x ⊗ₜ[k] ·) (rid_lTensor_rowCoefficient hμ hc i j h)).trans ?_
        rw [tmul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp [φ, smul_tmul']
      | add x y hx hy => simp only [map_add, hx, hy, add_tmul, Finset.sum_add_distrib]
    have h₂ (i : Fin n) : ρ.coact (TensorProduct.rid k M ((φ i j).lTensor M (ρ.coact (z i)))) =
        ∑ m, TensorProduct.rid k M ((φ i m).lTensor M (ρ.coact (z i))) ⊗ₜ c m j := by
      rw [← RightComodule.rid_lTensor_rTensor, RightComodule.rid_lTensor_tensor,
        ρ.assoc_rTensor_coact]
      exact h₁ i _
    simp_rw [hπ, map_sum, h₂, sum_tmul]
    exact Finset.sum_comm
  · have h₁ (i : Fin n) : TensorProduct.rid k M ((φ i j).lTensor M (ρ.coact (z i))) =
        ∑ l, μ (c l i * antipode k (c i j)) • z l := by
      simp [hz, φ, rowCoefficient, mul_comm]
    simp_rw [hπ, h₁]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← map_sum, hc.sum_mul_antipode]
    simp [apply_ite μ, hμ.map_one]

end HopfAlgebra

end
