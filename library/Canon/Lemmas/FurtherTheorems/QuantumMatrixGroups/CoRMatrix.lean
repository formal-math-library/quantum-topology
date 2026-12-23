import Canon.Lemmas.Hopf.FRT.Coquasitriangular
import Canon.Lemmas.QuantumMatrix.RForm
import Canon.RingTheory.Bialgebra.Coquasitriangular

/-!
# The coquasitriangular form of `O_q(SL_n)`

For a scalar `c` with `c ^ n * q = 1` the r-form of the quantized coordinate ring of `SL_n` is a
coquasitriangular form, and it is the only one with its values on the generators. Its inverse for
the convolution product has the entries of the inverse matrix, those for `q⁻¹` and `c⁻¹`, as values.

## Main results

* `FurtherTheorems.QuantumMatrixGroups.convMul_comp_antipode`: on a Hopf algebra a form that is
  multiplicative in its first argument is invertible for the convolution, with inverse `r (S x) y`.
* `FurtherTheorems.QuantumMatrixGroups.isCoquasitriangular_coRForm`: the form `coRForm` of `O_q(SL_n)`
  is coquasitriangular; its values on the generators are those of `coRForm_x`.
* `FurtherTheorems.QuantumMatrixGroups.eq_of_apply_x`: uniqueness.
* `FurtherTheorems.QuantumMatrixGroups.apply_x_of_convMul_eq_one`: the values of the inverse.
* `FurtherTheorems.QuantumMatrixGroups.existsUnique_isCoquasitriangular`: the form and its inverse.
-/

open scoped TensorProduct

open Coalgebra WithConv HopfAlgebra

universe u v

namespace FurtherTheorems.QuantumMatrixGroups

section Hopf

variable {k : Type u} [CommRing k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- On a Hopf algebra, a bilinear form `r` with `r 1 y = ε y` and `r (x x') y = ∑ r x y₁ * r x' y₂`
is invertible for the convolution product, and its inverse is `r (S x) y`. -/
theorem convMul_comp_antipode {r : H →ₗ[k] H →ₗ[k] k} (one_left : ∀ y, r 1 y = counit y)
    (mul_left : ∀ x x' y,
      r (x * x') y = LinearMap.mul' k k (TensorProduct.map (r x) (r x') (comul y))) :
    toConv (TensorProduct.lift r) * toConv (TensorProduct.lift (r ∘ₗ antipode k)) = 1 ∧
      toConv (TensorProduct.lift (r ∘ₗ antipode k)) * toConv (TensorProduct.lift r) = 1 := by
  have key : ∀ (F G : H →ₗ[k] H) (x y : H),
      (toConv (TensorProduct.lift (r ∘ₗ F)) * toConv (TensorProduct.lift (r ∘ₗ G))) (x ⊗ₜ[k] y) =
        r (LinearMap.mul' k H (TensorProduct.map F G (comul x))) y := by
    intro F G x y
    let Rx := ℛ k x
    let Ry := ℛ k y
    rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, ← Rx.eq, ← Ry.eq]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply, mul_left, LinearMap.sum_apply, ← Ry.eq]
    exact Finset.sum_comm
  have one : ∀ x y : H, (1 : WithConv (H ⊗[k] H →ₗ[k] k)) (x ⊗ₜ[k] y) = counit x * counit y :=
    fun x y => by simp [LinearMap.convOne_apply, TensorProduct.counit_tmul, mul_comm]
  constructor
  · refine WithConv.ofConv_injective (TensorProduct.ext' fun x y => ?_)
    refine (key LinearMap.id (antipode k) x y).trans ((?_ : _ = _).trans (one x y).symm)
    rw [← LinearMap.lTensor_def, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, LinearMap.smul_apply, one_left, smul_eq_mul]
  · refine WithConv.ofConv_injective (TensorProduct.ext' fun x y => ?_)
    refine (key (antipode k) LinearMap.id x y).trans ((?_ : _ = _).trans (one x y).symm)
    rw [← LinearMap.rTensor_def, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, LinearMap.smul_apply, one_left, smul_eq_mul]

end Hopf

section Form

open QuantumGroup QuantumGroup.OqSL FDComod

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ} {c : k} (hc : c ^ n * (q : k) = 1)

/-- The coquasitriangular form of `O_q(SL_n)` for a scalar `c` with `c ^ n * q = 1`. -/
noncomputable def coRForm : (OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k :=
  (rForm hc).form.flip

/-- The form in terms of the r-form, whose second argument comes first. -/
theorem coRForm_apply (a b : (OqSL k q n).1) : coRForm hc a b = (rForm hc).form b a := rfl

/-- The values of the form on the generators. -/
theorem coRForm_x (i j m l : Fin n) : coRForm hc (x i j) (x m l) = rMat q c i j m l := by
  rw [coRForm_apply, rForm_form_x, rCoeff_apply, rRep_x]

/-- The value of the form with `1` on the left is the counit. -/
theorem coRForm_one_left (b : (OqSL k q n).1) : coRForm hc 1 b = counit b :=
  (rForm hc).form_apply_one b

/-- The value of the form on a product on the left. -/
theorem coRForm_mul_left (a a' b : (OqSL k q n).1) : coRForm hc (a * a') b =
    LinearMap.mul' k k (TensorProduct.map (coRForm hc a) (coRForm hc a') (comul b)) :=
  (rForm hc).apply_mul a a' b

/-- The value of the form on a product on the right. -/
theorem coRForm_mul_right (a b b' : (OqSL k q n).1) : coRForm hc a (b' * b) =
    LinearMap.mul' k k (TensorProduct.map ((coRForm hc).flip b) ((coRForm hc).flip b')
      (comul a)) := by
  change (rForm hc).form (b' * b) a = _
  rw [RForm.form_eq, map_mul, MulOpposite.unop_mul]
  exact LinearMap.convMul_apply _ _ _

/-- The form of `O_q(SL_n)` is coquasitriangular. -/
theorem isCoquasitriangular_coRForm : IsCoquasitriangular (coRForm hc) where
  isUnit := by
    obtain ⟨h, h'⟩ := convMul_comp_antipode (coRForm_one_left hc) (coRForm_mul_left hc)
    exact ⟨⟨_, _, h, h'⟩, rfl⟩
  apply_mul_right h g l := coRForm_mul_right hc h g l
  apply_mul_left := coRForm_mul_left hc
  comm a b := by
    have h := (rForm hc).exchange a b
    let Ra := ℛ k a
    let Rb := ℛ k b
    have hL : ∀ φ : (OqSL k q n).1 →ₗ[k] k,
        hitL a φ = ∑ i ∈ Ra.index, φ (Ra.right i) • Ra.left i := fun φ => by
      rw [hitL_apply, ← Ra.eq]
      simp
    have hR : ∀ φ : (OqSL k q n).1 →ₗ[k] k,
        hitR a φ = ∑ i ∈ Ra.index, φ (Ra.left i) • Ra.right i := fun φ => by
      rw [hitR_apply, ← Ra.eq]
      simp
    rw [← Ra.eq, ← Rb.eq]
    rw [← Rb.eq] at h
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, hL, hR,
      LinearMap.id_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc] at h
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      TensorProduct.lid_tmul, TensorProduct.rid_tmul, TensorProduct.lift.tmul]
    exact h.symm

/-- A coquasitriangular form of `O_q(SL_n)` is determined by its values on the generators. -/
theorem eq_of_apply_x {r r' : (OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k}
    (hr : IsCoquasitriangular r) (hr' : IsCoquasitriangular r')
    (h : ∀ i j m l, r (x i j) (x m l) = r' (x i j) (x m l)) : r = r' :=
  (Bialgebra.IsPairing.of_isUnit hr.isUnit hr.apply_mul_right hr.apply_mul_left).ext
    (Bialgebra.IsPairing.of_isUnit hr'.isUnit hr'.apply_mul_right hr'.apply_mul_left)
    (T := Matrix.of fun i j => x i j) ⟨coalgebra_comul_x, coalgebra_counit_x⟩ adjoin_range_x h

/-- The matrices of coefficients for `q` and `c` and for their inverses are inverse to each
other. -/
theorem sum_rMat_mul_rMat (hc0 : c ≠ 0) (i j m l : Fin n) :
    ∑ p, ∑ s, rMat q c i p m s * rMat q⁻¹ c⁻¹ p j s l = if i = j ∧ m = l then 1 else 0 := by
  have h : ∀ F : Fin n → Fin n → k, ∑ p, ∑ s, rMat q c i p m s * F p s =
      c * (if m = i then (q : k) else 1) * F i m +
        if i < m then c * ((q : k) - ↑q⁻¹) * F m i else 0 := by
    intro F
    simp only [rMat_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h, rMat_apply, rMat_apply]
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  rw [inv_inv]
  generalize (q : k) = t at *
  generalize ((q⁻¹ : kˣ) : k) = t' at *
  generalize c⁻¹ = c' at *
  clear h
  split_ifs <;> grind

/-- The convolution product of two forms on a pair of generators. -/
theorem convMul_apply_x (f g : (OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k) (i j m l : Fin n) :
    (toConv (TensorProduct.lift f) * toConv (TensorProduct.lift g)) (x i j ⊗ₜ[k] x m l) =
      ∑ p, ∑ s, f (x i p) (x m s) * g (x p j) (x s l) := by
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, coalgebra_comul_x, coalgebra_comul_x]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_comm

/-- The values on the generators of an inverse of the form for the convolution product. -/
theorem apply_x_of_convMul_eq_one {r : (OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k}
    (hr : toConv (TensorProduct.lift r) * toConv (TensorProduct.lift (coRForm hc)) = 1)
    (i j m l : Fin n) : r (x i j) (x m l) = rMat q⁻¹ c⁻¹ i j m l := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, zero_pow i.pos.ne', zero_mul] at hc
    exact zero_ne_one hc
  let A : Matrix (Fin n × Fin n) (Fin n × Fin n) k := fun a b => r (x a.1 b.1) (x a.2 b.2)
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) k := fun a b => rMat q c a.1 b.1 a.2 b.2
  let M' : Matrix (Fin n × Fin n) (Fin n × Fin n) k := fun a b => rMat q⁻¹ c⁻¹ a.1 b.1 a.2 b.2
  have hAM : A * M = 1 := Matrix.ext fun a b => by
    have h := convMul_apply_x r (coRForm hc) a.1 b.1 a.2 b.2
    simp only [hr, coRForm_x] at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ← h]
    simp [LinearMap.convOne_apply, TensorProduct.counit_tmul, coalgebra_counit_x, Prod.ext_iff,
      ite_and]
  have hMM : M * M' = 1 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simpa only [Prod.ext_iff] using sum_rMat_mul_rMat hc0 a.1 b.1 a.2 b.2
  have h : A = M' := left_inv_eq_right_inv hAM hMM
  exact congrArg (fun B => B (i, m) (j, l)) h

/-- On `O_q(SL_n)` there is exactly one coquasitriangular form, with its inverse, that has the
given values on the generators. -/
theorem existsUnique_isCoquasitriangular {c : kˣ} (hc : c ^ n = q) :
    ∃! r : ((OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k) ×
        ((OqSL k q n).1 →ₗ[k] (OqSL k q n).1 →ₗ[k] k),
      IsCoquasitriangular r.1 ∧
      toConv (TensorProduct.lift r.1) * toConv (TensorProduct.lift r.2) = 1 ∧
      toConv (TensorProduct.lift r.2) * toConv (TensorProduct.lift r.1) = 1 ∧
      ∀ i j m l, r.1 (x i j) (x m l) = rMat q ↑c⁻¹ i j m l ∧
        r.2 (x i j) (x m l) = rMat q⁻¹ ↑c i j m l := by
  have hc' : ((c⁻¹ : kˣ) : k) ^ n * (q : k) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← hc, inv_pow, inv_mul_cancel, Units.val_one]
  obtain ⟨h, h'⟩ := convMul_comp_antipode (coRForm_one_left hc') (coRForm_mul_left hc')
  refine ⟨(coRForm hc', coRForm hc' ∘ₗ antipode k), ⟨isCoquasitriangular_coRForm hc', h, h',
    fun i j m l => ⟨coRForm_x hc' i j m l, ?_⟩⟩, fun r ⟨h1, _, h2, h3⟩ => ?_⟩
  · rw [apply_x_of_convMul_eq_one hc' h', Units.val_inv_eq_inv_val, inv_inv]
  · have e : r.1 = coRForm hc' := eq_of_apply_x h1 (isCoquasitriangular_coRForm hc')
      fun i j m l => (h3 i j m l).1.trans (coRForm_x hc' i j m l).symm
    rw [e] at h2
    exact Prod.ext e (TensorProduct.lift.equiv (.id k) _ _ _ |>.injective
      (congrArg WithConv.ofConv (left_inv_eq_right_inv h2 h)))

end Form

end FurtherTheorems.QuantumMatrixGroups
