/-
The product of the Drinfeld double is determined by the two subalgebras and the R-matrix.
-/
import Canon.Lemmas.Hopf.DoubleDistinguished

/-!
# Uniqueness of the product of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field. An associative product on `H* ⊗ H` that
extends the products of `H*` and of `H`, with `(f ⊗ 1) (ε ⊗ a) = f ⊗ a`, is determined by the
products `(ε ⊗ a) (f ⊗ 1)`. If `R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` satisfies `R Δ(x) = Δᵒᵖ(x) R` for the
elements `x = ε ⊗ a`, then `∑ (ε ⊗ a₁) (f (a₂ ·) ⊗ 1) = ∑ f (· a₁) ⊗ a₂` for all `a` and `f`, and
this determines `(ε ⊗ a) (f ⊗ 1)`, because `∑ a₁ ⊗ S⁻¹(a₃) a₂ = a ⊗ 1`.

## Main results

* `FurtherTheorems.DrinfeldDouble.eq_mul_of_intertwines`: such a product is that of the double.
-/

open TensorProduct Coalgebra

namespace FurtherTheorems.DrinfeldDouble

open Hopf Hopf.DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- `∑ S⁻¹(a₂) a₁ = ε(a) 1`, for the inverse of the antipode. -/
theorem mul_antipodeInv_comm_comul (a : H) :
    LinearMap.mul' k H ((antipodeInv k H).rTensor H (TensorProduct.comm k H H (comul a))) =
      counit (R := k) a • (1 : H) := by
  have h : ∀ t : H ⊗[k] H, HopfAlgebra.antipode k
      (LinearMap.mul' k H ((antipodeInv k H).rTensor H (TensorProduct.comm k H H t))) =
        LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [HopfAlgebra.antipode_mul_antidistrib, antipode_antipodeInv]
  apply (antipode_bijective k H).1
  rw [h, HopfAlgebra.mul_antipode_rTensor_comul_apply, map_smul, HopfAlgebra.antipode_one,
    Algebra.algebraMap_eq_smul_one]

/-- The map `y ↦ f (y ·)` from `H` to its linear forms. -/
noncomputable def leftForms (f : Dual k H) : H →ₗ[k] Dual k H where
  toFun y := Hopf.translate k y 1 f
  map_add' y z := Dual.ext fun x => by simp [add_mul]
  map_smul' c y := Dual.ext fun x => by simp

omit [FiniteDimensional k H] in
theorem leftForms_apply (f : Dual k H) (y x : H) : leftForms f y x = f (y * x) := by
  simp [leftForms]

/-- The map `x ↦ f (· x)` from `H` to its linear forms. -/
noncomputable def rightForms (f : Dual k H) : H →ₗ[k] Dual k H where
  toFun x := Hopf.translate k 1 x f
  map_add' y z := Dual.ext fun x => by simp [mul_add]
  map_smul' c y := Dual.ext fun x => by simp

omit [FiniteDimensional k H] in
theorem rightForms_apply (f : Dual k H) (x y : H) : rightForms f x y = f (y * x) := by
  simp [rightForms]

/-- A bilinear map `D` on `H` and its linear forms is determined by the sums `∑ D(a₁, f (a₂ ·))`,
because `∑ a₁ ⊗ S⁻¹(a₃) a₂ = a ⊗ 1`. -/
theorem eq_of_lift_compl₂_leftForms {N : Type*} [AddCommGroup N] [Module k N]
    (D D' : H →ₗ[k] Dual k H →ₗ[k] N)
    (hD : ∀ (a : H) (f : Dual k H), TensorProduct.lift (D.compl₂ (leftForms f)) (comul a) =
      TensorProduct.lift (D'.compl₂ (leftForms f)) (comul a)) :
    D = D' := by
  let M : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipodeInv k H).rTensor H ∘ₗ
    (TensorProduct.comm k H H).toLinearMap
  let B (E : H →ₗ[k] Dual k H →ₗ[k] N) (f : Dual k H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] N :=
    TensorProduct.lift (E.compl₂ (leftForms f ∘ₗ M))
  have h1 : ∀ E f (t : H ⊗[k] H), B E f (comul.lTensor H t) =
      E (TensorProduct.rid k H ((counit (R := k)).lTensor H t)) f := by
    intro E f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      have h : leftForms f (M (comul y)) = counit (R := k) y • f := by
        refine Dual.ext fun z => ?_
        rw [show M (comul y) = counit (R := k) y • (1 : H) from mul_antipodeInv_comm_comul y,
          map_smul, Dual.smul_apply, Dual.smul_apply, leftForms_apply, one_mul]
      simp only [B, LinearMap.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        LinearMap.comp_apply, h, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply]
  have h2 : ∀ E f (t : H ⊗[k] H) (z : H), B E f (TensorProduct.assoc k H H H (t ⊗ₜ[k] z)) =
      TensorProduct.lift (E.compl₂ (leftForms (leftForms f (antipodeInv k H z)))) t := by
    intro E f t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x y =>
      have h : leftForms f (antipodeInv k H z * y) =
          leftForms (leftForms f (antipodeInv k H z)) y :=
        Dual.ext fun w => by simp only [leftForms_apply, mul_assoc]
      simpa [B, M] using congrArg (E x) h
  have h3 : ∀ f (t : H ⊗[k] H), B D f (TensorProduct.assoc k H H H (comul.rTensor H t)) =
      B D' f (TensorProduct.assoc k H H H (comul.rTensor H t)) := by
    intro f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [LinearMap.rTensor_tmul, h2, h2, hD]
  have h4 : ∀ E f a, B E f (TensorProduct.assoc k H H H (comul.rTensor H (comul a))) = E a f := by
    intro E f a
    rw [Coalgebra.coassoc_apply, h1, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul,
      one_smul]
  refine LinearMap.ext fun a => LinearMap.ext fun f => ?_
  rw [← h4, h3, h4]

variable {m : Carrier k H →ₗ[k] Carrier k H →ₗ[k] Carrier k H}

omit [FiniteDimensional k H] in
/-- A product on `H* ⊗ H` that is associative, extends those of `H*` and `H` and has
`(f ⊗ 1) (ε ⊗ a) = f ⊗ a` is determined by the products `(ε ⊗ a) (g ⊗ 1)`. -/
theorem mul_tmul_tmul (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hl : ∀ f g : Dual k H, m (inl k H f) (inl k H g) = inl k H (f * g))
    (hr : ∀ a b : H, m (inr k H a) (inr k H b) = inr k H (a * b))
    (hlr : ∀ (f : Dual k H) (a : H), m (inl k H f) (inr k H a) = (f ⊗ₜ[k] a : Dual k H ⊗[k] H))
    (f g : Dual k H) (a b : H) :
    m (f ⊗ₜ[k] a : Dual k H ⊗[k] H) (g ⊗ₜ[k] b : Dual k H ⊗[k] H) =
      TensorProduct.map (LinearMap.mulLeft k f) (LinearMap.mulRight k b)
        (m (inr k H a) (inl k H g)) := by
  have h : m (inl k H f) ∘ₗ m.flip (inr k H b) =
      TensorProduct.map (LinearMap.mulLeft k f) (LinearMap.mulRight k b) := by
    refine TensorProduct.ext' fun g a => ?_
    change m (inl k H f) (m (g ⊗ₜ[k] a : Dual k H ⊗[k] H) (inr k H b)) =
      ((f * g) ⊗ₜ[k] (a * b) : Dual k H ⊗[k] H)
    rw [← hlr, hm, hr, ← hm, hl, hlr]
  rw [← hlr, ← hlr, hm, ← hm (inr k H a)]
  exact congr($h (m (inr k H a) (inl k H g)))

omit [FiniteDimensional k H] in
/-- A linear map on the linear forms is determined by its values on the coordinate forms. -/
theorem sum_apply_smul_map_coord {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module k N]
    (b : Module.Basis ι k H) (L : Dual k H →ₗ[k] N) (g : Dual k H) :
    ∑ i, g (b i) • L ((Dual.linearEquiv k H).symm (b.coord i)) = L g := by
  have h : ∑ i, g (b i) • (Dual.linearEquiv k H).symm (b.coord i) = g := by
    apply (Dual.linearEquiv k H).injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact b.sum_dual_apply_smul_coord _
  conv_rhs => rw [← h]
  simp only [map_sum, map_smul]

/-- If the R-matrix of the double intertwines the coproduct of `ε ⊗ a` with its opposite for such a
product, then `∑ (ε ⊗ a₁) (f (a₂ ·) ⊗ 1) = ∑ f (· a₁) ⊗ a₂`. -/
theorem lift_leftForms_comul (hr : ∀ a b : H, m (inr k H a) (inr k H b) = inr k H (a * b))
    (hlr : ∀ (f : Dual k H) (a : H), m (inl k H f) (inr k H a) = (f ⊗ₜ[k] a : Dual k H ⊗[k] H))
    {a : H} (hR : TensorProduct.map₂ m m (rMatrix k H) (comul k H (inr k H a)) =
      TensorProduct.map₂ m m (TensorProduct.comm k _ _ (comul k H (inr k H a))) (rMatrix k H))
    (f : Dual k H) :
    TensorProduct.lift ((m ∘ₗ inr k H).compl₂ (inl k H) |>.compl₂ (leftForms f))
        (comul a) =
      (TensorProduct.map (rightForms f) LinearMap.id (comul a) : Dual k H ⊗[k] H) := by
  let b := Module.finBasis k H
  let P : Carrier k H →ₗ[k] H := projRight k H
  have hP : ∀ x : H, P (inr k H x) = x := projRight_inr k H
  let Ψ : Carrier k H ⊗[k] Carrier k H →ₗ[k] Carrier k H :=
    (TensorProduct.lid k (Carrier k H)).toLinearMap ∘ₗ
      (Dual.linearEquiv k H f ∘ₗ P).rTensor (Carrier k H)
  have hΨ : ∀ (x : H) (z : Carrier k H), Ψ (inr k H x ⊗ₜ[k] z) = f x • z := by
    intro x z
    simp only [Ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, hP, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, Dual.linearEquiv_apply]
  have h1 : ∀ t : H ⊗[k] H,
      Ψ (TensorProduct.map₂ m m (rMatrix k H) (TensorProduct.map (inr k H) (inr k H) t)) =
        (TensorProduct.map (rightForms f) LinearMap.id t : Dual k H ⊗[k] H) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]; rfl
    | tmul x y =>
      rw [rMatrix_eq_sum k H b]
      simp only [map_sum, LinearMap.sum_apply, TensorProduct.map_tmul,
        TensorProduct.map₂_apply_tmul, hr, hΨ, ← rightForms_apply]
      exact (sum_apply_smul_map_coord b (m.flip (inr k H y) ∘ₗ inl k H) _).trans (hlr _ y)
  have h2 : ∀ t : H ⊗[k] H,
      Ψ (TensorProduct.map₂ m m (TensorProduct.comm k _ _
        (TensorProduct.map (inr k H) (inr k H) t)) (rMatrix k H)) =
        TensorProduct.lift ((m ∘ₗ inr k H).compl₂ (inl k H) |>.compl₂ (leftForms f)) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      rw [rMatrix_eq_sum k H b]
      simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul,
        TensorProduct.map₂_apply_tmul, hr, hΨ, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        LinearMap.comp_apply, ← leftForms_apply]
      exact sum_apply_smul_map_coord b (m (inr k H x) ∘ₗ inl k H) _
  rw [comul_inr] at hR
  rw [← h1, ← h2, hR]

/-- **The product of the Drinfeld double is unique**: an associative product on `H* ⊗ H` that
extends the products of `H*` and `H`, has `(f ⊗ 1) (ε ⊗ a) = f ⊗ a`, and for which the R-matrix
`R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` satisfies `R Δ(ε ⊗ a) = Δᵒᵖ(ε ⊗ a) R` for all `a`, is the product of
the double. -/
theorem eq_mul_of_intertwines (hm : ∀ x y z, m (m x y) z = m x (m y z))
    (hl : ∀ f g : Dual k H, m (inl k H f) (inl k H g) = inl k H (f * g))
    (hr : ∀ a b : H, m (inr k H a) (inr k H b) = inr k H (a * b))
    (hlr : ∀ (f : Dual k H) (a : H), m (inl k H f) (inr k H a) = (f ⊗ₜ[k] a : Dual k H ⊗[k] H))
    (hR : ∀ a : H, TensorProduct.map₂ m m (rMatrix k H) (comul k H (inr k H a)) =
      TensorProduct.map₂ m m (TensorProduct.comm k _ _ (comul k H (inr k H a))) (rMatrix k H)) :
    m = mul k H := by
  have hRmul : ∀ a : H,
      TensorProduct.map₂ (mul k H) (mul k H) (rMatrix k H) (comul k H (inr k H a)) =
        TensorProduct.map₂ (mul k H) (mul k H)
          (TensorProduct.comm k _ _ (comul k H (inr k H a))) (rMatrix k H) := by
    intro a
    rw [← tmul_mul_eq_map₂, ← tmul_mul_eq_map₂]
    exact rMatrix_mul_comul_inr k H a
  have h := eq_of_lift_compl₂_leftForms ((m ∘ₗ inr k H).compl₂ (inl k H))
    ((mul k H ∘ₗ inr k H).compl₂ (inl k H)) fun a f => by
      rw [lift_leftForms_comul hr hlr (hR a) f, lift_leftForms_comul (inr_mul_inr k H)
        (inl_mul_inr k H) (hRmul a) f]
  refine TensorProduct.ext' fun f a => TensorProduct.ext' fun g b => ?_
  refine (mul_tmul_tmul hm hl hr hlr f g a b).trans (Eq.trans ?_ (mul_tmul_tmul (mul_mul k H)
    (inl_mul_inl k H) (inr_mul_inr k H) (inl_mul_inr k H) f g a b).symm)
  rw [show m (inr k H a) (inl k H g) = mul k H (inr k H a) (inl k H g) from congr($h a g)]

end FurtherTheorems.DrinfeldDouble
