/-
The tensor product of the bar involutions of integrable highest weight modules.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.TensorRaise
import Canon.QuantumGroup.IntegrableTensor
import Canon.QuantumGroup.TensorShapovalov

/-!
# The bar involution of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

The tensor product `c` of the bar involutions of the factors
(`QuantumGroup.IntegrableModule.RootForm.piTensorBar`) exchanges the two variables of the
factor-wise q-Shapovalov form (`piTensorShapovalov_piTensorBar`), maps the integral form onto
itself (`tensorBar_mem_piTensorIntegralForm_iff`), and turns the coproducts of `F_i` and `E_i` into
their bar conjugates, with `K_i` and `K_i⁻¹` exchanged (`piTensorBar_lowerGen`,
`piTensorBar_raiseGen`).
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The tensor product `c` of the bar involutions exchanges the variables of the factor-wise
q-Shapovalov form: `⟨c x, c y⟩ = ⟨y, x⟩`. -/
theorem piTensorShapovalov_piTensorBar
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (piTensorBar C lam x) (piTensorBar C lam y) =
      Carrier.piTensorShapovalov C lam y x := by
  rw [← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_apply, piTensorShapovalovFlip_apply, piTensorBar_piTensorBar,
    piTensorPolarization_symm]

/-- The tensor product `c` of the bar involutions turns the operator `⨂ g_m` into `⨂ g'_m`, when
the bar involutions of the factors turn the `g_m` into the `g'_m`. -/
theorem piTensorBar_map
    {g g' : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))}
    (h : ∀ m x, bar C (lam m) (g m x) = g' m (bar C (lam m) x))
    (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (PiTensorProduct.map g z) =
      PiTensorProduct.map g' (piTensorBar C lam z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, PiTensorProduct.map_tprod, piTensorBar_tprod,
      piTensorBar_tprod, PiTensorProduct.map_tprod]
    congr 2
    exact funext fun m => h m (x m)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The tensor product of the bar involutions fixes the tensor product of the highest weight
vectors. -/
theorem piTensorBar_tprod_vector :
    piTensorBar C lam (⨂ₜ[RatFunc ℚ] m, vector C (lam m)) =
      ⨂ₜ[RatFunc ℚ] m, vector C (lam m) := by
  rw [piTensorBar_tprod]
  exact congrArg _ (funext fun m => bar_vector C (lam m))

/-- The tensor product of the bar involutions maps the integral form of the tensor product into
itself. -/
theorem piTensorBar_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hx : x ∈ Carrier.piTensorIntegralForm C lam) :
    piTensorBar C lam x ∈ Carrier.piTensorIntegralForm C lam := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [piTensorBar_tprod]
    exact tprod_mem_piTensorIntegralForm C lam fun m => bar_mem_integralForm C (lam m) (hy m)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [laurent_smul_eq, map_smulₛₗ]
    have h := Submodule.smul_mem (Carrier.piTensorIntegralForm C lam)
      (⟨ratFuncBar a, ratFuncBar_mem_laurentSubalgebra_int a.2⟩ : laurentSubalgebra ℤ ℚ) hx
    rwa [laurent_smul_eq] at h

/-- The bar-conjugate of `F_i` on the first `r` factors is `F_i` on these factors through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`: the sum over the factors `m` among the first `r` of the operators
that act by `F_i` on the factor `m` and by `K_i` on the factors between `m` and the `r`-th. -/
theorem piTensorBar_lowerGen (r : ℕ) (i : I)
    (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (lowerGen C lam r i z) =
      (∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
        if m' < m then 1 else if m' = m then opF C (lam m') i
        else if m'.val < r then opK C (lam m') i else 1) (piTensorBar C lam z) := by
  rw [lowerGen_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => piTensorBar_map C lam (fun m' x => ?_) z
  split_ifs
  · rfl
  · exact bar_opF C (lam m') i x
  · exact bar_opKInv C (lam m') i x
  · rfl

/-- The bar-conjugate of `E_i` on the first `r` factors is `E_i` on these factors through the
coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`: the sum over the factors `m` among the first `r` of the
operators that act by `E_i` on the factor `m` and by `K_i⁻¹` on the factors before it. -/
theorem piTensorBar_raiseGen (r : ℕ) (i : I)
    (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (raiseGen C lam r i z) =
      (∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
        if m' < m then opKInv C (lam m') i else if m' = m then opE C (lam m') i else 1)
        (piTensorBar C lam z) := by
  rw [raiseGen, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => piTensorBar_map C lam (fun m' x => ?_) z
  split_ifs
  · exact bar_opK C (lam m') i x
  · exact bar_opE C (lam m') i x
  · rfl

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The tensor product of the bar involutions of the integrable highest weight modules of the
dominant weights `λ_m` of a weight lattice: the map of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, semilinear over
`q ↦ q⁻¹`, with `⨂ x_m ↦ ⨂ bar x_m`. -/
noncomputable def tensorBar :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) →ₛₗ[ratFuncBar]
      ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m) :=
  piTensorBar C fun m => labels W (lam m)

/-- The tensor product of the bar involutions is an involution. -/
theorem tensorBar_tensorBar (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    tensorBar W lam hlam (tensorBar W lam hlam x) = x :=
  piTensorBar_piTensorBar C (fun m => labels W (lam m)) x

/-- The tensor product `c` of the bar involutions exchanges the variables of the factor-wise
q-Shapovalov form: `⟨c x, c y⟩ = ⟨y, x⟩`. -/
theorem piTensorShapovalov_tensorBar
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (tensorBar W lam hlam x) (tensorBar W lam hlam y) =
      piTensorShapovalov W lam hlam y x :=
  piTensorShapovalov_piTensorBar C (fun m => labels W (lam m)) x y

/-- The tensor product of the bar involutions maps the integral form of the tensor product into
itself. -/
theorem tensorBar_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    tensorBar W lam hlam x ∈ piTensorIntegralForm W lam hlam :=
  piTensorBar_mem_piTensorIntegralForm C (fun m => labels W (lam m)) hx

/-- A vector lies in the integral form of the tensor product exactly when its image under the
tensor product of the bar involutions does. -/
theorem tensorBar_mem_piTensorIntegralForm_iff
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)} :
    tensorBar W lam hlam x ∈ piTensorIntegralForm W lam hlam ↔
      x ∈ piTensorIntegralForm W lam hlam := by
  refine ⟨fun h => ?_, tensorBar_mem_piTensorIntegralForm W lam hlam⟩
  have h' := tensorBar_mem_piTensorIntegralForm W lam hlam h
  rwa [tensorBar_tensorBar] at h'

/-- The tensor product of the bar involutions on the integral form of the tensor product. -/
noncomputable def integralBar :
    piTensorIntegralForm W lam hlam ≃+ piTensorIntegralForm W lam hlam where
  toFun x := ⟨tensorBar W lam hlam x, tensorBar_mem_piTensorIntegralForm W lam hlam x.2⟩
  invFun x := ⟨tensorBar W lam hlam x, tensorBar_mem_piTensorIntegralForm W lam hlam x.2⟩
  left_inv x := Subtype.ext (tensorBar_tensorBar W lam hlam x)
  right_inv x := Subtype.ext (tensorBar_tensorBar W lam hlam x)
  map_add' x y := Subtype.ext (map_add (tensorBar W lam hlam) x.1 y.1)

/-- The value of the bar involution of the integral form. -/
theorem coe_integralBar (x : piTensorIntegralForm W lam hlam) :
    (integralBar W lam hlam x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      tensorBar W lam hlam x :=
  rfl

/-- If a map `f` of a module over `ℤ[T, T⁻¹]` to the tensor product takes `T ^ a` to `q`, then its
composition with the bar involution takes `T ^ b` to `q` for `b = -a`. -/
theorem tensorBar_T_smul {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    (f : M → ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) {a b : ℤ} (hab : a + b = 0)
    (h : ∀ x, f ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) = (RatFunc.X : RatFunc ℚ) • f x)
    (x : M) :
    tensorBar W lam hlam (f ((LaurentPolynomial.T b : LaurentPolynomial ℤ) • x)) =
      (RatFunc.X : RatFunc ℚ) • tensorBar W lam hlam (f x) := by
  have h1 := h ((LaurentPolynomial.T b : LaurentPolynomial ℤ) • x)
  rw [smul_smul, ← LaurentPolynomial.T_add, hab, LaurentPolynomial.T_zero, one_smul] at h1
  rw [h1, map_smulₛₗ, ratFuncBar_X, smul_inv_smul₀ RatFunc.X_ne_zero]

end FurtherNotions.TensorBar
