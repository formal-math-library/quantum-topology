/-
Convolutions on the universal enveloping superalgebra: linear maps after a convolution, products
with a homogeneous element of the Lie superalgebra, maps that factor through the linear part.
-/
import Canon.Lemmas.LieSuper.Coproduct

/-!
# More on the convolution of maps on `U(g)`

* `map_convolve_of_forall`, `algHom_convolve`, `algHom_convPow`: a linear map after a
  convolution, when it is multiplicative on the values of the two maps.
* `convolve_ι_mul`: the convolution at `y * u` for a homogeneous `y ∈ g`.
* `convolve_comp_mulLeft_eq_zero`, `convPow_comp_mulLeft_eq_zero`,
  `byDegree_comp_mulLeft_eq_zero`: maps that vanish on the left multiples of a homogeneous
  `y ∈ g` are closed under convolution, convolution powers and `byDegree`.
* `convolve_linearPart_ι_pow_mul`: for a map `φ ∘ linearPart`, which is supported in degree one,
  the convolution with `h` at `yⁿ w`, for an even `y ∈ g`.
* `convPow_linearPart_ι_mul_of_commute`: the convolution powers of `φ ∘ linearPart` at `y * u`
  for an even `y ∈ g` whose image under `φ` commutes with the image of `φ`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} {A : Type*} [Ring A] [Algebra R A]

/-- The convolution with the zero map on the right is zero. -/
theorem convolve_zero_right (f : UniversalEnveloping g →ₗ[R] A) :
    convolve g f (0 : UniversalEnveloping g →ₗ[R] A) = 0 := by
  ext u
  rw [convolve_apply, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- The convolution is homogeneous in the second map. -/
theorem convolve_smul_right (c : R) (f h : UniversalEnveloping g →ₗ[R] A) :
    convolve g f (c • h) = c • convolve g f h := by
  ext u
  rw [LinearMap.smul_apply, convolve_apply, convolve_apply, TensorProduct.map_smul_right,
    LinearMap.smul_apply, map_smul]

/-- A linear map `T` after a convolution: if `T (f a * h c) = f' a * h' c` for all `a`, `c`, then
`T` sends the convolution of `f` and `h` to the convolution of `f'` and `h'`. -/
theorem map_convolve_of_forall {A' : Type*} [Ring A'] [Algebra R A'] (T : A →ₗ[R] A')
    (f h : UniversalEnveloping g →ₗ[R] A) (f' h' : UniversalEnveloping g →ₗ[R] A')
    (hT : ∀ a c : UniversalEnveloping g, T (f a * h c) = f' a * h' c)
    (u : UniversalEnveloping g) : T (convolve g f h u) = convolve g f' h' u := by
  rw [convolve_apply, convolve_apply]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, hT]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add, map_add]

/-- An algebra map after a convolution is the convolution of the composites. -/
theorem algHom_convolve {A' : Type*} [Ring A'] [Algebra R A'] (ρ : A →ₐ[R] A')
    (f h : UniversalEnveloping g →ₗ[R] A) (u : UniversalEnveloping g) :
    ρ (convolve g f h u) = convolve g (ρ.toLinearMap ∘ₗ f) (ρ.toLinearMap ∘ₗ h) u :=
  map_convolve_of_forall ρ.toLinearMap f h _ _ (fun a c => by
    rw [AlgHom.toLinearMap_apply, map_mul]
    rfl) u

/-- An algebra map after a convolution power is the convolution power of the composite. -/
theorem algHom_convPow {A' : Type*} [Ring A'] [Algebra R A'] (ρ : A →ₐ[R] A')
    (f : UniversalEnveloping g →ₗ[R] A) (n : ℕ) (u : UniversalEnveloping g) :
    ρ (convPow g f n u) = convPow g (ρ.toLinearMap ∘ₗ f) n u := by
  induction n generalizing u with
  | zero => rw [convPow_zero_apply, convPow_zero_apply, AlgHom.commutes]
  | succ n ih =>
    rw [convPow_succ, convPow_succ, algHom_convolve]
    congr 2
    ext v
    exact ih v

/-- The convolution at `y * u` for a homogeneous `y ∈ g` of degree `j`: `y` goes to the first
tensor factor of the coproduct of `u`, or to the second one past the first, which is then
twisted by the `j`-th power of the parity automorphism. -/
theorem convolve_ι_mul (f h : UniversalEnveloping g →ₗ[R] A) {j : ZMod 2} {y : L}
    (hy : y ∈ g.part j) (u : UniversalEnveloping g) :
    convolve g f h (ι g y * u) =
      convolve g (f ∘ₗ LinearMap.mulLeft R (ι g y)) h u +
        convolve g (f ∘ₗ (parityHom g).toLinearMap ^ j.val)
          (h ∘ₗ LinearMap.mulLeft R (ι g y)) u := by
  rw [convolve_apply, convolve_apply, convolve_apply, comul_ι_mul hy, map_add, map_add,
    ← LinearMap.comp_apply (TensorProduct.map f h), ← TensorProduct.map_comp,
    ← LinearMap.comp_apply (TensorProduct.map f h), ← TensorProduct.map_comp,
    LinearMap.comp_id]

/-- If `f` and `h` vanish on the left multiples of a homogeneous `y ∈ g`, so does their
convolution. -/
theorem convolve_comp_mulLeft_eq_zero {f h : UniversalEnveloping g →ₗ[R] A} {j : ZMod 2} {y : L}
    (hy : y ∈ g.part j) (hf : f ∘ₗ LinearMap.mulLeft R (ι g y) = 0)
    (hh : h ∘ₗ LinearMap.mulLeft R (ι g y) = 0) :
    convolve g f h ∘ₗ LinearMap.mulLeft R (ι g y) = 0 := by
  ext u
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, convolve_ι_mul f h hy, hf, hh,
    convolve_zero_left, convolve_zero_right, LinearMap.zero_apply, add_zero]

/-- If `f` vanishes on the left multiples of a homogeneous `y ∈ g`, so do its convolution
powers. -/
theorem convPow_comp_mulLeft_eq_zero {f : UniversalEnveloping g →ₗ[R] A} {j : ZMod 2} {y : L}
    (hy : y ∈ g.part j) (hf : f ∘ₗ LinearMap.mulLeft R (ι g y) = 0) (n : ℕ) :
    convPow g f n ∘ₗ LinearMap.mulLeft R (ι g y) = 0 := by
  induction n with
  | zero =>
    ext u
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, convPow_zero_ι_mul, LinearMap.zero_apply]
  | succ n ih =>
    rw [convPow_succ]
    exact convolve_comp_mulLeft_eq_zero hy hf ih

/-- If the maps `f (n + 1)` vanish on the left multiples of `y ∈ g`, so does `byDegree g hg f`,
for a zero bracket. -/
theorem byDegree_comp_mulLeft_eq_zero (hg : g.bracket = 0) {M : Type*} [AddCommGroup M]
    [Module R M] {f : ℕ → UniversalEnveloping g →ₗ[R] M} {y : L}
    (hf : ∀ n, f (n + 1) ∘ₗ LinearMap.mulLeft R (ι g y) = 0) :
    byDegree g hg f ∘ₗ LinearMap.mulLeft R (ι g y) = 0 := by
  ext u
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, byDegree_ι_mul,
    show (fun n => f (n + 1) ∘ₗ LinearMap.mulLeft R (ι g y)) = fun _ => 0 from funext hf,
    byDegree_const, LinearMap.zero_apply]

section LinearPart

variable (hg : g.bracket = 0) (φ : L →ₗ[R] A)

/-- For a linear map `φ` on `g`, read as a map on `U(g)` that vanishes off degree one: in a
convolution, the part of `φ ∘ linearPart` on the left multiples of `x ∈ g` is `φ x`. -/
theorem convolve_linearPart_comp_mulLeft (h : UniversalEnveloping g →ₗ[R] A) (x : L)
    (v : UniversalEnveloping g) :
    convolve g ((φ ∘ₗ linearPart g hg) ∘ₗ LinearMap.mulLeft R (ι g x)) h v = φ x * h v := by
  have e : (φ ∘ₗ linearPart g hg) ∘ₗ LinearMap.mulLeft R (ι g x) =
      LinearMap.mulLeft R (φ x) ∘ₗ (Algebra.linearMap R A ∘ₗ (counit g).toLinearMap) := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      Algebra.linearMap_apply]
    rw [linearPart_ι_mul_eq_counit_smul, map_smul, Algebra.smul_def]
    exact Algebra.commutes _ _
  rw [e, convolve_mulLeft_comp, counit_convolve]

/-- The convolution of `φ ∘ linearPart` and `h` at `y * u`, for an even `y ∈ g`: either
`φ ∘ linearPart` takes the factor `y`, or `y` stays with the argument of `h`. -/
theorem convolve_linearPart_ι_mul_of_even (h : UniversalEnveloping g →ₗ[R] A) {y : L}
    (hy : y ∈ g.part 0) (u : UniversalEnveloping g) :
    convolve g (φ ∘ₗ linearPart g hg) h (ι g y * u) =
      φ y * h u + convolve g (φ ∘ₗ linearPart g hg) (h ∘ₗ LinearMap.mulLeft R (ι g y)) u := by
  rw [convolve_ι_mul_of_even _ _ hy, convolve_linearPart_comp_mulLeft]

/-- Let `w ∈ U(g)` be such that the convolution of `φ ∘ linearPart` with every `h` at `w` is
`α₁ * h w₁ + α₂ * h w₂`.  Then, for an even `y ∈ g`, its value at `yⁿ * w` is
`n φ(y) h (yⁿ⁻¹ w) + α₁ * h (yⁿ w₁) + α₂ * h (yⁿ w₂)`: the map `φ ∘ linearPart` takes one of the
`n` factors `y` or a factor of `w`. -/
theorem convolve_linearPart_ι_pow_mul {y : L} (hy : y ∈ g.part 0) {w w₁ w₂ : UniversalEnveloping g}
    {α₁ α₂ : A}
    (hw : ∀ h : UniversalEnveloping g →ₗ[R] A,
      convolve g (φ ∘ₗ linearPart g hg) h w = α₁ * h w₁ + α₂ * h w₂)
    (n : ℕ) (h : UniversalEnveloping g →ₗ[R] A) :
    convolve g (φ ∘ₗ linearPart g hg) h (ι g y ^ n * w) =
      n • (φ y * h (ι g y ^ (n - 1) * w)) +
        (α₁ * h (ι g y ^ n * w₁) + α₂ * h (ι g y ^ n * w₂)) := by
  induction n generalizing h with
  | zero => simp only [pow_zero, one_mul, zero_smul, zero_add, hw]
  | succ n ih =>
    rw [pow_succ', mul_assoc, convolve_linearPart_ι_mul_of_even hg φ h hy, ih,
      Nat.add_sub_cancel, succ_nsmul]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc (ι g y) (ι g y ^ n) w₁, ← mul_assoc (ι g y) (ι g y ^ n) w₂, ← pow_succ']
    rcases n with _ | n
    · simp only [zero_smul, pow_zero, one_mul, zero_add]
    · rw [Nat.add_sub_cancel, ← mul_assoc (ι g y) (ι g y ^ n) w, ← pow_succ']
      abel

/-- The convolution powers of `φ ∘ linearPart` at `y * u`, for an even `y ∈ g` whose image
`φ y` commutes with the image of `φ`: each of the `n + 1` factors can take `y`. -/
theorem convPow_linearPart_ι_mul_of_commute {y : L} (hy : y ∈ g.part 0)
    (hc : ∀ x : L, Commute (φ y) (φ x)) (n : ℕ) (u : UniversalEnveloping g) :
    convPow g (φ ∘ₗ linearPart g hg) (n + 1) (ι g y * u) =
      (n + 1) • (φ y * convPow g (φ ∘ₗ linearPart g hg) n u) := by
  induction n generalizing u with
  | zero =>
    have h0 : convPow g (φ ∘ₗ linearPart g hg) 0 ∘ₗ LinearMap.mulLeft R (ι g y) = 0 := by
      ext v
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, convPow_zero_ι_mul,
        LinearMap.zero_apply]
    rw [convPow_succ, convolve_linearPart_ι_mul_of_even hg φ _ hy, h0, convolve_zero_right,
      LinearMap.zero_apply, add_zero, zero_add, one_smul]
  | succ n ih =>
    have h1 : convPow g (φ ∘ₗ linearPart g hg) (n + 1) ∘ₗ LinearMap.mulLeft R (ι g y) =
        ((n + 1 : ℕ) : R) • (LinearMap.mulLeft R (φ y) ∘ₗ
          convPow g (φ ∘ₗ linearPart g hg) n) := by
      ext v
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ih, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, Nat.cast_smul_eq_nsmul]
    rw [convPow_succ, convolve_linearPart_ι_mul_of_even hg φ _ hy, h1, convolve_smul_right,
      LinearMap.smul_apply, convolve_comp_mulLeft_of_commute _ _ _ (fun v => hc _),
      ← convPow_succ, Nat.cast_smul_eq_nsmul, succ_nsmul (φ y * _) (n + 1), add_comm]

end LinearPart

end UniversalEnveloping

end LieSuper
