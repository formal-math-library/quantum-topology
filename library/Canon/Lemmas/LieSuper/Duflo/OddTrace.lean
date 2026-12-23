/-
Odd powers of the adjoint action of a metrized Lie superalgebra have no supertrace.
-/
import Canon.LieSuper.Duflo
import Canon.LieSuper.Metrized
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.Convolution

/-!
# The supertrace of odd powers of the adjoint action

For a metrized Lie superalgebra `g` the polynomial maps `x ↦ str ((ad x)ⁿ)` with `n` odd vanish,
so only the even coefficients of a power series `∑ aₙ tⁿ` enter `x ↦ ∑ aₙ str ((ad x)ⁿ)`.

The proof uses the super-adjoint `T ↦ T*` of endomorphisms for the invariant form: it preserves
the supertrace, reverses products up to the Koszul sign, and sends `ad z` to `-ad z`.  Since the
coproduct of `S(g)` is cocommutative in the graded sense, the super-adjoint of the `n`-fold
convolution power of `S(g) → g → End g` is the convolution power of its super-adjoint, which is
`(-1)ⁿ` times the convolution power.

* `LieSuper.formAdjoint`: the adjoint for a non-degenerate bilinear form.
* `LieSuper.superAdjoint`: the super-adjoint; `superAdjoint_mul`, `supertrace_superAdjoint`.
* `LieSuper.superAdjoint_bracket`: `(ad z)* = -ad z` for a metrized Lie superalgebra.
* `LieSuper.superAdjoint_comp_convolve`, `LieSuper.superAdjoint_comp_convPow`: the super-adjoint
  of convolutions of even maps.
* `LieSuper.supertrace_comp_adPow_eq_zero`: `str ∘ adPow g n = 0` for odd `n`.
-/

namespace LieSuper

open scoped TensorProduct

section FormAdjoint

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]
  (B : LinearMap.BilinForm k L) (hB : B.Nondegenerate)

/-- The adjoint `T†` of an endomorphism `T` of a finite-dimensional space for a non-degenerate
bilinear form `B`: the endomorphism with `B (T† x) y = B x (T y)`, as a linear function of
`T`. -/
noncomputable def formAdjoint : Module.End k L →ₗ[k] Module.End k L :=
  ((B.toDual hB).symm.conj : Module.End k (Module.Dual k L) ≃ₗ[k] Module.End k L).toLinearMap ∘ₗ
    Module.Dual.transpose

/-- The defining property of the adjoint. -/
theorem apply_formAdjoint (T : Module.End k L) (x y : L) :
    B (formAdjoint B hB T x) y = B x (T y) := by
  simp only [formAdjoint, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
    LinearEquiv.symm_symm, LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- The adjoint of `T` is the only endomorphism `T'` with `B (T' x) y = B x (T y)`. -/
theorem formAdjoint_eq {T T' : Module.End k L} (h : ∀ x y, B (T' x) y = B x (T y)) :
    formAdjoint B hB T = T' := by
  ext x
  have h0 : formAdjoint B hB T x - T' x = 0 := by
    refine hB.1 _ fun y => ?_
    rw [map_sub, LinearMap.sub_apply, apply_formAdjoint, h, sub_self]
  exact sub_eq_zero.mp h0

/-- The adjoint reverses products. -/
theorem formAdjoint_mul (S T : Module.End k L) :
    formAdjoint B hB (S * T) = formAdjoint B hB T * formAdjoint B hB S :=
  formAdjoint_eq B hB fun x y => by
    rw [Module.End.mul_apply, apply_formAdjoint, apply_formAdjoint, Module.End.mul_apply]

/-- The adjoint of the identity is the identity. -/
theorem formAdjoint_one : formAdjoint B hB 1 = 1 :=
  formAdjoint_eq B hB fun _ _ => rfl

/-- An endomorphism and its adjoint have the same trace. -/
theorem trace_formAdjoint (T : Module.End k L) :
    LinearMap.trace k L (formAdjoint B hB T) = LinearMap.trace k L T := by
  rw [formAdjoint, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.trace_conj',
    LinearMap.trace_transpose']

end FormAdjoint

section SuperAdjoint

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (part : ZMod 2 → Submodule k L) (hc : IsCompl (part 0) (part 1))

/-- The parity operator is an involution. -/
theorem parityOperator_mul_self : parityOperator part hc * parityOperator part hc = 1 := by
  refine linearMap_ext_of_parts part hc fun a x hx => ?_
  rw [Module.End.mul_apply, parityOperator_apply_of_mem part hc hx, map_smul,
    parityOperator_apply_of_mem part hc hx, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- A power of the parity operator with exponent the value of a degree is an involution. -/
theorem parityOperator_pow_mul_self (i : ZMod 2) :
    parityOperator part hc ^ i.val * parityOperator part hc ^ i.val = 1 := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simp
  · rw [ZMod.val_one, pow_one, parityOperator_mul_self]

variable [FiniteDimensional k L] (B : LinearMap.BilinForm k L) (hB : B.Nondegenerate)

/-- If the even and the odd part are orthogonal for the form `B`, the parity operator is its own
adjoint. -/
theorem formAdjoint_parityOperator
    (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0) :
    formAdjoint B hB (parityOperator part hc) = parityOperator part hc := by
  refine formAdjoint_eq B hB fun x y => ?_
  have key : B ∘ₗ parityOperator part hc = B.compl₂ (parityOperator part hc) := by
    refine linearMap_ext_of_parts part hc fun a x hx => ?_
    refine linearMap_ext_of_parts part hc fun b y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, parityOperator_apply_of_mem part hc hx,
      parityOperator_apply_of_mem part hc hy, map_smul, map_smul, LinearMap.smul_apply]
    rcases ZMod.two_eq_zero_or_one a with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one b with rfl | rfl
    · rfl
    · rw [(he x hx y hy).1, smul_zero, smul_zero]
    · rw [(he y hy x hx).2, smul_zero, smul_zero]
    · rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The adjoint of an endomorphism of degree `i` has degree `i`. -/
theorem formAdjoint_mul_parityOperator
    (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0) {i : ZMod 2} {T : Module.End k L}
    (hT : parityOperator part hc * T = (-1 : k) ^ i.val • (T * parityOperator part hc)) :
    formAdjoint B hB T * parityOperator part hc =
      (-1 : k) ^ i.val • (parityOperator part hc * formAdjoint B hB T) := by
  have h1 := congrArg (formAdjoint B hB) hT
  rwa [formAdjoint_mul, map_smul, formAdjoint_mul,
    formAdjoint_parityOperator part hc B hB he] at h1

/-- The super-adjoint `T ↦ T*` of endomorphisms of a finite-dimensional super vector space for a
non-degenerate bilinear form: `T* = T†` for an even `T` and `T* = T† P` for an odd `T`, where `†`
is the adjoint and `P` the parity operator; for general `T`, the sum of the super-adjoints of
its even and its odd part. -/
noncomputable def superAdjoint : Module.End k L →ₗ[k] Module.End k L :=
  ((2 : k)⁻¹ • (LinearMap.id +
    LinearMap.mulLeft k (parityOperator part hc) ∘ₗ LinearMap.mulRight k (parityOperator part hc) +
    LinearMap.mulRight k (parityOperator part hc) -
    LinearMap.mulLeft k (parityOperator part hc))) ∘ₗ formAdjoint B hB

/-- The super-adjoint in terms of the adjoint and the parity operator. -/
theorem superAdjoint_apply (T : Module.End k L) :
    superAdjoint part hc B hB T = (2 : k)⁻¹ • (formAdjoint B hB T +
      parityOperator part hc * (formAdjoint B hB T * parityOperator part hc) +
      formAdjoint B hB T * parityOperator part hc -
      parityOperator part hc * formAdjoint B hB T) :=
  rfl

variable [CharZero k]

/-- The super-adjoint of an endomorphism of degree `i` is its adjoint times the `i`-th power of
the parity operator. -/
theorem superAdjoint_of_degree
    (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0) {i : ZMod 2} {T : Module.End k L}
    (hT : parityOperator part hc * T = (-1 : k) ^ i.val • (T * parityOperator part hc)) :
    superAdjoint part hc B hB T = formAdjoint B hB T * parityOperator part hc ^ i.val := by
  have hP := formAdjoint_parityOperator part hc B hB he
  have hPP := parityOperator_mul_self part hc
  have h1 := congrArg (formAdjoint B hB) hT
  rw [formAdjoint_mul, map_smul, formAdjoint_mul, hP] at h1
  rw [superAdjoint_apply]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_smul, mul_one] at h1 ⊢
    rw [h1, ← mul_assoc, hPP, one_mul, add_sub_cancel_right, ← two_smul k, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  · simp only [ZMod.val_one, pow_one, neg_one_smul] at h1 ⊢
    rw [h1, mul_neg, ← mul_assoc, hPP, one_mul]
    rw [show formAdjoint B hB T + -formAdjoint B hB T +
        -(parityOperator part hc * formAdjoint B hB T) -
        parityOperator part hc * formAdjoint B hB T =
        (2 : k) • (-(parityOperator part hc * formAdjoint B hB T)) by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The super-adjoint reverses products up to the Koszul sign: for endomorphisms `S`, `T` of
degrees `i`, `j`, `(S T)* = (-1)^(i j) T* S*`. -/
theorem superAdjoint_mul
    (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0) {i j : ZMod 2}
    {S T : Module.End k L}
    (hS : parityOperator part hc * S = (-1 : k) ^ i.val • (S * parityOperator part hc))
    (hT : parityOperator part hc * T = (-1 : k) ^ j.val • (T * parityOperator part hc)) :
    superAdjoint part hc B hB (S * T) = (-1 : k) ^ (i.val * j.val) •
      (superAdjoint part hc B hB T * superAdjoint part hc B hB S) := by
  have hPP := parityOperator_mul_self part hc
  have hST : parityOperator part hc * (S * T) =
      (-1 : k) ^ (i + j).val • (S * T * parityOperator part hc) := by
    rw [← mul_assoc, hS, smul_mul_assoc, mul_assoc, hT, mul_smul_comm, smul_smul,
      neg_one_pow_val_add, mul_assoc]
  have hS' := formAdjoint_mul_parityOperator part hc B hB he hS
  rw [superAdjoint_of_degree part hc B hB he hST, superAdjoint_of_degree part hc B hB he hS,
    superAdjoint_of_degree part hc B hB he hT, formAdjoint_mul]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · simp
  · simp only [ZMod.val_zero, pow_zero, one_smul, zero_add, ZMod.val_one, pow_one,
      mul_one] at hS' ⊢
    rw [mul_assoc, mul_assoc, hS']
  · simp [mul_assoc]
  · have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
    simp only [ZMod.val_one, pow_one, neg_one_smul, h11, pow_zero, mul_one] at hS' ⊢
    rw [mul_assoc, hS', mul_neg, mul_neg, ← mul_assoc (parityOperator part hc), hPP, one_mul,
      neg_neg]

/-- The super-adjoint of the identity is the identity. -/
theorem superAdjoint_one (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0) :
    superAdjoint part hc B hB 1 = 1 := by
  have h1 : parityOperator part hc * 1 = (-1 : k) ^ (0 : ZMod 2).val •
      (1 * parityOperator part hc) := by simp
  rw [superAdjoint_of_degree part hc B hB he h1, formAdjoint_one, ZMod.val_zero, pow_zero,
    mul_one]

/-- An endomorphism and its super-adjoint have the same supertrace. -/
theorem supertrace_superAdjoint (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0)
    (T : Module.End k L) :
    supertrace part hc (superAdjoint part hc B hB T) = supertrace part hc T := by
  have hPP := parityOperator_mul_self part hc
  have hP := formAdjoint_parityOperator part hc B hB he
  have h1 : LinearMap.trace k L (parityOperator part hc *
      (parityOperator part hc * (formAdjoint B hB T * parityOperator part hc))) =
      LinearMap.trace k L (parityOperator part hc * formAdjoint B hB T) := by
    rw [← mul_assoc, hPP, one_mul, LinearMap.trace_mul_comm]
  have h2 : LinearMap.trace k L (parityOperator part hc *
      (formAdjoint B hB T * parityOperator part hc)) =
      LinearMap.trace k L (formAdjoint B hB T) := by
    rw [LinearMap.trace_mul_comm, mul_assoc, hPP, mul_one]
  have h3 : LinearMap.trace k L (parityOperator part hc *
      (parityOperator part hc * formAdjoint B hB T)) =
      LinearMap.trace k L (formAdjoint B hB T) := by
    rw [← mul_assoc, hPP, one_mul]
  have h4 : LinearMap.trace k L (parityOperator part hc * formAdjoint B hB T) =
      LinearMap.trace k L (parityOperator part hc * T) := by
    rw [← hP, ← formAdjoint_mul, trace_formAdjoint, hP, LinearMap.trace_mul_comm]
  rw [supertrace_apply, supertrace_apply, superAdjoint_apply, mul_smul_comm, map_smul, mul_sub,
    mul_add, mul_add, map_sub, map_add, map_add, h1, h2, h3, add_sub_cancel_right, ← two_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, h4]

end SuperAdjoint

section Bracket

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The adjoint action of a homogeneous element of degree `i` is an endomorphism of degree
`i`. -/
theorem parityOperator_mul_bracket {i : ZMod 2} {z : L} (hz : z ∈ g.part i) :
    g.parityOperator * g.bracket z = (-1 : k) ^ i.val • (g.bracket z * g.parityOperator) :=
  parityOperator_mul_of_degree g.part g.isCompl fun a x hx => by
    rw [add_comm]
    exact g.bracket_mem i a z x hz hx

/-- For a homogeneous `z` of degree `i`, `[x, z] = -[z, Pⁱ x]` for all `x`, where `P` is the
parity operator. -/
theorem bracket_flip_eq_neg {i : ZMod 2} {z : L} (hz : z ∈ g.part i) :
    g.bracket.flip z = -(g.bracket z * g.parityOperator ^ i.val) := by
  refine linearMap_ext_of_parts g.part g.isCompl fun a x hx => ?_
  have hP : (g.parityOperator ^ i.val) x = (-1 : k) ^ (a.val * i.val) • x := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simp
    · rw [ZMod.val_one, pow_one, mul_one, parityOperator_apply_of_mem g.part g.isCompl hx]
  rw [LinearMap.flip_apply, LinearMap.neg_apply, Module.End.mul_apply, hP, map_smul,
    g.bracket_skew a i x z hx hz]

variable [CharZero k] [FiniteDimensional k L] (B : LinearMap.BilinForm k L)

/-- **The adjoint action is skew for an invariant form.**  For a non-degenerate even invariant
form, the super-adjoint of `ad z` is `-ad z`. -/
theorem superAdjoint_bracket (hB : g.IsMetrized B) (z : L) :
    superAdjoint g.part g.isCompl B hB.nondegenerate (g.bracket z) = -g.bracket z := by
  have key : superAdjoint g.part g.isCompl B hB.nondegenerate ∘ₗ g.bracket = -g.bracket := by
    refine linearMap_ext_of_parts g.part g.isCompl fun i z hz => ?_
    have hdeg := parityOperator_mul_bracket g hz
    have hadj : formAdjoint B hB.nondegenerate (g.bracket z) =
        -(g.bracket z * g.parityOperator ^ i.val) := by
      refine formAdjoint_eq B hB.nondegenerate fun x y => ?_
      rw [← bracket_flip_eq_neg g hz, LinearMap.flip_apply]
      exact hB.invariant x z y
    rw [LinearMap.comp_apply, superAdjoint_of_degree g.part g.isCompl B hB.nondegenerate hB.even
      hdeg, hadj, neg_mul, mul_assoc, parityOperator_pow_mul_self, mul_one, LinearMap.neg_apply]
  exact LinearMap.congr_fun key z

end Bracket

section Convolution

open UniversalEnveloping

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (part : ZMod 2 → Submodule k L) (hc : IsCompl (part 0) (part 1))
  {M : Type*} [AddCommGroup M] [Module k M] {g' : LieSuperalgebraB k M}

/-- The counit is invariant under the parity automorphism. -/
theorem counit_parityHom (c : UniversalEnveloping g') :
    counit g' (parityHom g' c) = counit g' c := by
  have h : (counit g').comp (parityHom g') = counit g' := by
    apply UniversalEnveloping.hom_ext
    ext x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, parityHom,
      lift_ι, counit_ι]
  exact AlgHom.congr_fun h c

/-- A map `f` from `U(g')` to the endomorphisms of a super vector space that is even, that is,
intertwines the parity automorphism with the conjugation by the parity operator `P`, sends an
element of degree `i` to an endomorphism of degree `i`. -/
theorem parityOperator_mul_apply_of_mem {f : UniversalEnveloping g' →ₗ[k] Module.End k L}
    (hf : ∀ c, f (parityHom g' c) = parityOperator part hc * f c * parityOperator part hc)
    {i : ZMod 2} {c : UniversalEnveloping g'} (hci : c ∈ UniversalEnveloping.part g' i) :
    parityOperator part hc * f c = (-1 : k) ^ i.val • (f c * parityOperator part hc) := by
  have h := hf c
  rw [parityHom_of_mem hci, map_smul] at h
  rw [← smul_mul_assoc, h, mul_assoc, parityOperator_mul_self, mul_one]

/-- The convolution of two even maps to the endomorphisms of a super vector space is even. -/
theorem convolve_parityHom {f h : UniversalEnveloping g' →ₗ[k] Module.End k L}
    (hf : ∀ c, f (parityHom g' c) = parityOperator part hc * f c * parityOperator part hc)
    (hh : ∀ c, h (parityHom g' c) = parityOperator part hc * h c * parityOperator part hc)
    (c : UniversalEnveloping g') :
    convolve g' f h (parityHom g' c) =
      parityOperator part hc * convolve g' f h c * parityOperator part hc := by
  rw [convolve_apply, convolve_apply, ← map_parityHom_comul]
  generalize comul g' c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, hf, hh]
    rw [show parityOperator part hc * f a * parityOperator part hc *
        (parityOperator part hc * h b * parityOperator part hc) =
        parityOperator part hc * f a * (parityOperator part hc * parityOperator part hc) * h b *
          parityOperator part hc by simp only [mul_assoc], parityOperator_mul_self, mul_one]
    simp only [mul_assoc]
  | add t t' ht ht' => simp only [map_add, ht, ht', mul_add, add_mul]

/-- The convolution powers of an even map to the endomorphisms of a super vector space are
even. -/
theorem convPow_parityHom {f : UniversalEnveloping g' →ₗ[k] Module.End k L}
    (hf : ∀ c, f (parityHom g' c) = parityOperator part hc * f c * parityOperator part hc)
    (n : ℕ) (c : UniversalEnveloping g') :
    convPow g' f n (parityHom g' c) =
      parityOperator part hc * convPow g' f n c * parityOperator part hc := by
  induction n generalizing c with
  | zero =>
    rw [convPow_zero_apply, convPow_zero_apply, counit_parityHom, ← Algebra.commutes, mul_assoc,
      parityOperator_mul_self, mul_one]
  | succ n ih =>
    rw [convPow_succ]
    exact convolve_parityHom part hc hf ih c

variable [CharZero k] [FiniteDimensional k L] (B : LinearMap.BilinForm k L)
  (hB : B.Nondegenerate)

/-- The super-adjoint turns the convolution of two even maps into the convolution of their
super-adjoints in the opposite order: the coproduct is cocommutative in the graded sense. -/
theorem superAdjoint_comp_convolve (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0)
    {f h : UniversalEnveloping g' →ₗ[k] Module.End k L}
    (hf : ∀ c, f (parityHom g' c) = parityOperator part hc * f c * parityOperator part hc)
    (hh : ∀ c, h (parityHom g' c) = parityOperator part hc * h c * parityOperator part hc) :
    superAdjoint part hc B hB ∘ₗ convolve g' f h =
      convolve g' (superAdjoint part hc B hB ∘ₗ h) (superAdjoint part hc B hB ∘ₗ f) := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.comp_apply, convolve_apply, convolve_apply]
  refine map_comul_eq_of_swap
    (φ := superAdjoint part hc B hB ∘ₗ LinearMap.mul' k (Module.End k L) ∘ₗ TensorProduct.map f h)
    (ψ := LinearMap.mul' k (Module.End k L) ∘ₗ
      TensorProduct.map (superAdjoint part hc B hB ∘ₗ h) (superAdjoint part hc B hB ∘ₗ f))
    (fun i j a b ha hb => ?_) c
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  exact superAdjoint_mul part hc B hB he (parityOperator_mul_apply_of_mem part hc hf ha)
    (parityOperator_mul_apply_of_mem part hc hh hb)

/-- The super-adjoint of a convolution power of an even map is the convolution power of its
super-adjoint. -/
theorem superAdjoint_comp_convPow (he : ∀ x ∈ part 0, ∀ y ∈ part 1, B x y = 0 ∧ B y x = 0)
    {f : UniversalEnveloping g' →ₗ[k] Module.End k L}
    (hf : ∀ c, f (parityHom g' c) = parityOperator part hc * f c * parityOperator part hc)
    (n : ℕ) :
    superAdjoint part hc B hB ∘ₗ convPow g' f n =
      convPow g' (superAdjoint part hc B hB ∘ₗ f) n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, convPow_zero_apply, convPow_zero_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, superAdjoint_one part hc B hB he]
  | succ n ih =>
    rw [convPow_succ,
      superAdjoint_comp_convolve part hc B hB he hf (convPow_parityHom part hc hf n), ih,
      convPow_succ, convolve_eq_mul, convolve_eq_mul, convPow_eq_pow, pow_mul_comm']

end Convolution

section AdPow

open UniversalEnveloping

variable {k : Type*} {L : Type*} [Field k] [AddCommGroup L] [Module k L]

/-- When the bracket is zero, the projection of `U(g)` onto `g` intertwines the parity
automorphism with the parity operator. -/
theorem linearPart_parityHom {g' : LieSuperalgebraB k L} (hg : g'.bracket = 0)
    (c : UniversalEnveloping g') :
    linearPart g' hg (parityHom g' c) = g'.parityOperator (linearPart g' hg c) := by
  induction c using DirectSum.Decomposition.inductionOn (UniversalEnveloping.part g') with
  | zero => simp
  | homogeneous c =>
    rw [parityHom_of_mem c.2, map_smul]
    exact (parityOperator_apply_of_mem g'.part g'.isCompl (linearPart_mem_part hg c.2)).symm
  | add c c' hc hc' => rw [map_add, map_add, map_add, map_add, hc, hc']

variable (g : LieSuperalgebraB k L)

/-- The adjoint action of `P x`, for the parity operator `P`, is the conjugate of the adjoint
action of `x` by `P`. -/
theorem bracket_parityOperator (x : L) :
    g.bracket (g.parityOperator x) = g.parityOperator * g.bracket x * g.parityOperator := by
  have key : g.bracket ∘ₗ g.parityOperator =
      LinearMap.mulLeft k g.parityOperator ∘ₗ LinearMap.mulRight k g.parityOperator ∘ₗ
        g.bracket := by
    refine linearMap_ext_of_parts g.part g.isCompl fun i z hz => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc,
      parityOperator_mul_bracket g hz, smul_mul_assoc, mul_assoc, parityOperator_mul_self,
      mul_one, parityOperator_apply_of_mem g.part g.isCompl hz, map_smul]
  exact LinearMap.congr_fun key x

/-- The supertrace of an endomorphism that anticommutes with the parity operator, that is, of
an odd endomorphism, is zero. -/
theorem supertrace_eq_zero_of_odd [CharZero k] {T : Module.End k L}
    (hT : g.parityOperator * T * g.parityOperator = -T) : g.supertrace T = 0 := by
  have h := congrArg g.supertrace hT
  rw [map_neg, supertrace_apply, ← mul_assoc, ← mul_assoc, parityOperator_mul_self, one_mul,
    LinearMap.trace_mul_comm, ← supertrace_apply] at h
  exact self_eq_neg.mp h

/-- The polynomial map `x ↦ str ((ad x)ⁿ)`, as a functional on `S(g)`, vanishes on the odd part
of `S(g)`. -/
theorem supertrace_adPow_of_mem_part_one [CharZero k] (n : ℕ)
    {u : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl)}
    (hu : u ∈ UniversalEnveloping.part (LieSuperalgebraB.abelian g.part g.isCompl) 1) :
    g.supertrace (adPow g n u) = 0 := by
  have hf : ∀ c, (g.bracket ∘ₗ SuperSymmetricAlgebra.linearPart g)
      (parityHom (LieSuperalgebraB.abelian g.part g.isCompl) c) =
      g.parityOperator * (g.bracket ∘ₗ SuperSymmetricAlgebra.linearPart g) c *
        g.parityOperator := fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      linearPart_parityHom (SuperSymmetricAlgebra.bracket_eq_zero g) c]
    exact bracket_parityOperator g _
  have h := convPow_parityHom g.part g.isCompl hf n u
  rw [parityHom_of_mem hu, ZMod.val_one, pow_one, neg_one_smul, map_neg] at h
  exact supertrace_eq_zero_of_odd g h.symm

variable [CharZero k] [FiniteDimensional k L]

/-- **Odd powers of the adjoint action have no supertrace.**  For a metrized Lie superalgebra
`g` and an odd `n`, the polynomial map `x ↦ str ((ad x)ⁿ)` vanishes: the adjoint action is skew
for the invariant form, so the super-adjoint, which preserves the supertrace and reverses
products, multiplies the `n`-fold convolution power of `ad` by `(-1)ⁿ`. -/
theorem supertrace_comp_adPow_eq_zero (B : LinearMap.BilinForm k L) (hB : g.IsMetrized B) {n : ℕ}
    (hn : Odd n) : g.supertrace ∘ₗ adPow g n = 0 := by
  set f : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl) →ₗ[k] Module.End k L :=
    g.bracket ∘ₗ SuperSymmetricAlgebra.linearPart g with hf_def
  have hf : ∀ c, f (parityHom (LieSuperalgebraB.abelian g.part g.isCompl) c) =
      g.parityOperator * f c * g.parityOperator := fun c => by
    rw [hf_def, LinearMap.comp_apply, LinearMap.comp_apply,
      linearPart_parityHom (SuperSymmetricAlgebra.bracket_eq_zero g) c]
    exact bracket_parityOperator g _
  have hτ : superAdjoint g.part g.isCompl B hB.nondegenerate ∘ₗ f = -f := by
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.comp_apply, hf_def, LinearMap.comp_apply, superAdjoint_bracket g B hB]
    rfl
  have h1 := superAdjoint_comp_convPow g.part g.isCompl B hB.nondegenerate hB.even hf n
  rw [hτ, convPow_eq_pow, convPow_eq_pow] at h1
  have h2 : WithConv.toConv (-f) ^ n = -(WithConv.toConv f ^ n) := hn.neg_pow (WithConv.toConv f)
  rw [h2] at h1
  refine LinearMap.ext fun c => ?_
  have h3 := congrArg (fun F => g.supertrace (F c)) h1
  simp only [LinearMap.comp_apply] at h3
  rw [supertrace_superAdjoint g.part g.isCompl B hB.nondegenerate hB.even] at h3
  have h4 : g.supertrace ((WithConv.toConv f ^ n).ofConv c) =
      -g.supertrace ((WithConv.toConv f ^ n).ofConv c) :=
    h3.trans (map_neg g.supertrace ((WithConv.toConv f ^ n).ofConv c))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, adPow, convPow_eq_pow]
  exact self_eq_neg.mp h4

end AdPow

end LieSuper
