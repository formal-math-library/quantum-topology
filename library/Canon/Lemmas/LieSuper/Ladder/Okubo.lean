/-
Okubo's identity and the exceptional line of Vogel's plane.
-/
import Canon.Lemmas.LieSuper.Ladder.Defs
import Canon.Lemmas.LieSuper.Supertrace
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Trace

/-!
# Okubo's identity and the exceptional line

Let `g` be a simple Lie algebra of finite dimension over an algebraically closed field of
characteristic zero, metrized by a form `B`, and suppose that the trace of the fourth power of
the adjoint action of `x` is `c B(x, x)²` for every `x` (Okubo's identity). Then the rung
operator `H` of `g` on `g ⊗ g` satisfies a quadratic relation on the symmetric tensors up to the
Casimir tensor, and `g` has Vogel parameters `a`, `b`, `2 (a + b)`: it lies on the exceptional
line of Vogel's plane.

The proof pairs `g ⊗ g` with itself by the form `B ⊗ B`. The pairings of `H (x ⊗ y)` and of
`H² (x ⊗ y)` with `u ⊗ v` are `B([x, u], [y, v])` and the trace of `ad x ad u ad v ad y`. With
the Killing form equal to `2 t B` (Schur's lemma), the trace of `ad x ad w ad x ad w` is the
trace of `ad x ad x ad w ad w` plus `t B([x, w], [x, w])`, so Okubo's identity, polarised, says
that the pairing of `(H² + (t / 3) H - 2 c / 3) (x ⊗ x) - (c / 3) B(x, x) Ω` with `w ⊗ w`
vanishes; both arguments are polarised once more.

Everything here is about a Lie superalgebra without odd part, so no signs occur; the auxiliary
statements are in the namespace `LieSuperalgebraB.Okubo`.

## Main results

* `LieSuperalgebraB.Okubo.exists_trace_bracket_mul_bracket`: the Killing form of a simple
  metrized Lie algebra is a multiple of the form.
* `LieSuperalgebraB.Okubo.rung_rung_add`: the quadratic relation of the rung.
* `LieSuperalgebraB.Okubo.rung_casimirTensor`: the rung multiplies the Casimir tensor by `-2 t`.
* `LieSuperalgebraB.hasVogelParameters_of_okubo`: Okubo's identity gives Vogel parameters
  `a`, `b`, `2 (a + b)`.
-/

open TensorProduct

namespace LieSuperalgebraB

namespace Okubo

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- In a Lie superalgebra without odd part every element is even. -/
theorem mem_part_zero (hodd : g.part 1 = ⊥) (x : L) : x ∈ g.part 0 := by
  have h := g.isCompl.sup_eq_top
  rw [hodd, sup_bot_eq] at h
  rw [h]
  exact Submodule.mem_top

/-- In a Lie superalgebra without odd part the bracket is antisymmetric. -/
theorem bracket_skew_even (hodd : g.part 1 = ⊥) (x y : L) : g.bracket x y = -g.bracket y x := by
  have h := g.bracket_skew 0 0 x y (mem_part_zero hodd x) (mem_part_zero hodd y)
  simpa using h

/-- In a Lie superalgebra without odd part the adjoint action of a bracket is the commutator of
the adjoint actions. -/
theorem bracket_bracket_even (hodd : g.part 1 = ⊥) (x y : L) :
    g.bracket (g.bracket x y) = g.bracket x * g.bracket y - g.bracket y * g.bracket x := by
  ext z
  have h := g.jacobi 0 0 0 x y z (mem_part_zero hodd x) (mem_part_zero hodd y)
    (mem_part_zero hodd z)
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  rw [bracket_skew_even hodd z x, map_neg] at h
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    bracket_skew_even hodd (g.bracket x y) z]
  linear_combination (norm := abel) -h

section Trace

variable [FiniteDimensional K L]

/-- Two endomorphisms that are adjoint to each other for a non-degenerate symmetric form have
the same trace. -/
theorem trace_eq_of_adjoint (hB : B.Nondegenerate) (hsymm : ∀ x y, B x y = B y x)
    {A A' : Module.End K L} (hA : ∀ u v, B (A u) v = B u (A' v)) :
    LinearMap.trace K L A = LinearMap.trace K L A' := by
  have h1 : A' = (B.toDual hB).symm.conj (Module.Dual.transpose (R := K) A) := by
    ext v
    refine sub_eq_zero.1 (hB.1 _ fun u => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearMap.BilinForm.apply_toDual_symm_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.BilinForm.toDual_def,
      hsymm, ← hA, hsymm]
  rw [h1, LinearMap.trace_conj', LinearMap.trace_transpose']

end Trace

section Basis

variable {w : Module.Basis ι K L} (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det)

include hG in
/-- The trace of an endomorphism through a basis and its dual vectors. -/
theorem trace_eq_sum_form (A : Module.End K L) :
    LinearMap.trace K L A = ∑ c, B (A (w c)) (dualVec B w c) := by
  rw [LinearMap.trace_eq_matrix_trace K w A, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have h := congrArg (fun v => w.repr v c) (sum_form_dualVec_smul hG (A (w c)))
  simp only [Module.Basis.repr_sum_self] at h
  exact h.symm

include hG in
/-- The form in the coordinates of the dual vectors and of the basis. -/
theorem sum_form_mul_form (p q : L) : ∑ c, B (dualVec B w c) p * B (w c) q = B q p := by
  have h := congrArg (fun v => B v p) (sum_form_smul_dualVec hG q)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

include hG in
/-- A tensor in `L ⊗ L` vanishes when its pairings with all pure tensors vanish. -/
theorem eq_zero_of_forall_tmul (T : L ⊗[K] L)
    (hT : ∀ u v : L, B.tmul B T (u ⊗ₜ[K] v) = 0) : T = 0 := by
  have key : ∀ T : L ⊗[K] L, T = ∑ i, ∑ j,
      B.tmul B T (dualVec B w i ⊗ₜ[K] dualVec B w j) • (w i ⊗ₜ[K] w j) := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      conv_lhs => rw [← sum_form_dualVec_smul hG x, ← sum_form_dualVec_smul hG y]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
        LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    | add T₁ T₂ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  rw [key T]
  simp [hT]

end Basis

section Even

variable (hodd : g.part 1 = ⊥) (h : g.IsMetrized B)

include hodd h in
/-- The form of a metrized Lie superalgebra without odd part is symmetric. -/
theorem form_symm (x y : L) : B x y = B y x := by
  have h1 := h.supersymmetric 0 0 x y (mem_part_zero hodd x) (mem_part_zero hodd y)
  simpa using h1

include hodd h in
/-- The adjoint action is antisymmetric for the form. -/
theorem form_bracket_skew (x u v : L) : B (g.bracket x u) v = -B u (g.bracket x v) := by
  rw [bracket_skew_even hodd x u, map_neg, LinearMap.neg_apply, h.invariant]

include hodd h in
/-- The trace of a product of four adjoint actions does not change when the order of the
factors is reversed. -/
theorem trace_reverse [FiniteDimensional K L] (x u v y : L) :
    LinearMap.trace K L (g.bracket x * g.bracket u * g.bracket v * g.bracket y) =
      LinearMap.trace K L (g.bracket y * g.bracket v * g.bracket u * g.bracket x) := by
  refine trace_eq_of_adjoint h.nondegenerate (form_symm hodd h) fun p q => ?_
  simp only [Module.End.mul_apply]
  rw [form_bracket_skew hodd h, form_bracket_skew hodd h, form_bracket_skew hodd h,
    form_bracket_skew hodd h, neg_neg, neg_neg]

include hodd h in
/-- **Schur's lemma for the Killing form.** On a simple Lie algebra of finite dimension over an
algebraically closed field, metrized by `B`, the Killing form is a multiple of `B`. -/
theorem exists_trace_bracket_mul_bracket [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    (hs : g.IsSimple) :
    ∃ t : K, ∀ u v : L, LinearMap.trace K L (g.bracket u * g.bracket v) = 2 * t * B u v := by
  have hB := h.nondegenerate
  have hnt : Nontrivial L := by
    obtain ⟨x, y, hxy⟩ := hs.1
    exact ⟨⟨_, _, hxy⟩⟩
  -- the Killing form as a map to the dual, and the endomorphism that represents it
  let κ : L →ₗ[K] Module.Dual K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ (LinearMap.trace K L)
  have hκ : ∀ u v, κ u v = LinearMap.trace K L (g.bracket u * g.bracket v) := fun u v => rfl
  let φ : Module.End K L := (B.toDual hB).symm.toLinearMap ∘ₗ κ
  have hφ : ∀ u v, B (φ u) v = LinearMap.trace K L (g.bracket u * g.bracket v) := fun u v => by
    rw [← hκ]
    exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (κ u) v
  have hcomm : ∀ x u, φ (g.bracket x u) = g.bracket (φ x) u := by
    intro x u
    refine sub_eq_zero.1 (hB.1 _ fun v => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hφ, h.invariant, hφ,
      bracket_bracket_even hodd x u, bracket_bracket_even hodd u v, sub_mul, mul_sub, map_sub,
      map_sub, mul_assoc, mul_assoc,
      LinearMap.trace_mul_comm K (g.bracket u) (g.bracket x * g.bracket v), mul_assoc]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  have hideal : g.IsIdeal (Module.End.eigenspace φ μ) := by
    refine ⟨fun x hx => Submodule.mem_sup_left ⟨hx, mem_part_zero hodd x⟩, fun x y hy => ?_⟩
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [bracket_skew_even hodd x y, map_neg, hcomm, hy, map_smul, LinearMap.smul_apply,
      smul_neg]
  rcases hs.2 _ hideal with h0 | h1
  · exact absurd h0 hμ
  · refine ⟨μ / 2, fun u v => ?_⟩
    have hu : φ u = μ • u := Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top)
    rw [← hφ, hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp

include hodd h in
/-- **Okubo's identity, polarised.** If the Killing form is `2 t B` and the trace of the fourth
power of the adjoint action of `x` is `c B(x, x)²`, then for all `x` and `w`
`6 tr (ad x ad x ad w ad w) + 2 t B([x, w], [x, w]) = 2 c B(x, x) B(w, w) + 4 c B(x, w)²`. -/
theorem six_mul_trace_add [CharZero K] {t c : K}
    (ht : ∀ u v : L, LinearMap.trace K L (g.bracket u * g.bracket v) = 2 * t * B u v)
    (hc : ∀ x : L, LinearMap.trace K L (g.bracket x ^ 4) = c * B x x ^ 2) (x w : L) :
    6 * LinearMap.trace K L (g.bracket x * g.bracket x * g.bracket w * g.bracket w) +
        2 * t * B (g.bracket x w) (g.bracket x w) =
      2 * c * B x x * B w w + 4 * c * B x w ^ 2 := by
  have hp := hc (x + w)
  have hm := hc (x - w)
  have hx := hc x
  have hw := hc w
  have hk := ht (g.bracket x w) (g.bracket x w)
  rw [bracket_bracket_even hodd x w] at hk
  rw [map_add] at hp
  rw [map_sub] at hm
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    form_symm hodd h w x] at hp hm
  generalize g.bracket x = X at *
  generalize g.bracket w = W at *
  have e1 : (X + W) ^ 4 + (X - W) ^ 4 = 2 • X ^ 4 + 2 • W ^ 4 +
      2 • (X * X * W * W + X * W * X * W + X * W * W * X + W * X * X * W + W * X * W * X +
        W * W * X * X) := by
    noncomm_ring
  have e2 : (X * W - W * X) * (X * W - W * X) =
      X * W * X * W - X * W * W * X - W * X * X * W + W * X * W * X := by
    noncomm_ring
  have c1 : LinearMap.trace K L (X * W * W * X) = LinearMap.trace K L (X * X * W * W) := by
    rw [LinearMap.trace_mul_comm K (X * W * W) X, ← mul_assoc, ← mul_assoc]
  have c2 : LinearMap.trace K L (W * X * X * W) = LinearMap.trace K L (X * X * W * W) := by
    rw [mul_assoc W X X, mul_assoc W (X * X) W, LinearMap.trace_mul_comm]
  have c3 : LinearMap.trace K L (W * W * X * X) = LinearMap.trace K L (X * X * W * W) := by
    rw [mul_assoc (W * W) X X, LinearMap.trace_mul_comm, ← mul_assoc]
  have c4 : LinearMap.trace K L (W * X * W * X) = LinearMap.trace K L (X * W * X * W) := by
    rw [mul_assoc W X W, mul_assoc W (X * W) X, LinearMap.trace_mul_comm]
  have e1' := congrArg (LinearMap.trace K L) e1
  rw [e2] at hk
  simp only [map_add, map_sub, map_nsmul] at e1' hk
  simp only [nsmul_eq_mul, c1, c2, c3, c4, hp, hm, hx, hw] at e1' hk
  push_cast at e1'
  linear_combination (-(1 / 2 : K)) * e1' - hk

end Even

section Tensor

variable (hodd : g.part 1 = ⊥) (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
  (hdeg : ∀ i, b.degree i = 0)

include hdeg in
/-- The rung operator on a pure tensor, for a basis of even vectors. -/
theorem rung_tmul (x y : L) :
    rung g B b (x ⊗ₜ[K] y) =
      ∑ c, g.bracket (dualVec B b.basis c) x ⊗ₜ[K] g.bracket (b.basis c) y := by
  simp [rung, hdeg]

include hodd in
/-- Without odd part the graded exchange of the factors is the exchange of the factors. -/
theorem superSwap_tmul (x y : L) : superSwap g (x ⊗ₜ[K] y) = y ⊗ₜ[K] x := by
  have h0 : ∀ z : L, (g.part 1).projection (g.part 0) g.isCompl.symm z = 0 := fun z =>
    Submodule.projection_apply_of_mem_right g.isCompl.symm (mem_part_zero hodd z)
  simp [superSwap, h0]

include hodd h hdeg in
/-- The pairing of the rung of a pure tensor with a pure tensor. -/
theorem tmul_rung_tmul (x y u v : L) :
    B.tmul B (rung g B b (x ⊗ₜ[K] y)) (u ⊗ₜ[K] v) =
      B (g.bracket x u) (g.bracket y v) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hinv : ∀ p q r : L, B (g.bracket p q) r = B p (g.bracket q r) := h.invariant
  rw [rung_tmul b hdeg, map_sum, LinearMap.sum_apply,
    form_symm hodd h (g.bracket x u) (g.bracket y v), ← sum_form_mul_form hG]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, hinv, hinv, mul_comm]

include hodd h hdeg in
/-- The pairing of the square of the rung of a pure tensor with a pure tensor is a trace of a
product of four adjoint actions. -/
theorem tmul_rung_rung_tmul [FiniteDimensional K L] (x y u v : L) :
    B.tmul B (rung g B b (rung g B b (x ⊗ₜ[K] y))) (u ⊗ₜ[K] v) =
      LinearMap.trace K L (g.bracket x * g.bracket u * g.bracket v * g.bracket y) := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [rung_tmul b hdeg, map_sum, map_sum, LinearMap.sum_apply, trace_eq_sum_form hG]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ p q r : L, g.bracket (g.bracket p q) r = g.bracket r (g.bracket q p) := by
    intro p q r
    rw [bracket_skew_even hodd (g.bracket p q) r, bracket_skew_even hodd p q, map_neg, neg_neg]
  rw [tmul_rung_tmul hodd h b hdeg, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, e, e, form_bracket_skew hodd h, form_bracket_skew hodd h, neg_neg,
    form_symm hodd h]

include hodd h in
/-- The pairing of the Casimir tensor with a pure tensor. -/
theorem tmul_casimirTensor_tmul (u v : L) :
    B.tmul B (casimirTensor B b.basis) (u ⊗ₜ[K] v) = B u v := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [casimirTensor, map_sum, LinearMap.sum_apply]
  simp only [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
  rw [form_symm hodd h, ← sum_form_mul_form hG]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

include hodd h hdeg in
/-- **The quadratic relation of the rung.** If the Killing form is `2 t B` and the trace of the
fourth power of the adjoint action of `x` is `c B(x, x)²`, the rung operator `H` satisfies
`(H² + (t / 3) H - 2 c / 3) (x ⊗ y + y ⊗ x) = (2 c / 3) B(x, y) Ω` with the Casimir tensor
`Ω`. -/
theorem rung_rung_add [CharZero K] [FiniteDimensional K L] {t c : K}
    (ht : ∀ u v : L, LinearMap.trace K L (g.bracket u * g.bracket v) = 2 * t * B u v)
    (hc : ∀ x : L, LinearMap.trace K L (g.bracket x ^ 4) = c * B x x ^ 2) (x y : L) :
    rung g B b (rung g B b (x ⊗ₜ[K] y + y ⊗ₜ[K] x)) +
          (t / 3) • rung g B b (x ⊗ₜ[K] y + y ⊗ₜ[K] x) -
        (2 * c / 3) • (x ⊗ₜ[K] y + y ⊗ₜ[K] x) =
      (2 * c / 3 * B x y) • casimirTensor B b.basis := by
  have hG := h.isUnit_det_toMatrix b.basis
  obtain ⟨T, hT⟩ : ∃ T : L → L → L ⊗[K] L, ∀ x y, T x y =
      rung g B b (rung g B b (x ⊗ₜ[K] y + y ⊗ₜ[K] x)) +
            (t / 3) • rung g B b (x ⊗ₜ[K] y + y ⊗ₜ[K] x) -
          (2 * c / 3) • (x ⊗ₜ[K] y + y ⊗ₜ[K] x) -
        (2 * c / 3 * B x y) • casimirTensor B b.basis := ⟨_, fun _ _ => rfl⟩
  -- the pairing of `T x y` with a pure tensor
  have hQ : ∀ x y u v : L, B.tmul B (T x y) (u ⊗ₜ[K] v) =
      LinearMap.trace K L (g.bracket x * g.bracket u * g.bracket v * g.bracket y) +
          LinearMap.trace K L (g.bracket y * g.bracket u * g.bracket v * g.bracket x) +
        t / 3 * (B (g.bracket x u) (g.bracket y v) + B (g.bracket y u) (g.bracket x v)) -
        2 * c / 3 * (B y v * B x u + B x v * B y u) - 2 * c / 3 * B x y * B u v := by
    intro x y u v
    rw [hT]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, tmul_rung_rung_tmul hodd h b hdeg, tmul_rung_tmul hodd h b hdeg,
      tmul_casimirTensor_tmul hodd h b, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
  -- it vanishes on the diagonal, by Okubo's identity
  have hdiag : ∀ x w : L, B.tmul B (T x x) (w ⊗ₜ[K] w) = 0 := by
    intro x w
    have h6 := six_mul_trace_add hodd h ht hc x w
    have c1 : LinearMap.trace K L (g.bracket x * g.bracket w * g.bracket w * g.bracket x) =
        LinearMap.trace K L (g.bracket x * g.bracket x * g.bracket w * g.bracket w) := by
      rw [LinearMap.trace_mul_comm K (g.bracket x * g.bracket w * g.bracket w) (g.bracket x),
        ← mul_assoc, ← mul_assoc]
    rw [hQ, c1]
    linear_combination (1 / 3 : K) * h6
  -- polarisation in the first two arguments
  have hadd : ∀ x y : L, T (x + y) (x + y) = T x x + T y y + (2 : K) • T x y := by
    intro x y
    simp only [hT, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply,
      form_symm hodd h y x]
    module
  have hxy : ∀ x y w : L, B.tmul B (T x y) (w ⊗ₜ[K] w) = 0 := by
    intro x y w
    have h1 := hdiag (x + y) w
    rw [hadd, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, hdiag, hdiag, zero_add, zero_add, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  -- polarisation in the last two arguments
  have hsymm : ∀ x y u v : L, B.tmul B (T x y) (v ⊗ₜ[K] u) = B.tmul B (T x y) (u ⊗ₜ[K] v) := by
    intro x y u v
    rw [hQ, hQ, trace_reverse hodd h x v u y, trace_reverse hodd h y v u x,
      form_symm hodd h (g.bracket x v) (g.bracket y u),
      form_symm hodd h (g.bracket y v) (g.bracket x u), form_symm hodd h v u]
    ring
  rw [← sub_eq_zero, ← hT]
  refine eq_zero_of_forall_tmul hG _ fun u v => ?_
  have h1 := hxy x y (u + v)
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add,
    map_add, hxy, hxy, hsymm x y u v, zero_add, add_zero, ← two_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

include hodd h hdeg in
/-- The rung operator multiplies the Casimir tensor by `-2 t` when the Killing form is
`2 t B`. -/
theorem rung_casimirTensor [FiniteDimensional K L] {t : K}
    (ht : ∀ u v : L, LinearMap.trace K L (g.bracket u * g.bracket v) = 2 * t * B u v) :
    rung g B b (casimirTensor B b.basis) = (-(2 * t)) • casimirTensor B b.basis := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_tmul hG _ fun u v => ?_
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    tmul_casimirTensor_tmul hodd h b, sub_eq_zero, casimirTensor, map_sum, map_sum,
    LinearMap.sum_apply, smul_eq_mul, neg_mul, ← ht, trace_eq_sum_form hG, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tmul_rung_tmul hodd h b hdeg, Module.End.mul_apply,
    bracket_skew_even hodd (dualVec B b.basis e) u, map_neg, LinearMap.neg_apply,
    form_bracket_skew hodd h, neg_neg, bracket_skew_even hodd (b.basis e) v, map_neg, map_neg,
    form_symm hodd h]

end Tensor

end Okubo

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **Okubo's identity gives the exceptional line.** Let `g` be a simple Lie algebra of finite
dimension over an algebraically closed field of characteristic zero, metrized by `B`, such that
the trace of the fourth power of the adjoint action of `x` is `c B(x, x)²` for all `x`. Then `g`
has Vogel parameters `a`, `b`, `2 (a + b)`: with the Killing form `2 t B`, the numbers `a` and
`b` are the roots of `X² - (t / 3) X - 2 c / 3`. -/
theorem hasVogelParameters_of_okubo [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    (hs : g.IsSimple) (hodd : g.part 1 = ⊥) (h : g.IsMetrized B) {c : K}
    (hc : ∀ x : L, LinearMap.trace K L (g.bracket x ^ 4) = c * B x x ^ 2) :
    ∃ a b : K, g.HasVogelParameters B a b (2 * (a + b)) := by
  obtain ⟨t, ht⟩ := Okubo.exists_trace_bracket_mul_bracket hodd h hs
  -- a root of the quadratic polynomial
  obtain ⟨a, ha⟩ : ∃ a : K, a * a - t / 3 * a - 2 * c / 3 = 0 := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
      (Polynomial.C (1 : K) * Polynomial.X ^ 2 + Polynomial.C (-(t / 3)) * Polynomial.X +
        Polynomial.C (-(2 * c / 3)))
      (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    refine ⟨a, ?_⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at ha
    linear_combination ha
  obtain rfl : c = (3 * a ^ 2 - t * a) / 2 := by linear_combination (-(3 / 2 : K)) * ha
  -- a basis of even vectors
  let b : g.HomogeneousBasis (Fin (Module.finrank K L)) :=
    ⟨Module.finBasis K L, fun _ => 0, fun i => Okubo.mem_part_zero hodd _⟩
  have hdeg : ∀ i, b.degree i = 0 := fun _ => rfl
  refine ⟨a, t / 3 - a, fun x y => ?_, Module.finrank K L, b, fun x y => ?_⟩
  · rw [LieSuper.supertrace_eq_trace_of_even g.part g.isCompl (Okubo.mem_part_zero hodd)]
    exact (ht x y).trans (by ring)
  · have h2 := Okubo.rung_rung_add hodd h b hdeg ht hc x y
    have hΩ := Okubo.rung_casimirTensor hodd h b hdeg ht
    rw [Okubo.superSwap_tmul hodd]
    generalize x ⊗ₜ[K] y + y ⊗ₜ[K] x = S at h2 ⊢
    have h2' : rung g B b (rung g B b S) = (2 * ((3 * a ^ 2 - t * a) / 2) / 3 * B x y) •
        casimirTensor B b.basis - (t / 3) • rung g B b S +
          (2 * ((3 * a ^ 2 - t * a) / 2) / 3) • S := by
      rw [← h2]
      abel
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.pow_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, Module.End.one_apply]
    rw [h2', map_add, map_sub, map_smul, map_smul, map_smul, hΩ, h2']
    module

end LieSuperalgebraB
