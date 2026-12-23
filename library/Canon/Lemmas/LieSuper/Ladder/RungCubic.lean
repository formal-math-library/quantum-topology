import Canon.Lemmas.LieSuper.Ladder.RungCalc
import Canon.Lemmas.LieSuper.Ladder.RungPower

/-!
# The ladder operators from a cubic relation of the rung

Let `g` be a Lie superalgebra metrized by a form `B`, with Killing form `2 t B`, and let `H` be
its rung operator on `g ⊗ g`, `τ` the graded exchange of the factors and `Ω` the Casimir tensor.
When `H` satisfies a cubic relation `(H³ - e₁ H² + e₂ H - e₃) (1 + τ) = 2 κ Π`, where
`Π (x ⊗ y) = B(x, y) Ω`, the ladder operators of `ad z`, for an even `z`, are the multiples
`ladderConst t e₁ e₂ e₃ κ k • ad z`.

The proof computes the partial supertrace `M_k` over the first factor of `(ad z ⊗ 1) ∘ H ^ k`,
which is the ladder operator up to the sign `(-1)^(k+1)`. On the antisymmetric tensors the Jacobi
identity gives `H (1 - τ) = -δ μ`, where `μ` is the bracket and `δ u = ∑ c, [u, d c] ⊗ b c`, and
`μ δ = 2 t`, so `H ^ (k + 1) (1 - τ) = (-t) ^ k H (1 - τ)`; on the symmetric tensors the cubic
relation and `H Ω = -2 t Ω` give a linear recursion of order three.

## Main definitions

* `LieSuperalgebraB.RungCalc.casimirBracket`: the map `δ`.
* `LieSuperalgebraB.RungCalc.partialSupertrace`: the partial supertrace over the first factor of
  `(X ⊗ 1) ∘ F` for an operator `F` on `g ⊗ g`.

## Main results

* `LieSuperalgebraB.RungCalc.rung_comp_one_sub_superSwap`: `H (1 - τ) = -δ μ`.
* `LieSuperalgebraB.RungCalc.rung_pow_succ_comp_one_sub_superSwap`: the powers of the rung on
  the antisymmetric tensors.
* `LieSuperalgebraB.RungCalc.rung_casimirTensor`: `H Ω = -2 t Ω`.
* `LieSuperalgebraB.RungCalc.partialSupertrace_rung_pow_eq`: the partial supertrace of
  `(ad z ⊗ 1) ∘ H ^ k`.
* `LieSuperalgebraB.ladderOp_eq_of_hasRungCubic`: the ladder operators of `ad z`.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

namespace RungCalc

/-- The map `u ↦ ∑ c, [u, d c] ⊗ b c`: the adjoint action of `u` on the first factor of the
Casimir tensor. -/
def casimirBracket (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) : L →ₗ[K] L ⊗[K] L :=
  ∑ c, (TensorProduct.mk K L L).flip (b.basis c) ∘ₗ g.bracket.flip (dualVec B b.basis c)

/-- The value of `casimirBracket` on a vector. -/
theorem casimirBracket_apply (b : g.HomogeneousBasis ι) (u : L) :
    casimirBracket g B b u = ∑ c, g.bracket u (dualVec B b.basis c) ⊗ₜ[K] b.basis c := by
  rw [casimirBracket, LinearMap.sum_apply]
  rfl

section Operators

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)

include h

/-- The rung operator on the tensor of two homogeneous elements, with both brackets moved to
the first factor. -/
theorem rung_tmul_eq_neg_sum {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    rung g B b (x ⊗ₜ[K] y) =
      -∑ c, g.bracket x (g.bracket y (dualVec B b.basis c)) ⊗ₜ[K] b.basis c := by
  rw [rung_tmul B b hx y]
  have key := sum_bracket_dual h b ((TensorProduct.mk K L L).comp (g.bracket x)) (fun _ => 1) hy
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, one_smul, one_mul] at key
  rw [key, neg_neg]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bracket_swap (dual_mem h b c) hx, bracket_swap (b.mem_part c) hy, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul, smul_smul]
  congr 1
  rcases zmod_two (b.degree c) with e | e <;> rcases zmod_two i with rfl | rfl <;>
    rcases zmod_two j with rfl | rfl <;> simp [e, ksgn]

/-- The rung operator on the antisymmetric tensors: it factors through the bracket. -/
theorem rung_comp_one_sub_superSwap :
    rung g B b ∘ₗ (LinearMap.id - superSwap g) =
      -(casimirBracket g B b ∘ₗ TensorProduct.lift g.bracket) := by
  refine tensor_ext (g := g) fun i j x y hx hy => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, superSwap_tmul g hx hy,
    map_sub, map_smul, rung_tmul_eq_neg_sum h b hx hy, rung_tmul_eq_neg_sum h b hy hx,
    LinearMap.neg_apply, LinearMap.comp_apply, TensorProduct.lift.tmul, casimirBracket_apply,
    smul_neg, sub_neg_eq_add, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bracket_bracket hx hy, TensorProduct.sub_tmul, TensorProduct.smul_tmul']
  abel

/-- The tensor `∑ c, [u, d c] ⊗ b c` is antisymmetric. -/
theorem superSwap_casimirBracket (u : L) :
    superSwap g (casimirBracket g B b u) = -casimirBracket g B b u := by
  have hlin : superSwap g ∘ₗ casimirBracket g B b = -casimirBracket g B b := by
    refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun i u hu => ?_
    have e1 : ∀ c, superSwap g (g.bracket u (dualVec B b.basis c) ⊗ₜ[K] b.basis c) =
        ksgn K (i + b.degree c) (b.degree c) •
          (b.basis c ⊗ₜ[K] g.bracket u (dualVec B b.basis c)) := fun c =>
      superSwap_tmul g (g.bracket_mem _ _ _ _ hu (dual_mem h b c)) (b.mem_part c)
    have key1 := sum_bracket_dual h b (TensorProduct.mk K L L).flip
      (fun a => ksgn K (i + a) a) hu
    have key2 := sum_dual_symm h b ((TensorProduct.mk K L L).comp (g.bracket u)) (fun _ => 1)
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply] at key1
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, one_smul, one_mul] at key2
    rw [LinearMap.comp_apply, LinearMap.neg_apply, casimirBracket_apply, map_sum,
      Finset.sum_congr rfl fun c _ => e1 c, key1, key2]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rcases zmod_two (b.degree c) with e | e <;> rcases zmod_two i with rfl | rfl <;>
      simp [e, ksgn]
  exact congrArg (fun f : L →ₗ[K] L ⊗[K] L => f u) hlin

variable {t : K} (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)

include ht

/-- The bracket of the tensor `∑ c, [u, d c] ⊗ b c` is `2 t u`. -/
theorem lift_bracket_casimirBracket (u : L) :
    TensorProduct.lift g.bracket (casimirBracket g B b u) = (2 * t) • u := by
  rw [casimirBracket_apply, map_sum]
  simp only [TensorProduct.lift.tmul]
  exact sum_bracket_bracket_dual h b ht u

/-- The rung operator multiplies the tensor `∑ c, [u, d c] ⊗ b c` by `-t`. -/
theorem rung_casimirBracket (h2 : (2 : K) ≠ 0) (u : L) :
    rung g B b (casimirBracket g B b u) = -(t • casimirBracket g B b u) := by
  have h1 := congrArg (fun f : L ⊗[K] L →ₗ[K] L ⊗[K] L => f (casimirBracket g B b u))
    (rung_comp_one_sub_superSwap h b)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    superSwap_casimirBracket h b, LinearMap.neg_apply, lift_bracket_casimirBracket h b ht,
    map_smul, sub_neg_eq_add, map_add] at h1
  have h3 : (2 : K) • (rung g B b (casimirBracket g B b u) + t • casimirBracket g B b u) = 0 := by
    rw [smul_add, two_smul, h1]
    module
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h3).resolve_left h2)

/-- The powers of the rung operator on the tensor `∑ c, [u, d c] ⊗ b c`. -/
theorem rung_pow_casimirBracket (h2 : (2 : K) ≠ 0) (k : ℕ) (u : L) :
    (rung g B b ^ k) (casimirBracket g B b u) = (-t) ^ k • casimirBracket g B b u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, rung_casimirBracket h b ht h2, map_neg, map_smul, ih,
      smul_smul, pow_succ]
    module

/-- The powers of the rung operator on the antisymmetric tensors. -/
theorem rung_pow_succ_comp_one_sub_superSwap (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (rung g B b ^ (k + 1)) ∘ₗ (LinearMap.id - superSwap g) =
      (-t) ^ k • (rung g B b ∘ₗ (LinearMap.id - superSwap g)) := by
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, rung_comp_one_sub_superSwap h b]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg,
    rung_pow_casimirBracket h b ht h2, smul_neg]

omit ht in
/-- The rung operator multiplies the Casimir tensor by `-2 t`. -/
theorem rung_casimirTensor
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    rung g B b (casimirTensor B b.basis) = -((2 * t) • casimirTensor B b.basis) := by
  rw [casimirTensor, map_sum,
    Finset.sum_congr rfl fun c _ => rung_tmul_eq_neg_sum h b (dual_mem h b c) (b.mem_part c),
    Finset.sum_neg_distrib, Finset.sum_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← TensorProduct.sum_tmul, sum_dual_bracket_bracket h b ht, TensorProduct.smul_tmul']

/-- The powers of the rung operator on the Casimir tensor. -/
theorem rung_pow_casimirTensor (k : ℕ) :
    (rung g B b ^ k) (casimirTensor B b.basis) = (-2 * t) ^ k • casimirTensor B b.basis := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, rung_casimirTensor h b ht, map_neg, map_smul, ih,
      smul_smul, pow_succ]
    module

omit h ht in
/-- The cubic relation of the rung operator as an identity of operators on `g ⊗ g`. -/
theorem hasRungCubic_comp {e₁ e₂ e₃ κ : K} (hcub : g.HasRungCubic B b e₁ e₂ e₃ κ) :
    (rung g B b ^ 3 - e₁ • rung g B b ^ 2 + e₂ • rung g B b - e₃ • 1) ∘ₗ
        (LinearMap.id + superSwap g) =
      (2 * κ) • (TensorProduct.lift B).smulRight (casimirTensor B b.basis) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hcub x y,
    LinearMap.smul_apply, LinearMap.smulRight_apply, TensorProduct.lift.tmul, smul_smul]

/-- The recursion for the powers of the rung operator on the symmetric tensors that the cubic
relation gives. -/
theorem rung_pow_add_three_comp {e₁ e₂ e₃ κ : K} (hcub : g.HasRungCubic B b e₁ e₂ e₃ κ)
    (k : ℕ) :
    (rung g B b ^ (k + 3)) ∘ₗ (LinearMap.id + superSwap g) =
      e₁ • ((rung g B b ^ (k + 2)) ∘ₗ (LinearMap.id + superSwap g)) -
        e₂ • ((rung g B b ^ (k + 1)) ∘ₗ (LinearMap.id + superSwap g)) +
        e₃ • ((rung g B b ^ k) ∘ₗ (LinearMap.id + superSwap g)) +
        (2 * κ * (-2 * t) ^ k) • (TensorProduct.lift B).smulRight (casimirTensor B b.basis) := by
  refine LinearMap.ext fun v => ?_
  have hq := congrArg (fun f : Module.End K (L ⊗[K] L) => f v) (hasRungCubic_comp b hcub)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.smulRight_apply] at hq ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = v + superSwap g v := ⟨_, rfl⟩
  rw [← hu] at hq ⊢
  have hk := congrArg (rung g B b ^ k) hq
  simp only [map_sub, map_add, map_smul, rung_pow_casimirTensor h b ht,
    ← Module.End.mul_apply, ← pow_add, ← pow_succ] at hk
  rw [smul_smul, smul_smul] at hk
  linear_combination (norm := module) hk

end Operators

/-- The partial supertrace over the first factor of `g ⊗ g`, twisted by an endomorphism `X` of
`g`: it sends an operator `F` on `g ⊗ g` to the operator on `g` that sends `y` to the sum over
the basis of `(-1)^|b p| (coord p ∘ X ⊗ 1) (F (b p ⊗ y))`. -/
def partialSupertrace (b : g.HomogeneousBasis ι) (X : Module.End K L) :
    Module.End K (L ⊗[K] L) →ₗ[K] Module.End K L where
  toFun F := ∑ p, (-1 : K) ^ (b.degree p).val •
    ((TensorProduct.lid K L).toLinearMap ∘ₗ
      TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id ∘ₗ
        F ∘ₗ TensorProduct.mk K L L (b.basis p))
  map_add' F G := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, smul_add, Finset.sum_add_distrib]
  map_smul' a F := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply, Finset.smul_sum,
      smul_comm a]

section Values

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)

omit [DecidableEq ι] in
/-- The value of the partial supertrace on a vector. -/
theorem partialSupertrace_apply (X : Module.End K L) (F : Module.End K (L ⊗[K] L)) (y : L) :
    partialSupertrace b X F y = ∑ p, (-1 : K) ^ (b.degree p).val •
      TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id
        (F (b.basis p ⊗ₜ[K] y))) := by
  simp only [partialSupertrace, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply]

include h

/-- The contraction of the first factor of a pure tensor with a coordinate of the basis. -/
theorem lid_map_coord_tmul (X : Module.End K L) (p : ι) (u v : L) :
    TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id (u ⊗ₜ[K] v)) =
      B (X u) (dualVec B b.basis p) • v := by
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
    Module.Basis.coord_apply, repr_eq h b, LinearMap.id_apply]

/-- The partial supertrace of the identity is the supertrace times the identity. -/
theorem partialSupertrace_one (X : Module.End K L) :
    partialSupertrace b X 1 = g.supertrace X • LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  rw [partialSupertrace_apply, LinearMap.smul_apply, LinearMap.id_apply, supertrace_eq_sum h b,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Module.End.one_apply, lid_map_coord_tmul h b, neg_one_pow_val, smul_smul]

/-- The partial supertrace of the graded exchange, twisted by an even endomorphism, is this
endomorphism. -/
theorem partialSupertrace_superSwap {X : Module.End K L} (hX : IsDeg g X 0) :
    partialSupertrace b X (superSwap g) = X := by
  refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun j y hy => ?_
  have hU : X y ∈ g.part j := by
    have := hX j y hy
    rwa [add_zero] at this
  have e1 : ∀ p, (-1 : K) ^ (b.degree p).val •
      TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id
        (superSwap g (b.basis p ⊗ₜ[K] y))) =
      (ksgn K (b.degree p) (b.degree p) * ksgn K (b.degree p) j *
        B (X y) (dualVec B b.basis p)) • b.basis p := fun p => by
    rw [superSwap_tmul g (b.mem_part p) hy, map_smul, map_smul, lid_map_coord_tmul h b,
      neg_one_pow_val, smul_smul, smul_smul]
  have key := sum_coord_smul h b hU (fun a => ksgn K a a * ksgn K a j)
  beta_reduce at key
  rw [partialSupertrace_apply, Finset.sum_congr rfl fun p _ => e1 p, key, ksgn_mul_self,
    one_smul]

include b in
/-- The supertrace of the adjoint action of an element vanishes. -/
theorem supertrace_bracket (h2 : (2 : K) ≠ 0) (z : L) : g.supertrace (g.bracket z) = 0 := by
  have e1 : ∀ c, ksgn K (b.degree c) (b.degree c) *
      B (g.bracket z (b.basis c)) (dualVec B b.basis c) =
      B z (ksgn K (b.degree c) (b.degree c) • g.bracket (b.basis c) (dualVec B b.basis c)) :=
    fun c => by rw [h.invariant, map_smul, smul_eq_mul]
  have key := sum_dual_symm h b g.bracket (fun _ => 1)
  simp only [one_smul, one_mul] at key
  have e2 : ∑ c, g.bracket (dualVec B b.basis c) (b.basis c) =
      -∑ c, ksgn K (b.degree c) (b.degree c) • g.bracket (b.basis c) (dualVec B b.basis c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => bracket_swap (dual_mem h b c) (b.mem_part c)
  have e3 : (2 : K) • ∑ c, ksgn K (b.degree c) (b.degree c) •
      g.bracket (b.basis c) (dualVec B b.basis c) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← key]
    rw [e2, neg_add_cancel]
  rw [supertrace_eq_sum h b, Finset.sum_congr rfl fun c _ => e1 c, ← map_sum,
    (smul_eq_zero.mp e3).resolve_left h2, map_zero]

/-- The partial supertrace, twisted by `ad z` for an even `z`, of the projection to the Casimir
tensor along the form is `-ad z`. -/
theorem partialSupertrace_smulRight_casimirTensor {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z)
        ((TensorProduct.lift B).smulRight (casimirTensor B b.basis)) = -g.bracket z := by
  refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun j y hy => ?_
  have hU : g.bracket z y ∈ g.part j := by
    have := g.bracket_mem _ _ _ _ hz hy
    rwa [zero_add] at this
  have e1 : ∀ p, (-1 : K) ^ (b.degree p).val •
      TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ g.bracket z) LinearMap.id
        (((TensorProduct.lift B).smulRight (casimirTensor B b.basis)) (b.basis p ⊗ₜ[K] y))) =
      ∑ c, (B (g.bracket z (dualVec B b.basis c))
        ((ksgn K (b.degree p) (b.degree p) * B (b.basis p) y) • dualVec B b.basis p)) •
          b.basis c := fun p => by
    rw [LinearMap.smulRight_apply, TensorProduct.lift.tmul, map_smul, map_smul, casimirTensor,
      map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lid_map_coord_tmul h b, neg_one_pow_val, smul_smul, smul_smul, map_smul, smul_eq_mul]
  have e2 : ∀ c, ∑ p, (B (g.bracket z (dualVec B b.basis c))
      ((ksgn K (b.degree p) (b.degree p) * B (b.basis p) y) • dualVec B b.basis p)) •
        b.basis c =
      -(ksgn K j j • ((ksgn K (b.degree c) j * B (g.bracket z y) (dualVec B b.basis c)) •
        b.basis c)) := fun c => by
    rw [← Finset.sum_smul, ← map_sum, sum_form_smul_dual h b hy (fun a => ksgn K a a), map_smul,
      smul_eq_mul, form_bracket_left h hz (dual_mem h b c), form_symm h (dual_mem h b c) hU,
      ksgn_comm (R := K) 0, ksgn_zero_right, one_mul, mul_neg, neg_smul, mul_smul]
  have key := sum_coord_smul h b hU (fun a => ksgn K a j)
  beta_reduce at key
  rw [partialSupertrace_apply, LinearMap.neg_apply, Finset.sum_congr rfl fun p _ => e1 p,
    Finset.sum_comm, Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_neg_distrib,
    ← Finset.smul_sum, key, smul_smul, ksgn_mul_self, one_smul]

variable {t : K} (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)

include ht

/-- The partial supertrace, twisted by `ad z` for an even `z`, of the rung operator after the
graded exchange is `t • ad z`. -/
theorem partialSupertrace_rung_comp_superSwap (h2 : (2 : K) ≠ 0) {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) (rung g B b ∘ₗ superSwap g) = t • g.bracket z := by
  refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun j y hy => ?_
  have e1 : ∀ p, (-1 : K) ^ (b.degree p).val •
      TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ g.bracket z) LinearMap.id
        ((rung g B b ∘ₗ superSwap g) (b.basis p ⊗ₜ[K] y))) =
      ∑ c, (ksgn K (b.degree c) j * (ksgn K (b.degree p) (b.degree p) * ksgn K (b.degree p) j *
        B (g.bracket z (g.bracket (dualVec B b.basis c) y)) (dualVec B b.basis p))) •
          g.bracket (b.basis c) (b.basis p) := fun p => by
    rw [LinearMap.comp_apply, superSwap_tmul g (b.mem_part p) hy, map_smul, rung_tmul B b hy,
      map_smul, map_smul, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, lid_map_coord_tmul h b, neg_one_pow_val, smul_smul, smul_smul,
      smul_smul]
    congr 1
    ring
  have e2 : ∀ c, ∑ p, (ksgn K (b.degree c) j * (ksgn K (b.degree p) (b.degree p) *
      ksgn K (b.degree p) j *
        B (g.bracket z (g.bracket (dualVec B b.basis c) y)) (dualVec B b.basis p))) •
          g.bracket (b.basis c) (b.basis p) =
      ksgn K (b.degree c) (b.degree c) •
        g.bracket (b.basis c) (g.bracket z (g.bracket (dualVec B b.basis c) y)) := fun c => by
    have hU : g.bracket z (g.bracket (dualVec B b.basis c) y) ∈ g.part (b.degree c + j) := by
      have := g.bracket_mem _ _ _ _ hz (g.bracket_mem _ _ _ _ (dual_mem h b c) hy)
      rwa [zero_add] at this
    have key := sum_coord_smul h b hU (fun a => ksgn K a a * ksgn K a j)
    beta_reduce at key
    have e3 : ∑ p, (ksgn K (b.degree c) j * (ksgn K (b.degree p) (b.degree p) *
        ksgn K (b.degree p) j *
          B (g.bracket z (g.bracket (dualVec B b.basis c) y)) (dualVec B b.basis p))) •
            g.bracket (b.basis c) (b.basis p) =
        ksgn K (b.degree c) j • g.bracket (b.basis c) (∑ p, (ksgn K (b.degree p) (b.degree p) *
          ksgn K (b.degree p) j *
            B (g.bracket z (g.bracket (dualVec B b.basis c) y)) (dualVec B b.basis p)) •
              b.basis p) := by
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [e3, key, map_smul, smul_smul]
    congr 1
    rcases zmod_two (b.degree c) with e | e <;> rcases zmod_two j with rfl | rfl <;>
      simp [e, ksgn]
  have key2 := sum_dual_symm h b (g.bracket.compl₂ (g.bracket z ∘ₗ g.bracket.flip y))
    (fun _ => 1)
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, one_smul,
    one_mul] at key2
  rw [partialSupertrace_apply, LinearMap.smul_apply, ← sum_dual_even_bracket h b ht h2 hz y,
    Finset.sum_congr rfl fun p _ => e1 p, Finset.sum_comm, Finset.sum_congr rfl fun c _ => e2 c,
    key2]

omit ht in
/-- The ladder operator with one rung on `ad z` for an even `z`. -/
theorem ladderOp_one_bracket
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) {z : L}
    (hz : z ∈ g.part 0) : ladderOp g B b 1 (g.bracket z) = (2 * t) • g.bracket z := by
  refine LinearMap.ext fun y => ?_
  have e1 : ∀ a, (2 * t * B z (b.basis a)) • g.bracket (dualVec B b.basis a) y =
      g.bracket ((2 * t * B (b.basis a) z) • dualVec B b.basis a) y := fun a => by
    rw [form_symm h hz (b.mem_part a), ksgn_comm, ksgn_zero_right, one_mul, map_smul,
      LinearMap.smul_apply]
  have key := sum_form_smul_dual h b hz (fun _ => 2 * t)
  simp only [ladderOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ht]
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← LinearMap.sum_apply, ← map_sum, key, map_smul,
    LinearMap.smul_apply]

/-- The ladder operator with two rungs on `ad z` for an even `z`. -/
theorem ladderOp_two_bracket (h2 : (2 : K) ≠ 0) {z : L} (hz : z ∈ g.part 0) :
    ladderOp g B b 2 (g.bracket z) = t ^ 2 • g.bracket z := by
  refine LinearMap.ext fun y => ?_
  have e1 : ∀ a c, g.supertrace ((g.bracket z ∘ₗ g.bracket (b.basis a)) ∘ₗ
      g.bracket (b.basis c)) = -t * B (b.basis a) (g.bracket z (b.basis c)) := fun a c => by
    have hzc : g.bracket z (b.basis c) ∈ g.part (b.degree c) := by
      have := g.bracket_mem _ _ _ _ hz (b.mem_part c)
      rwa [zero_add] at this
    rw [LinearMap.comp_assoc, supertrace_bracket_three h b ht h2 hz (b.mem_part a)
      (b.mem_part c), bracket_swap (b.mem_part a) (b.mem_part c), map_neg, map_smul,
      smul_eq_mul, ← h.invariant, form_symm h hzc (b.mem_part a)]
    linear_combination (-(t * B (b.basis a) (g.bracket z (b.basis c)))) *
      ksgn_mul_self (R := K) (b.degree a) (b.degree c) -
      (t * ksgn K (b.degree a) (b.degree c) * B (b.basis a) (g.bracket z (b.basis c))) *
        (ksgn_comm (R := K) (b.degree c) (b.degree a))
  have e2 : ∀ c, ∑ a, (-t * B (b.basis a) (g.bracket z (b.basis c))) •
      g.bracket (dualVec B b.basis c) (g.bracket (dualVec B b.basis a) y) =
      -(t • g.bracket (dualVec B b.basis c) (g.bracket (g.bracket z (b.basis c)) y)) :=
    fun c => by
    have hzc : g.bracket z (b.basis c) ∈ g.part (b.degree c) := by
      have := g.bracket_mem _ _ _ _ hz (b.mem_part c)
      rwa [zero_add] at this
    have key := sum_form_smul_dual h b hzc (fun _ => -t)
    have e3 : ∑ a, (-t * B (b.basis a) (g.bracket z (b.basis c))) •
        g.bracket (dualVec B b.basis c) (g.bracket (dualVec B b.basis a) y) =
        g.bracket (dualVec B b.basis c) (g.bracket (∑ a,
          (-t * B (b.basis a) (g.bracket z (b.basis c))) • dualVec B b.basis a) y) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e3, key, map_smul, LinearMap.smul_apply, map_smul, neg_smul]
  simp only [ladderOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, e1]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_neg_distrib,
    ← Finset.smul_sum, sum_dual_bracket_bracket_even h b ht h2 hz, smul_neg, neg_neg, smul_smul,
    sq]

end Values

section Ladder

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {t e₁ e₂ e₃ κ : K}

include h

/-- The partial supertrace of a power of the rung operator, twisted by `ad z` for an even `z`,
is the ladder operator up to the sign `(-1)^(k+1)`. -/
theorem partialSupertrace_rung_pow (k : ℕ) {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) (rung g B b ^ k) =
      (-1 : K) ^ (k + 1) • ladderOp g B b k (g.bracket z) := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.smul_apply, ladderOp_eq_sum_rung h b k hz y, ← partialSupertrace_apply,
    smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

variable (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)

include ht

/-- The partial supertrace of the rung operator, twisted by `ad z` for an even `z`. -/
theorem partialSupertrace_rung {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) (rung g B b) = (2 * t) • g.bracket z := by
  have h1 := partialSupertrace_rung_pow h b 1 hz
  rwa [pow_one, ladderOp_one_bracket h b ht hz, smul_smul, neg_one_sq, one_mul] at h1

/-- The partial supertrace of the square of the rung operator, twisted by `ad z` for an even
`z`. -/
theorem partialSupertrace_rung_sq (h2 : (2 : K) ≠ 0) {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) (rung g B b ^ 2) = -(t ^ 2 • g.bracket z) := by
  have h1 := partialSupertrace_rung_pow h b 2 hz
  rw [ladderOp_two_bracket h b ht h2 hz] at h1
  rw [h1]
  module

/-- The partial supertrace of the powers of the rung operator on the antisymmetric tensors,
twisted by `ad z` for an even `z`. -/
theorem partialSupertrace_rung_pow_comp_sub (h2 : (2 : K) ≠ 0) (k : ℕ) {z : L}
    (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) ((rung g B b ^ k) ∘ₗ (LinearMap.id - superSwap g)) =
      -((-t) ^ k • g.bracket z) := by
  cases k with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_comp, map_sub, ← Module.End.one_eq_id,
      partialSupertrace_one h b, supertrace_bracket h b h2, zero_smul,
      partialSupertrace_superSwap h b (isDeg_bracket hz), zero_sub, pow_zero, one_smul]
  | succ k =>
    rw [rung_pow_succ_comp_one_sub_superSwap h b ht h2 k, map_smul, LinearMap.comp_sub,
      LinearMap.comp_id, map_sub, partialSupertrace_rung h b ht hz,
      partialSupertrace_rung_comp_superSwap h b ht h2 hz, pow_succ]
    module

/-- The partial supertrace of the powers of the rung operator on the symmetric tensors, twisted
by `ad z` for an even `z`, when the rung operator satisfies a cubic relation. -/
theorem partialSupertrace_rung_pow_comp_add [CharZero K]
    (hcub : g.HasRungCubic B b e₁ e₂ e₃ κ) (k : ℕ) {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) ((rung g B b ^ k) ∘ₗ (LinearMap.id + superSwap g)) =
      (2 * ladderSym t e₁ e₂ e₃ κ k) • g.bracket z := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hsplit : ∀ m, partialSupertrace b (g.bracket z)
      ((rung g B b ^ m) ∘ₗ (LinearMap.id + superSwap g)) =
      (2 : K) • partialSupertrace b (g.bracket z) (rung g B b ^ m) +
        (-t) ^ m • g.bracket z := by
    intro m
    have e : (rung g B b ^ m) ∘ₗ (LinearMap.id + superSwap g) =
        (2 : K) • rung g B b ^ m - (rung g B b ^ m) ∘ₗ (LinearMap.id - superSwap g) := by
      rw [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_id]
      module
    rw [e, map_sub, map_smul, partialSupertrace_rung_pow_comp_sub h b ht h2 m hz,
      sub_neg_eq_add]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      rw [hsplit, pow_zero, partialSupertrace_one h b, supertrace_bracket h b h2, ladderSym]
      module
    | 1, _ =>
      rw [hsplit, pow_one, partialSupertrace_rung h b ht hz, ladderSym]
      module
    | 2, _ =>
      rw [hsplit, partialSupertrace_rung_sq h b ht h2 hz, ladderSym]
      module
    | k + 3, ih =>
      have r := congrArg (partialSupertrace b (g.bracket z))
        (rung_pow_add_three_comp h b ht hcub k)
      rw [map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
        ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega),
        partialSupertrace_smulRight_casimirTensor h b hz] at r
      rw [r, ladderSym]
      module

/-- The partial supertrace of the powers of the rung operator, twisted by `ad z` for an even
`z`, when the rung operator satisfies a cubic relation. -/
theorem partialSupertrace_rung_pow_eq [CharZero K] (hcub : g.HasRungCubic B b e₁ e₂ e₃ κ)
    (k : ℕ) {z : L} (hz : z ∈ g.part 0) :
    partialSupertrace b (g.bracket z) (rung g B b ^ k) =
      (ladderSym t e₁ e₂ e₃ κ k - (-t) ^ k / 2) • g.bracket z := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have e : (2 : K) • rung g B b ^ k = (rung g B b ^ k) ∘ₗ (LinearMap.id + superSwap g) +
      (rung g B b ^ k) ∘ₗ (LinearMap.id - superSwap g) := by
    rw [LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_id]
    module
  have e2 := congrArg (partialSupertrace b (g.bracket z)) e
  rw [map_smul, map_add, partialSupertrace_rung_pow_comp_add h b ht hcub k hz,
    partialSupertrace_rung_pow_comp_sub h b ht h2 k hz] at e2
  have e3 : (2 : K) • (partialSupertrace b (g.bracket z) (rung g B b ^ k) -
      (ladderSym t e₁ e₂ e₃ κ k - (-t) ^ k / 2) • g.bracket z) = 0 := by
    rw [smul_sub, e2]
    module
  exact sub_eq_zero.mp ((smul_eq_zero.mp e3).resolve_left h2)

end Ladder

end RungCalc

/-- **The ladder operators of a Lie superalgebra whose rung satisfies a cubic relation.** Let
`g` be metrized by `B`, with Killing form `2 t B`, and let its rung operator `H` satisfy
`(H³ - e₁ H² + e₂ H - e₃) (x ⊗ y ± y ⊗ x) = 2 κ B(x, y) Ω` on the symmetric tensors. Then for an
even `z` the ladder operator with `k` rungs of `ad z` is `ad z` times the scalar `ladderConst`,
the solution of the linear recursion of order three given by the cubic relation. -/
theorem ladderOp_eq_of_hasRungCubic [CharZero K] (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {t e₁ e₂ e₃ κ : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)
    (hcub : g.HasRungCubic B b e₁ e₂ e₃ κ) (k : ℕ) {z : L} (hz : z ∈ g.part 0) (y : L) :
    ladderOp g B b k (g.bracket z) y = ladderConst t e₁ e₂ e₃ κ k • g.bracket z y := by
  have h1 := RungCalc.partialSupertrace_rung_pow h b k hz
  rw [RungCalc.partialSupertrace_rung_pow_eq h b ht hcub k hz] at h1
  have h3 : ladderOp g B b k (g.bracket z) = ladderConst t e₁ e₂ e₃ κ k • g.bracket z := by
    have h4 := congrArg (fun f : Module.End K L => (-1 : K) ^ (k + 1) • f) h1
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h4
    rw [← h4, ladderConst]
  rw [h3, LinearMap.smul_apply]

end LieSuperalgebraB
