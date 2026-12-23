import Canon.Lemmas.LieSuper.Ladder.Defs
import Canon.Lemmas.LieSuper.Duflo.OddTrace
import Canon.Lemmas.LieSuper.SuperTriangle

/-!
# The ladder operators through the powers of the rung

For a Lie superalgebra `g` with a homogeneous basis `b`, metrized by a form `B`, the ladder
operator `ladderOp g B b k (ad z)` of an even element `z` is, up to the sign `(-1)^(k+1)`, the
partial supertrace over the first factor of `(ad z ⊗ 1) ∘ H ^ k`, where `H` is the rung operator
on `g ⊗ g`. So the ladder operators are computed from the vectors `H ^ k (b p ⊗ y)`.

## Main results

* `LieSuperalgebraB.ladderOp_add`, `LieSuperalgebraB.ladderOp_smul`: the ladder operator is
  linear in the endomorphism.
* `LieSuperalgebraB.ladderOp_succ_dualVec`: the recursion for the ladder operators with the
  basis and the dual vectors exchanged.
* `LieSuperalgebraB.rungTrace`: the partial supertrace over the first factor of
  `(X ⊗ 1) ∘ H ^ k ∘ (Y ⊗ 1)`; `rungTrace_zero`, `rungTrace_succ`.
* `LieSuperalgebraB.rungTrace_eq_ladderOp`: for an even endomorphism `X` it is `(-1)^k` times
  the ladder operator of the adjoint of `Y ∘ X` for the form.
* `LieSuperalgebraB.ladderOp_eq_sum_rung`: the ladder operator of `ad z`, `z` even, through the
  powers of the rung.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

section Linear

/-- The ladder operator is additive in the endomorphism. -/
theorem ladderOp_add (b : g.HomogeneousBasis ι) (k : ℕ) (X Y : Module.End K L) :
    ladderOp g B b k (X + Y) = ladderOp g B b k X + ladderOp g B b k Y := by
  induction k generalizing X Y with
  | zero => simp only [ladderOp, map_add, add_smul]
  | succ k ih => simp only [ladderOp, LinearMap.add_comp, ih, Finset.sum_add_distrib]

/-- The ladder operator is homogeneous in the endomorphism. -/
theorem ladderOp_smul (b : g.HomogeneousBasis ι) (k : ℕ) (c : K) (X : Module.End K L) :
    ladderOp g B b k (c • X) = c • ladderOp g B b k X := by
  induction k generalizing X with
  | zero => simp only [ladderOp, map_smul, smul_eq_mul, mul_smul]
  | succ k ih => simp only [ladderOp, LinearMap.smul_comp, ih, Finset.smul_sum]

/-- The ladder operator of the opposite endomorphism. -/
theorem ladderOp_neg (b : g.HomogeneousBasis ι) (k : ℕ) (X : Module.End K L) :
    ladderOp g B b k (-X) = -ladderOp g B b k X := by
  rw [← neg_one_smul K X, ladderOp_smul, neg_one_smul]

/-- The ladder operator of a finite sum of endomorphisms. -/
theorem ladderOp_sum (b : g.HomogeneousBasis ι) (k : ℕ) {α : Type*} (s : Finset α)
    (X : α → Module.End K L) :
    ladderOp g B b k (∑ i ∈ s, X i) = ∑ i ∈ s, ladderOp g B b k (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ladderOp_smul (B := B) b k 0 (0 : Module.End K L)
    rwa [zero_smul, zero_smul] at h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ladderOp_add, ih]

/-- The recursion for the ladder operators with the vectors of the basis and their dual vectors
exchanged: `M_(k+1)(X)` is the sum over the basis of `(-1)^|b c| M_k(X ∘ ad (d c)) ∘ ad (b c)`.
This is the graded symmetry of the Casimir tensor. -/
theorem ladderOp_succ_dualVec (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (k : ℕ)
    (X : Module.End K L) :
    ladderOp g B b (k + 1) X = ∑ c, (-1 : K) ^ (b.degree c).val •
      (ladderOp g B b k (X ∘ₗ g.bracket (dualVec B b.basis c)) ∘ₗ g.bracket (b.basis c)) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have h1 : ∀ a, ladderOp g B b k (X ∘ₗ g.bracket (b.basis a)) ∘ₗ
      g.bracket (dualVec B b.basis a) = ∑ s, casimirMatrix B b.basis s a •
        (ladderOp g B b k (X ∘ₗ g.bracket (b.basis a)) ∘ₗ g.bracket (b.basis s)) := by
    intro a
    rw [dualVec, map_sum]
    simp only [map_smul]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => mul_smul_comm _ _ _)
  have h2 : ∀ c, ladderOp g B b k (X ∘ₗ g.bracket (dualVec B b.basis c)) ∘ₗ
      g.bracket (b.basis c) = ∑ s, casimirMatrix B b.basis s c •
        (ladderOp g B b k (X ∘ₗ g.bracket (b.basis s)) ∘ₗ g.bracket (b.basis c)) := by
    intro c
    have e : X ∘ₗ g.bracket (dualVec B b.basis c) =
        ∑ s, casimirMatrix B b.basis s c • (X ∘ₗ g.bracket (b.basis s)) := by
      rw [dualVec, map_sum]
      simp only [map_smul]
      exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => mul_smul_comm _ _ _)
    rw [e, ladderOp_sum]
    simp only [ladderOp_smul]
    exact (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => smul_mul_assoc _ _ _)
  rw [ladderOp]
  simp only [h1, h2, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  by_cases hsa : b.degree a = b.degree s
  · rw [casimirMatrix_symm h b.mem_part hG a s, hsa, neg_one_pow_val]
  · rw [casimirMatrix_eq_zero h b.mem_part hG hsa,
      casimirMatrix_eq_zero h b.mem_part hG (Ne.symm hsa), mul_zero]

end Linear

section RungTrace

/-- The partial supertrace over the first factor of `(X ⊗ 1) ∘ H ^ k ∘ (Y ⊗ 1)`, where `H` is
the rung operator of `g` on `g ⊗ g`: the endomorphism that sends `y` to the sum over the basis
of `(-1)^|b p| (coord p ∘ X ⊗ 1) (H ^ k (Y (b p) ⊗ y))`. -/
def rungTrace (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) (k : ℕ) (X Y : Module.End K L) : Module.End K L :=
  ∑ p, (-1 : K) ^ (b.degree p).val •
    ((TensorProduct.lid K L).toLinearMap ∘ₗ
      TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id ∘ₗ
        (rung g B b ^ k) ∘ₗ TensorProduct.mk K L L (Y (b.basis p)))

/-- The value of the partial supertrace on a vector. -/
theorem rungTrace_apply (b : g.HomogeneousBasis ι) (k : ℕ) (X Y : Module.End K L) (y : L) :
    rungTrace g B b k X Y y = ∑ p, (-1 : K) ^ (b.degree p).val •
      TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ X) LinearMap.id
        ((rung g B b ^ k) (Y (b.basis p) ⊗ₜ[K] y))) := by
  simp only [rungTrace, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.mk_apply]

/-- With no rung the partial supertrace is the supertrace of `X ∘ Y` times the identity. -/
theorem rungTrace_zero (b : g.HomogeneousBasis ι) (X Y : Module.End K L) :
    rungTrace g B b 0 X Y = g.supertrace (X * Y) • LinearMap.id := by
  ext y
  rw [rungTrace_apply, LinearMap.smul_apply, LinearMap.id_apply, supertrace_eq_sum_repr b,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_zero, Module.End.one_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.id_apply, neg_one_pow_val,
    smul_smul, Module.End.mul_apply]

/-- One more rung: the partial supertrace of `(X ⊗ 1) ∘ H ^ (k + 1) ∘ (Y ⊗ 1)` is the sum over
the basis of the partial supertraces of `(X ⊗ 1) ∘ H ^ k ∘ (ad (d c) ∘ P^|b c| ∘ Y ⊗ 1)`
composed with `ad (b c)`. -/
theorem rungTrace_succ (b : g.HomogeneousBasis ι) (k : ℕ) (X Y : Module.End K L) :
    rungTrace g B b (k + 1) X Y = ∑ c, rungTrace g B b k X
      (g.bracket (dualVec B b.basis c) ∘ₗ (g.parityOperator ^ (b.degree c).val) ∘ₗ Y) ∘ₗ
        g.bracket (b.basis c) := by
  ext y
  simp only [rungTrace_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  rw [pow_succ, Module.End.mul_apply]
  simp only [rung, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum, LinearMap.comp_apply]

end RungTrace

section Adjoint

variable [FiniteDimensional K L]

/-- The adjoint for the form of the adjoint action of a homogeneous element `z` of degree `i`
is `-ad z ∘ P^i`, where `P` is the parity operator. -/
theorem formAdjoint_bracket_of_mem (h : g.IsMetrized B) {i : ZMod 2} {z : L}
    (hz : z ∈ g.part i) :
    LieSuper.formAdjoint B h.nondegenerate (g.bracket z) =
      -(g.bracket z * g.parityOperator ^ i.val) := by
  refine LieSuper.formAdjoint_eq B h.nondegenerate fun x y => ?_
  rw [← LieSuper.bracket_flip_eq_neg g hz, LinearMap.flip_apply]
  exact h.invariant x z y

/-- The powers of the parity operator are their own adjoints for the form. -/
theorem formAdjoint_parityOperator_pow (h : g.IsMetrized B) (i : ZMod 2) :
    LieSuper.formAdjoint B h.nondegenerate (g.parityOperator ^ i.val) =
      g.parityOperator ^ i.val := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, LieSuper.formAdjoint_one]
  · rw [ZMod.val_one, pow_one,
      LieSuper.formAdjoint_parityOperator g.part g.isCompl B h.nondegenerate h.even]

omit [FiniteDimensional K L] in
/-- Conjugation of the adjoint action of a homogeneous element of degree `i` by the `i`-th power
of the parity operator multiplies it by `(-1)^i`. -/
theorem parityOperator_pow_mul_bracket_mul {i : ZMod 2} {z : L} (hz : z ∈ g.part i) :
    g.parityOperator ^ i.val * (g.bracket z * g.parityOperator ^ i.val) =
      (-1 : K) ^ i.val • g.bracket z := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simp
  · have h1 := LieSuper.parityOperator_mul_bracket g hz
    simp only [ZMod.val_one, pow_one] at h1 ⊢
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc,
      LieSuper.parityOperator_mul_self g.part g.isCompl, mul_one]

/-- **The partial supertrace of the powers of the rung as a ladder operator.** For an even
endomorphism `X`, the partial supertrace over the first factor of `(X ⊗ 1) ∘ H ^ k ∘ (Y ⊗ 1)`
is `(-1)^k` times the ladder operator with `k` rungs of the adjoint of `Y ∘ X` for the form. -/
theorem rungTrace_eq_ladderOp (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (k : ℕ)
    {X : Module.End K L} (hX : g.parityOperator * X = X * g.parityOperator)
    (Y : Module.End K L) :
    rungTrace g B b k X Y =
      (-1 : K) ^ k • ladderOp g B b k (LieSuper.formAdjoint B h.nondegenerate (Y * X)) := by
  induction k generalizing Y with
  | zero =>
    rw [rungTrace_zero, pow_zero, one_smul, ladderOp]
    congr 1
    have hP := LieSuper.formAdjoint_parityOperator g.part g.isCompl B h.nondegenerate h.even
    calc g.supertrace (X * Y) = LinearMap.trace K L (Y * X * g.parityOperator) := by
          rw [supertrace, LieSuper.supertrace_apply, ← mul_assoc, hX, mul_assoc,
            LinearMap.trace_mul_comm, mul_assoc, LinearMap.trace_mul_comm]
      _ = g.supertrace (LieSuper.formAdjoint B h.nondegenerate (Y * X)) := by
          rw [supertrace, LieSuper.supertrace_apply, ← LieSuper.trace_formAdjoint B h.nondegenerate,
            LieSuper.formAdjoint_mul, hP]
  | succ k ih =>
    rw [rungTrace_succ, ladderOp_succ_dualVec h b k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hd := dualVec_mem_part h b (h.isUnit_det_toMatrix b.basis) c
    have h1 : LieSuper.formAdjoint B h.nondegenerate
        ((g.bracket (dualVec B b.basis c) ∘ₗ (g.parityOperator ^ (b.degree c).val) ∘ₗ Y) * X) =
        -((-1 : K) ^ (b.degree c).val • (LieSuper.formAdjoint B h.nondegenerate (Y * X) ∘ₗ
          g.bracket (dualVec B b.basis c))) := by
      have h2 : (g.bracket (dualVec B b.basis c) ∘ₗ (g.parityOperator ^ (b.degree c).val) ∘ₗ Y) *
          X = g.bracket (dualVec B b.basis c) * (g.parityOperator ^ (b.degree c).val * (Y * X)) :=
        rfl
      rw [h2, LieSuper.formAdjoint_mul, LieSuper.formAdjoint_mul,
        formAdjoint_parityOperator_pow h, formAdjoint_bracket_of_mem h hd, mul_neg, mul_assoc,
        parityOperator_pow_mul_bracket_mul hd, mul_smul_comm]
      rfl
    rw [ih, h1, ladderOp_neg, ladderOp_smul, LinearMap.smul_comp, LinearMap.neg_comp,
      LinearMap.smul_comp, pow_succ, smul_neg, smul_smul, smul_smul, mul_neg_one, neg_mul,
      neg_smul]

omit [FiniteDimensional K L] in
/-- **The ladder operators through the powers of the rung.** For an even element `z` of a
metrized Lie superalgebra, the ladder operator with `k` rungs of `ad z` is `(-1)^(k+1)` times
the partial supertrace over the first factor of `(ad z ⊗ 1) ∘ H ^ k`, where `H` is the rung
operator: its value at `y` is read off from the vectors `H ^ k (b p ⊗ y)`. -/
theorem ladderOp_eq_sum_rung (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (k : ℕ) {z : L}
    (hz : z ∈ g.part 0) (y : L) :
    ladderOp g B b k (g.bracket z) y =
      (-1 : K) ^ (k + 1) • ∑ p, (-1 : K) ^ (b.degree p).val •
        TensorProduct.lid K L (TensorProduct.map (b.basis.coord p ∘ₗ g.bracket z) LinearMap.id
          ((rung g B b ^ k) (b.basis p ⊗ₜ[K] y))) := by
  have : FiniteDimensional K L := Module.Finite.of_basis b.basis
  have hX : g.parityOperator * g.bracket z = g.bracket z * g.parityOperator := by
    have h1 := LieSuper.parityOperator_mul_bracket g hz
    rwa [ZMod.val_zero, pow_zero, one_smul] at h1
  have h1 : rungTrace g B b k (g.bracket z) 1 =
      (-1 : K) ^ (k + 1) • ladderOp g B b k (g.bracket z) := by
    rw [rungTrace_eq_ladderOp h b k hX 1, one_mul, formAdjoint_bracket_of_mem h hz, ZMod.val_zero,
      pow_zero, mul_one, ladderOp_neg, pow_succ, smul_neg, mul_neg_one, neg_smul]
  have h2 : ladderOp g B b k (g.bracket z) =
      (-1 : K) ^ (k + 1) • rungTrace g B b k (g.bracket z) 1 := by
    rw [h1, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [h2, LinearMap.smul_apply, rungTrace_apply]
  simp only [Module.End.one_apply]

end Adjoint

end LieSuperalgebraB
