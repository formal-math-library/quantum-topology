import Canon.Lemmas.LieSuper.Ladder.Defs
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.Lemmas.LieSuper.Casimir

/-!
# Calculus with the Casimir tensor of a metrized Lie superalgebra

Let `g` be a Lie superalgebra with a homogeneous basis `b`, metrized by a form `B`, and let `d c`
be the vectors dual to the basis. This file collects the identities for sums over the basis that
the computation of the ladder operators needs: the coordinates of a vector, the supersymmetry and
the invariance of the Casimir tensor `∑ c, d c ⊗ b c`, the supertrace through the form, and, when
the Killing form is `2 t` times the form, the values of the Casimir operator of the adjoint
action and of its variants with an even element inserted.

## Main results

* `LieSuperalgebraB.RungCalc.sum_dual_symm`, `LieSuperalgebraB.RungCalc.sum_bracket_dual`: the
  supersymmetry and the invariance of the Casimir tensor, with signs that depend on the degree.
* `LieSuperalgebraB.RungCalc.sum_dual_bracket_bracket`: the Casimir operator of the adjoint
  action is `2 t`.
* `LieSuperalgebraB.RungCalc.supertrace_bracket_three`: the supertrace of `ad z ∘ ad u ∘ ad v`
  for an even `z` is `t B(z, [u, v])`.
* `LieSuperalgebraB.RungCalc.sum_dual_bracket_bracket_even`,
  `LieSuperalgebraB.RungCalc.sum_dual_even_bracket`: the Casimir operator with `ad z` inserted.
* `LieSuperalgebraB.RungCalc.rung_tmul`, `LieSuperalgebraB.RungCalc.superSwap_tmul`: the rung
  operator and the graded exchange on tensors of homogeneous elements.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

namespace RungCalc

/-- A degree is `0` or `1`. -/
theorem zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

/-- The sign of a degree as a Koszul sign. -/
theorem sign_eq (a : ZMod 2) : LieSuper.sign K a = ksgn K a a := by
  rcases zmod_two a with rfl | rfl <;> simp [ksgn]

/-- The sign of a product of degrees as a Koszul sign. -/
theorem sign_mul_eq (a c : ZMod 2) : LieSuper.sign K (a * c) = ksgn K a c := by
  rcases zmod_two a with rfl | rfl <;> rcases zmod_two c with rfl | rfl <;> simp [ksgn]

section Dual

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)

include h

/-- The form on homogeneous elements in the other order. -/
theorem form_symm {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    B x y = ksgn K i j * B y x := by
  rw [h.supersymmetric i j x y hx hy, neg_one_pow_val_mul]

/-- The form vanishes on homogeneous elements of different degrees. -/
theorem form_eq_zero {i j : ZMod 2} (hij : i ≠ j) {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) : B x y = 0 :=
  IsEvenForm.apply_eq_zero h.even hij hx hy

/-- The dual vectors of a homogeneous basis are homogeneous. -/
theorem dual_mem (c : ι) : dualVec B b.basis c ∈ g.part (b.degree c) :=
  dualVec_mem_part h b (h.isUnit_det_toMatrix b.basis) c

/-- The coordinates in the basis are the pairings with the dual vectors. -/
theorem repr_eq (u : L) (s : ι) : b.basis.repr u s = B u (dualVec B b.basis s) := by
  have hG := h.isUnit_det_toMatrix b.basis
  conv_rhs => rw [← b.basis.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    form_basis_dualVec hG, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- A homogeneous vector in the coordinates of the basis, with coefficients that depend on the
degree. -/
theorem sum_coord_smul {q : ZMod 2} {U : L} (hU : U ∈ g.part q) (s : ZMod 2 → K) :
    ∑ c, (s (b.degree c) * B U (dualVec B b.basis c)) • b.basis c = s q • U := by
  have hG := h.isUnit_det_toMatrix b.basis
  have key : ∀ c, (s (b.degree c) * B U (dualVec B b.basis c)) • b.basis c =
      s q • (B U (dualVec B b.basis c) • b.basis c) := by
    intro c
    by_cases hc : b.degree c = q
    · rw [hc, smul_smul]
    · rw [form_eq_zero h (Ne.symm hc) hU (dual_mem h b c)]
      simp
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.smul_sum, sum_form_dualVec_smul hG]

/-- A homogeneous vector as a combination of the dual vectors, with coefficients that depend on
the degree. -/
theorem sum_form_smul_dual {q : ZMod 2} {U : L} (hU : U ∈ g.part q) (s : ZMod 2 → K) :
    ∑ c, (s (b.degree c) * B (b.basis c) U) • dualVec B b.basis c = s q • U := by
  have hG := h.isUnit_det_toMatrix b.basis
  have key : ∀ c, (s (b.degree c) * B (b.basis c) U) • dualVec B b.basis c =
      s q • (B (b.basis c) U • dualVec B b.basis c) := by
    intro c
    by_cases hc : b.degree c = q
    · rw [hc, smul_smul]
    · rw [form_eq_zero h hc (b.mem_part c) hU]
      simp
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.smul_sum, sum_form_smul_dualVec hG]

/-- The dual vectors are the vectors of Mathlib's dual basis up to the sign of the degree. -/
theorem dualBasis_eq (c : ι) :
    B.dualBasis h.nondegenerate b.basis c =
      ksgn K (b.degree c) (b.degree c) • dualVec B b.basis c := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [← sub_eq_zero]
  refine h.nondegenerate.1 _ fun y => ?_
  have hlin : B (B.dualBasis h.nondegenerate b.basis c -
      ksgn K (b.degree c) (b.degree c) • dualVec B b.basis c) = 0 := by
    refine b.basis.ext fun j => ?_
    rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.apply_dualBasis_left, map_smul,
      LinearMap.smul_apply, smul_eq_mul, form_symm h (dual_mem h b c) (b.mem_part j),
      form_basis_dualVec hG, LinearMap.zero_apply]
    by_cases hj : j = c
    · subst hj
      have := ksgn_mul_self (R := K) (b.degree j) (b.degree j)
      simp only [if_true, mul_one]
      linear_combination -this
    · simp [hj]
  rw [hlin, LinearMap.zero_apply]

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- **Supersymmetry of the Casimir tensor**, for the dual vectors. -/
theorem sum_dual_symm (F : L →ₗ[K] L →ₗ[K] M) (s : ZMod 2 → K) :
    ∑ c, s (b.degree c) • F (dualVec B b.basis c) (b.basis c) =
      ∑ c, (s (b.degree c) * ksgn K (b.degree c) (b.degree c)) •
        F (b.basis c) (dualVec B b.basis c) := by
  have key := LieSuper.casimir_symm h b.basis b.mem_part F s
  simp only [dualBasis_eq h b, map_smul, LinearMap.smul_apply, smul_smul, sign_eq] at key
  rw [key]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  linear_combination -s (b.degree c) * ksgn_mul_self (R := K) (b.degree c) (b.degree c)

/-- **Invariance of the Casimir tensor**, for the dual vectors: a bracket with a homogeneous
element moves from the dual vectors to the vectors of the basis. -/
theorem sum_bracket_dual (F : L →ₗ[K] L →ₗ[K] M) (s : ZMod 2 → K) {d : ZMod 2} {X : L}
    (hX : X ∈ g.part d) :
    ∑ c, s (b.degree c) • F (g.bracket X (dualVec B b.basis c)) (b.basis c) =
      -∑ c, (s (b.degree c + d) * ksgn K d (b.degree c)) •
        F (dualVec B b.basis c) (g.bracket X (b.basis c)) := by
  have key := LieSuper.casimir_invariant h b.basis b.mem_part hX F.flip
    (fun a => s (a + d) * ksgn K (a + d) (a + d) * ksgn K d (a + d))
    (fun a => s a * ksgn K a a) (fun a => by
      have hd : a + d + d = a := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simp only [hd, sign_mul_eq]
      have h1 := ksgn_mul_self (R := K) d a
      linear_combination (-(s a * ksgn K a a)) * h1)
  simp only [dualBasis_eq h b, map_smul, smul_smul, LinearMap.flip_apply] at key
  rw [Finset.sum_add_distrib] at key
  rw [eq_neg_iff_add_eq_zero, ← key, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rcases zmod_two (b.degree c) with e | e <;> rcases zmod_two d with rfl | rfl <;>
      simp [e, ksgn]
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    linear_combination -s (b.degree c) * ksgn_mul_self (R := K) (b.degree c) (b.degree c)

end Dual

section Bracket

/-- Super-antisymmetry of the bracket with a Koszul sign. -/
theorem bracket_swap {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    g.bracket x y = -(ksgn K i j • g.bracket y x) := by
  rw [g.bracket_skew i j x y hx hy, neg_one_pow_val_mul]

/-- The super Jacobi identity: `ad [x, y]` is the graded commutator of `ad x` and `ad y`. -/
theorem bracket_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j)
    (z : L) :
    g.bracket (g.bracket x y) z =
      g.bracket x (g.bracket y z) - ksgn K i j • g.bracket y (g.bracket x z) := by
  have h1 := congrArg (fun f : Module.End K L => f z) (bracket_bracket_eq_comp_sub hx hy)
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply] using h1

/-- An endomorphism of the underlying space is homogeneous of degree `q`. -/
def IsDeg (g : LieSuperalgebraB K L) (X : Module.End K L) (q : ZMod 2) : Prop :=
  ∀ (a : ZMod 2) (x : L), x ∈ g.part a → X x ∈ g.part (a + q)

/-- The adjoint action of a homogeneous element is homogeneous of the same degree. -/
theorem isDeg_bracket {i : ZMod 2} {x : L} (hx : x ∈ g.part i) : IsDeg g (g.bracket x) i :=
  fun a y hy => by
    rw [add_comm]
    exact g.bracket_mem i a x y hx hy

/-- The composite of homogeneous endomorphisms is homogeneous. -/
theorem IsDeg.comp {X Y : Module.End K L} {q r : ZMod 2} (hX : IsDeg g X q)
    (hY : IsDeg g Y r) : IsDeg g (X ∘ₗ Y) (q + r) :=
  fun a y hy => by
    have h1 := hX _ _ (hY a y hy)
    rw [add_assoc, add_comm r q] at h1
    exact h1

end Bracket

section Trace

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)

include h

/-- Moving a bracket with a homogeneous element to the other side of the form. -/
theorem form_bracket_left {i a : ZMod 2} {u x : L} (hu : u ∈ g.part i) (hx : x ∈ g.part a)
    (y : L) : B (g.bracket u x) y = -(ksgn K i a * B x (g.bracket u y)) := by
  rw [bracket_swap hu hx, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul, h.invariant x u y]

/-- The supertrace in a homogeneous basis, through the form and the dual vectors. -/
theorem supertrace_eq_sum (A : Module.End K L) :
    g.supertrace A =
      ∑ c, ksgn K (b.degree c) (b.degree c) * B (A (b.basis c)) (dualVec B b.basis c) := by
  rw [supertrace_eq_sum_repr b A]
  exact Finset.sum_congr rfl fun c _ => by rw [repr_eq h b]

include b in
/-- The supertrace of an odd endomorphism vanishes. -/
theorem supertrace_eq_zero_of_isDeg {X : Module.End K L} (hX : IsDeg g X 1) :
    g.supertrace X = 0 := by
  rw [supertrace_eq_sum h b]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hne : b.degree c + 1 ≠ b.degree c := by
    rcases zmod_two (b.degree c) with e | e <;> rw [e] <;> decide
  rw [form_eq_zero h hne (hX _ _ (b.mem_part c)) (dual_mem h b c), mul_zero]

variable {t : K} (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)

include ht

/-- The Casimir tensor, bracketed from the inside, acts by `2 t`. -/
theorem sum_bracket_bracket_dual (u : L) :
    ∑ c, g.bracket (g.bracket u (dualVec B b.basis c)) (b.basis c) = (2 * t) • u := by
  rw [← sub_eq_zero]
  refine h.nondegenerate.2 _ fun v => ?_
  rw [map_sub, map_sum, map_smul, smul_eq_mul, ← ht v u, supertrace_eq_sum h b, sub_eq_zero]
  have key := sum_dual_symm h b ((g.bracket.compr₂ (B v)).comp (g.bracket u)) (fun _ => 1)
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, one_mul, smul_eq_mul] at key
  rw [key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h.invariant]
  rfl

/-- The Casimir operator of the adjoint action is `2 t`. -/
theorem sum_dual_bracket_bracket (u : L) :
    ∑ c, g.bracket (dualVec B b.basis c) (g.bracket (b.basis c) u) = (2 * t) • u := by
  have hlin : (∑ c, g.bracket (dualVec B b.basis c) ∘ₗ g.bracket (b.basis c) :
      Module.End K L) = (2 * t) • LinearMap.id := by
    refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun j u hu => ?_
    rw [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← sum_bracket_bracket_dual h b ht u]
    have key := sum_dual_symm h b (g.bracket.comp (g.bracket u)) (fun _ => 1)
    simp only [LinearMap.comp_apply, one_smul, one_mul] at key
    rw [key]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [LinearMap.comp_apply, bracket_swap (dual_mem h b c)
      (g.bracket_mem _ _ _ _ (b.mem_part c) hu), bracket_swap (b.mem_part c) hu, map_neg,
      map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_neg, neg_neg, smul_smul]
    congr 1
    rcases zmod_two (b.degree c) with e | e <;> rcases zmod_two j with rfl | rfl <;>
      simp [e, ksgn]
  have := congrArg (fun f : Module.End K L => f u) hlin
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using this

omit ht in
include b in
/-- The supertrace of `ad z ∘ ad u ∘ ad v`, for an even `z`, changes sign in the graded sense
when `u` and `v` are exchanged: the adjoint action is skew for the form. -/
theorem supertrace_bracket_three_swap {z u v : L} {i j : ZMod 2} (hz : z ∈ g.part 0)
    (hu : u ∈ g.part i) (hv : v ∈ g.part j) :
    g.supertrace (g.bracket z ∘ₗ g.bracket u ∘ₗ g.bracket v) =
      -(ksgn K i j * g.supertrace (g.bracket z ∘ₗ g.bracket v ∘ₗ g.bracket u)) := by
  by_cases hij : i = j
  · subst hij
    have hG : IsDeg g (g.bracket v ∘ₗ g.bracket u ∘ₗ g.bracket z) 0 := by
      have h1 := (isDeg_bracket hv).comp ((isDeg_bracket hu).comp (isDeg_bracket hz))
      have h2 : i + (i + 0) = 0 := by rw [add_zero, CharTwo.add_self_eq_zero]
      rwa [h2] at h1
    have hcyc : g.supertrace (g.bracket z ∘ₗ g.bracket v ∘ₗ g.bracket u) =
        g.supertrace (g.bracket v ∘ₗ g.bracket u ∘ₗ g.bracket z) := by
      have h1 := LieSuper.supertrace_mul_comm_of_degree g.part g.isCompl (i := 0)
        (f := g.bracket z) (isDeg_bracket hz) (g.bracket v ∘ₗ g.bracket u)
      simpa only [ZMod.val_zero, pow_zero, one_mul, Module.End.mul_eq_comp,
        LinearMap.comp_assoc] using h1
    rw [hcyc, supertrace_eq_sum h b, supertrace_eq_sum h b]
    have key := sum_dual_symm h b
      (LinearMap.flip B ∘ₗ (g.bracket v ∘ₗ g.bracket u ∘ₗ g.bracket z)) (fun a => ksgn K a a)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, smul_eq_mul] at key
    have e1 : ∀ c, ksgn K (b.degree c) (b.degree c) *
        B (g.bracket z (g.bracket u (g.bracket v (b.basis c)))) (dualVec B b.basis c) =
        -(ksgn K i i * (ksgn K (b.degree c) (b.degree c) *
          B (b.basis c) (g.bracket v (g.bracket u (g.bracket z (dualVec B b.basis c)))))) := by
      intro c
      rw [form_bracket_left h hz (g.bracket_mem _ _ _ _ hu (g.bracket_mem _ _ _ _ hv
        (b.mem_part c))), form_bracket_left h hu (g.bracket_mem _ _ _ _ hv (b.mem_part c)),
        form_bracket_left h hv (b.mem_part c), ksgn_comm (R := K) 0, ksgn_zero_right,
        ksgn_add_right]
      linear_combination (-(ksgn K (b.degree c) (b.degree c) * ksgn K i i *
        B (b.basis c) (g.bracket v (g.bracket u (g.bracket z (dualVec B b.basis c)))))) *
        ksgn_mul_self (R := K) i (b.degree c)
    have e2 : ∀ c, ksgn K (b.degree c) (b.degree c) *
        B (g.bracket v (g.bracket u (g.bracket z (b.basis c)))) (dualVec B b.basis c) =
        ksgn K (b.degree c) (b.degree c) * ksgn K (b.degree c) (b.degree c) *
          B (dualVec B b.basis c) (g.bracket v (g.bracket u (g.bracket z (b.basis c)))) := by
      intro c
      have hm : g.bracket v (g.bracket u (g.bracket z (b.basis c))) ∈ g.part (b.degree c) := by
        have := hG _ _ (b.mem_part c)
        rwa [add_zero] at this
      rw [form_symm h (dual_mem h b c) hm]
      linear_combination (-(ksgn K (b.degree c) (b.degree c) *
        B (g.bracket v (g.bracket u (g.bracket z (b.basis c)))) (dualVec B b.basis c))) *
        ksgn_mul_self (R := K) (b.degree c) (b.degree c)
    simp only [LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_neg_distrib, ← Finset.mul_sum, key,
      Finset.sum_congr rfl fun c _ => e2 c]
  · have h1 : i + j = 1 := by
      rcases zmod_two i with rfl | rfl <;> rcases zmod_two j with rfl | rfl <;> simp_all
    have hd : ∀ {u v : L} {i j : ZMod 2}, u ∈ g.part i → v ∈ g.part j → i + j = 1 →
        g.supertrace (g.bracket z ∘ₗ g.bracket u ∘ₗ g.bracket v) = 0 := by
      intro u v i j hu hv hij
      refine supertrace_eq_zero_of_isDeg h b ?_
      have h3 := (isDeg_bracket hz).comp ((isDeg_bracket hu).comp (isDeg_bracket hv))
      rwa [hij, zero_add] at h3
    rw [hd hu hv h1, hd hv hu (by rw [add_comm]; exact h1), mul_zero, neg_zero]

include b in
/-- The supertrace of `ad z ∘ ad u ∘ ad v` for an even `z`: half the value of the Killing form
on `z` and `[u, v]`. -/
theorem supertrace_bracket_three (h2 : (2 : K) ≠ 0) {z u v : L} {i j : ZMod 2}
    (hz : z ∈ g.part 0) (hu : u ∈ g.part i) (hv : v ∈ g.part j) :
    g.supertrace (g.bracket z ∘ₗ g.bracket u ∘ₗ g.bracket v) = t * B z (g.bracket u v) := by
  have h1 := ht z (g.bracket u v)
  rw [bracket_bracket_eq_comp_sub hu hv, LinearMap.comp_sub, LinearMap.comp_smul, map_sub,
    map_smul, supertrace_bracket_three_swap h b hz hv hu, smul_eq_mul] at h1
  have h3 := ksgn_mul_self (R := K) i j
  rw [ksgn_comm j i] at h1
  have h4 : (2 : K) * (g.supertrace (g.bracket z ∘ₗ g.bracket u ∘ₗ g.bracket v) -
      t * B z (g.bracket u v)) = 0 := by
    linear_combination h1 -
      g.supertrace (g.bracket z ∘ₗ g.bracket u ∘ₗ g.bracket v) * h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h2)

include b in
/-- For an even `z`, the sum over the basis of `ad (d c) ∘ ad [z, b c]` is `-t • ad z`. -/
theorem sum_dual_bracket_bracket_even (h2 : (2 : K) ≠ 0) {z : L} (hz : z ∈ g.part 0) (y : L) :
    ∑ c, g.bracket (dualVec B b.basis c) (g.bracket (g.bracket z (b.basis c)) y) =
      -(t • g.bracket z y) := by
  set R := ∑ c, g.bracket (dualVec B b.basis c) (g.bracket (g.bracket z (b.basis c)) y) with hR
  have s1 := sum_bracket_dual h b (g.bracket.compl₂ (g.bracket.flip y)) (fun _ => 1) hz
  simp only [LinearMap.compl₂_apply, LinearMap.flip_apply, one_smul, one_mul,
    ksgn_comm (R := K) 0, ksgn_zero_right] at s1
  have s2 := sum_dual_symm h b (g.bracket.compl₂ (g.bracket.flip y ∘ₗ g.bracket z))
    (fun _ => 1)
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, one_smul,
    one_mul] at s2
  have s3 : ∀ c, ksgn K (b.degree c) (b.degree c) •
      g.bracket (b.basis c) (g.bracket (g.bracket z (dualVec B b.basis c)) y) =
      ksgn K (b.degree c) (b.degree c) •
        g.bracket (g.bracket (b.basis c) (g.bracket z (dualVec B b.basis c))) y +
      g.bracket (g.bracket z (dualVec B b.basis c)) (g.bracket (b.basis c) y) := by
    intro c
    have hU : g.bracket z (dualVec B b.basis c) ∈ g.part (b.degree c) := by
      have := g.bracket_mem _ _ _ _ hz (dual_mem h b c)
      rwa [zero_add] at this
    rw [bracket_bracket (b.mem_part c) hU y, smul_sub, smul_smul, ksgn_mul_self, one_smul,
      sub_add_cancel]
  have s4 := sum_dual_symm h b (g.bracket.compl₂ (g.bracket z)) (fun _ => 1)
  simp only [LinearMap.compl₂_apply, one_smul, one_mul] at s4
  have s5 : ∑ c, g.bracket (dualVec B b.basis c) (g.bracket z (b.basis c)) =
      -((2 * t) • z) := by
    rw [← sum_dual_bracket_bracket h b ht z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bracket_swap hz (b.mem_part c), ksgn_comm, ksgn_zero_right, one_smul, map_neg]
  have key : R = -((2 * t) • g.bracket z y) - R := by
    conv_lhs => rw [hR, s2, Finset.sum_congr rfl fun c _ => s3 c, Finset.sum_add_distrib, s1]
    rw [sub_eq_add_neg]
    congr 1
    have e1 : ∑ c, ksgn K (b.degree c) (b.degree c) •
        g.bracket (g.bracket (b.basis c) (g.bracket z (dualVec B b.basis c))) y =
        g.bracket (∑ c, ksgn K (b.degree c) (b.degree c) •
          g.bracket (b.basis c) (g.bracket z (dualVec B b.basis c))) y := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e1, ← s4, s5, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]
  have h4 : (2 : K) • (R + t • g.bracket z y) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [key]
    module
  have h5 := (smul_eq_zero.mp h4).resolve_left h2
  exact eq_neg_of_add_eq_zero_left h5

include b in
/-- For an even `z`, the sum over the basis of `ad (d c) ∘ ad z ∘ ad (b c)` is `t • ad z`. -/
theorem sum_dual_even_bracket (h2 : (2 : K) ≠ 0) {z : L} (hz : z ∈ g.part 0) (y : L) :
    ∑ c, g.bracket (dualVec B b.basis c) (g.bracket z (g.bracket (b.basis c) y)) =
      t • g.bracket z y := by
  have e1 : ∀ c, g.bracket (dualVec B b.basis c) (g.bracket z (g.bracket (b.basis c) y)) =
      g.bracket (dualVec B b.basis c) (g.bracket (g.bracket z (b.basis c)) y) +
      g.bracket (dualVec B b.basis c) (g.bracket (b.basis c) (g.bracket z y)) := by
    intro c
    rw [bracket_bracket hz (b.mem_part c) y, ksgn_comm, ksgn_zero_right, one_smul, map_sub,
      sub_add_cancel]
  rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_add_distrib,
    sum_dual_bracket_bracket_even h b ht h2 hz, sum_dual_bracket_bracket h b ht]
  module

end Trace

section Rung

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Two linear maps on `g ⊗ g` that agree on the tensors of homogeneous elements are equal. -/
theorem tensor_ext {F G : L ⊗[K] L →ₗ[K] M}
    (hFG : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      F (x ⊗ₜ[K] y) = G (x ⊗ₜ[K] y)) : F = G := by
  refine TensorProduct.ext' fun x y => ?_
  have h1 : ∀ (j : ZMod 2) (y' : L), y' ∈ g.part j →
      F ∘ₗ (TensorProduct.mk K L L).flip y' = G ∘ₗ (TensorProduct.mk K L L).flip y' :=
    fun j y' hy' => LieSuper.linearMap_ext_of_parts g.part g.isCompl fun i x' hx' =>
      hFG i j x' y' hx' hy'
  have h2 : F ∘ₗ TensorProduct.mk K L L x = G ∘ₗ TensorProduct.mk K L L x :=
    LieSuper.linearMap_ext_of_parts g.part g.isCompl fun j y' hy' =>
      congrArg (fun f : L →ₗ[K] M => f x) (h1 j y' hy')
  exact congrArg (fun f : L →ₗ[K] M => f y) h2

/-- A power of the parity operator on a homogeneous element. -/
theorem parity_pow_apply {i : ZMod 2} {x : L} (hx : x ∈ g.part i) (c : ZMod 2) :
    (g.parityOperator ^ c.val) x = ksgn K c i • x := by
  rcases zmod_two c with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, Module.End.one_apply, ksgn_comm, ksgn_zero_right, one_smul]
  · rw [ZMod.val_one, pow_one, LieSuper.parityOperator_apply_of_mem g.part g.isCompl hx,
      neg_one_pow_val]
    congr 1
    rcases zmod_two i with rfl | rfl <;> simp [ksgn]

variable (B) (b : g.HomogeneousBasis ι)

/-- The rung operator on `x ⊗ y` with `x` homogeneous. -/
theorem rung_tmul {i : ZMod 2} {x : L} (hx : x ∈ g.part i) (y : L) :
    rung g B b (x ⊗ₜ[K] y) = ∑ c, ksgn K (b.degree c) i •
      (g.bracket (dualVec B b.basis c) x ⊗ₜ[K] g.bracket (b.basis c) y) := by
  rw [rung, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.comp_apply, parity_pow_apply hx, map_smul,
    TensorProduct.smul_tmul']

variable (g) in
/-- The graded exchange of the factors on homogeneous elements. -/
theorem superSwap_tmul {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    superSwap g (x ⊗ₜ[K] y) = ksgn K i j • (y ⊗ₜ[K] x) := by
  rw [superSwap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, TensorProduct.map_tmul, map_sub, map_smul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  rcases zmod_two i with rfl | rfl
  · rw [Submodule.projection_apply_of_mem_right _ hx, tmul_zero, smul_zero, sub_zero,
      ksgn_comm, ksgn_zero_right, one_smul]
  · rcases zmod_two j with rfl | rfl
    · rw [Submodule.projection_apply_of_mem_right _ hy, zero_tmul, smul_zero, sub_zero,
        ksgn_zero_right, one_smul]
    · rw [Submodule.projection_apply_of_mem_left _ hx,
        Submodule.projection_apply_of_mem_left _ hy]
      have : ksgn K 1 1 = -1 := by simp [ksgn]
      rw [this]
      module

end Rung

end RungCalc

end LieSuperalgebraB
