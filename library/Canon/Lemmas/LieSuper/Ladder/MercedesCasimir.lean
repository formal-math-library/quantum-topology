import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.LieSuper.Ladder.RungCalc
import Canon.Lemmas.LieSuper.BasisChange

/-!
# The weight systems on the Mercedes-Benz diagram and the Casimir element

The Mercedes-Benz diagram `t₁` is the tripod with its three legs on the Wilson loop. For a
metrized Lie superalgebra `g` whose Killing form, the supertrace of `ad x ∘ ad y`, is `2 t` times
the form, the weight system of a representation `ρ` of `g` takes on `t₁` the value `t` times the
supertrace of the Casimir element in `ρ`. In particular the weight systems of a Lie superalgebra
whose Killing form is zero, such as `D(2,1;α)`, vanish on `t₁`.

The tensor of the tripod is the structure tensor of the bracket. The matrices of `ρ` are applied
to its three factors; the tensor changes sign in the graded sense when its first two factors are
exchanged, so the product of the first two matrices may be replaced by half the matrix of the
bracket, and the bracket contracted with the structure tensor is the Casimir operator of the
adjoint action, which is `2 t`.

## Main results

* `LieSuperalgebraB.closeThree_tensorCoeff_tripod`: the matrices of a representation applied to
  the tensor of the tripod.
* `LieSuperalgebraB.weightSystem_mercedesAct_one`: the value of the weight system on `t₁`.
* `LieSuperalgebraB.weightSystem_mercedesAct_one_eq_zero`: it is zero when the Killing form is
  zero.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Tripod

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- A sign identity for two degrees and their sum. -/
theorem ksgn_mul_add_mul_add (x y : ZMod 2) :
    ksgn K x y * (ksgn K x (x + y) * ksgn K y (x + y)) = ksgn K x x * ksgn K y y * ksgn K x y := by
  rcases RungCalc.zmod_two x with rfl | rfl <;> rcases RungCalc.zmod_two y with rfl | rfl <;>
    simp [ksgn]

/-- The matrices of a representation applied to the three factors of the tensor of the tripod,
with the supertrace of the product: the third factor is the bracket of the dual vectors of the
first two. -/
theorem closeThree_tensorCoeff_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) :
    closeThree b.basis ε ρ (g.tensorCoeff B b tripod) =
      -∑ i, ∑ j, ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
        ksgn K (b.degree i) (b.degree j) *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) *
          ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [closeThree_apply]
  set f : ι → ι → ι → K := fun i j k =>
    ksgn K (b.degree i) (b.degree j) * ksgn K (b.degree i) (b.degree k) *
      ksgn K (b.degree j) (b.degree k) *
      -B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k) *
      Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis k)) with hf
  have hterm : ∀ a : Fin 3 → ι, g.tensorCoeff B b tripod a *
      Matrix.supertrace ε (List.ofFn fun i => ρ (b.basis (a i))).prod = f (a 0) (a 1) (a 2) := by
    intro a
    rw [tensorCoeff_tripod h b hG a]
    simp [hf, List.ofFn_succ, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => hterm a, sum_fin_three_arrow f, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hU : g.bracket (dualVec B b.basis i) (dualVec B b.basis j) ∈
      g.part (b.degree i + b.degree j) :=
    g.bracket_mem _ _ _ _ (RungCalc.dual_mem h b i) (RungCalc.dual_mem h b j)
  have key := congrArg ((Matrix.supertrace ε) ∘ₗ
    (LinearMap.mulLeft K (ρ (b.basis i) * ρ (b.basis j))) ∘ₗ ρ)
    (RungCalc.sum_coord_smul h b hU
      (fun x => ksgn K (b.degree i) x * ksgn K (b.degree j) x))
  simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    smul_eq_mul] at key
  rw [← ksgn_mul_add_mul_add (K := K), mul_assoc, ← key, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp only [hf]; ring

omit [DecidableEq κ] in
/-- The contraction of the Casimir tensor with the bracket in a representation: for a metrized
Lie superalgebra whose Killing form is `2 t` times the form, the sum over two vectors of a
homogeneous basis of the supertraces of the products of their matrices and the matrix of the
bracket of their dual vectors is `-t` times the supertrace of the Casimir element. -/
theorem sum_supertrace_mul_bracket_dual (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    ∑ i, ∑ j, ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
        ksgn K (b.degree i) (b.degree j) *
        Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) *
          ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) =
      -(t * ∑ c, ksgn K (b.degree c) (b.degree c) *
        Matrix.supertrace ε (ρ (b.basis c) * ρ (dualVec B b.basis c))) := by
  set β : L →ₗ[K] L →ₗ[K] K :=
    ((LinearMap.mul K (Matrix κ κ K)).compl₁₂ ρ ρ).compr₂ (Matrix.supertrace ε) with hβdef
  have hβ : ∀ x y, β x y = Matrix.supertrace ε (ρ x * ρ y) := fun _ _ => rfl
  set S := ∑ i, ∑ j, ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
    ksgn K (b.degree i) (b.degree j) *
    Matrix.supertrace ε (ρ (b.basis i) * ρ (b.basis j) *
      ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) with hS
  -- the sum with the two vectors exchanged
  have hswap : S = ∑ i, ∑ j, -(ksgn K (b.degree i) (b.degree i) *
      ksgn K (b.degree j) (b.degree j) *
      Matrix.supertrace ε (ρ (b.basis j) * ρ (b.basis i) *
        ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)))) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RungCalc.bracket_swap (RungCalc.dual_mem h b j) (RungCalc.dual_mem h b i), map_neg,
      map_smul, mul_neg, mul_smul_comm, map_neg, map_smul, smul_eq_mul,
      ksgn_comm (R := K) (b.degree j) (b.degree i)]
    linear_combination (-(ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree i) *
      Matrix.supertrace ε (ρ (b.basis j) * ρ (b.basis i) *
        ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))))) *
      ksgn_mul_self (R := K) (b.degree i) (b.degree j)
  -- twice the sum, through the brackets of the vectors of the basis
  have htwo : 2 * S = ∑ i, ksgn K (b.degree i) (b.degree i) *
      ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) *
        β (g.bracket (b.basis i) (b.basis j))
          (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) := by
    rw [two_mul]
    nth_rewrite 2 [hswap]
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hβ, hρ.2 _ _ _ _ (b.mem_part i) (b.mem_part j), neg_one_pow_val_mul, sub_mul, map_sub,
      smul_mul_assoc, map_smul, smul_eq_mul]
    linear_combination (ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
      Matrix.supertrace ε (ρ (b.basis j) * ρ (b.basis i) *
        ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)))) *
      ksgn_mul_self (R := K) (b.degree i) (b.degree j)
  -- the bracket with a dual vector moves to the other factor of the Casimir tensor
  have hmove : ∀ i, ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) *
      β (g.bracket (b.basis i) (b.basis j))
        (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) =
      -∑ j, ksgn K (b.degree j) (b.degree j) *
        β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) (b.basis j)))
          (dualVec B b.basis j) := by
    intro i
    have key := RungCalc.sum_bracket_dual h b ((β.comp (g.bracket (b.basis i))).flip)
      (fun x => ksgn K x x * ksgn K (b.degree i) x) (RungCalc.dual_mem h b i)
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, smul_eq_mul] at key
    rw [key]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rcases RungCalc.zmod_two (b.degree i) with e | e <;>
      rcases RungCalc.zmod_two (b.degree j) with e' | e' <;> simp [e, e', ksgn]
  -- the Casimir operator of the adjoint action
  have hcas : ∀ u v : L, ∑ i, ksgn K (b.degree i) (b.degree i) *
      β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) u)) v = 2 * t * β u v := by
    intro u v
    have key := RungCalc.sum_dual_symm h b
      ((g.bracket.compl₂ (g.bracket.flip u)).compr₂ (β.flip v)) (fun _ => 1)
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply, one_mul,
      smul_eq_mul] at key
    have e2 := congrArg (fun z => β z v) (RungCalc.sum_dual_bracket_bracket h b ht u)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at e2
    rw [← key]
    exact e2
  have hfin : 2 * S = -(2 * (t * ∑ c, ksgn K (b.degree c) (b.degree c) *
      Matrix.supertrace ε (ρ (b.basis c) * ρ (dualVec B b.basis c)))) := by
    rw [htwo]
    have e1 : ∀ i, ksgn K (b.degree i) (b.degree i) *
        ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) *
          β (g.bracket (b.basis i) (b.basis j))
            (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) =
        -∑ j, ksgn K (b.degree j) (b.degree j) * (ksgn K (b.degree i) (b.degree i) *
          β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) (b.basis j)))
            (dualVec B b.basis j)) := by
      intro i
      rw [hmove i, mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hcas, hβ]
    ring
  exact mul_left_cancel₀ h2 (hfin.trans (mul_neg _ _).symm)

end Tripod

section Mercedes

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- **The weight system on the Mercedes-Benz diagram.** For a metrized Lie superalgebra whose
Killing form, the supertrace of `ad x ∘ ad y`, is `2 t` times the form, the weight system of a
representation `ρ` takes on the Mercedes-Benz diagram `t₁` the value `t` times the supertrace of
the Casimir element in `ρ`, the sum of the products of the matrices of the vectors of a
homogeneous basis and of their dual vectors, with the signs of the degrees. -/
theorem weightSystem_mercedesAct_one (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    g.weightSystem ℚ B ε ρ (mercedesAct 1) =
      t * ∑ c, ksgn K (b.degree c) (b.degree c) *
        Matrix.supertrace ε (ρ (b.basis c) * ρ (dualVec B b.basis c)) := by
  rw [mercedesAct_eq_attachLoop, weightSystem_attachLoop h b hρ (Lambda.val_mem_conn 1),
    Lambda.val_one, Diagram.cls_fin, diagramTensor_of_isMetrized ℚ h,
    closeThree_tensorCoeff_tripod h b, sum_supertrace_mul_bracket_dual two_ne_zero h b hρ ht,
    neg_neg]

/-- The weight system of every representation of a metrized Lie superalgebra whose Killing form
is zero vanishes on the Mercedes-Benz diagram. -/
theorem weightSystem_mercedesAct_one_eq_zero (h : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ)
    (hk : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) :
    g.weightSystem ℚ B ε ρ (mercedesAct 1) = 0 := by
  by_cases hfd : FiniteDimensional K L
  · obtain ⟨n, ⟨b⟩⟩ := nonempty_homogeneousBasis g
    rw [weightSystem_mercedesAct_one h b hρ (t := 0) fun x y => by rw [hk, mul_zero, zero_mul],
      zero_mul]
  · unfold weightSystem
    rw [dif_neg fun hc => hfd hc.2, LinearMap.zero_apply]

end Mercedes

end LieSuperalgebraB
