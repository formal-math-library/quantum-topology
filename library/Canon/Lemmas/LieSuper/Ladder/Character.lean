import Canon.Lemmas.LieSuper.Ladder.RungPower
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.Lemmas.Jacobi.Triangle

/-!
# The character at an element whose tensor is a ladder operator

For a simple metrized Lie superalgebra `g` over an algebraically closed field, the tensor of an
element `u` of Vogel's `Λ` is a multiple of the tensor of the tripod, and the multiple is the
value of the character at `u`. If the tensor of `u` is read off from the ladder operator `M_k`,
its coefficient at three vectors of a homogeneous basis being, up to the sign of the three
degrees, the form on `M_k (ad z₂) z₀` and `z₁` for the dual vectors `z`, then `M_k (ad z)` is that
multiple of `ad z` for every even `z`. One nonzero bracket `[z, y]` with `z` even on which
`M_k (ad z)` is known therefore gives the character.

## Main results

* `LieSuperalgebraB.ladderOp_bracket_eq_smul_of_diagramTensor`: `M_k (ad z) = c • ad z` for even
  `z`, when the tensor with the ladder operator is `c` times the tensor of the tripod.
* `LieSuperalgebraB.HasLadderValue.vogelCharacter_eq`: the character at an element of `Λ` whose
  tensor is given by the ladder operator with `k` rungs is the ladder value.
* `LieSuperalgebraB.diagramTensor_triangle_eq_smul_tripod`: the tensor of the triangle is `t`
  times the tensor of the tripod when the Killing form is `2 t` times the form.
* `LieSuperalgebraB.vogelCharacter_eq_of_val_eq_triangle`: the character at the triangle is half
  the ratio of the Killing form to the form.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- For a metrized Lie superalgebra and an even vector `z`, the form on a bracket `[x, y]` of
homogeneous vectors and `z` is the form on `[z, x]` and `y`. -/
theorem IsMetrized.form_bracket_eq_of_mem_part_zero (h : g.IsMetrized B) {i j : ZMod 2}
    {x y z : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) (hz : z ∈ g.part 0) :
    B (g.bracket x y) z = B (g.bracket z x) y := by
  rw [h.supersymmetric (i + j) 0 _ _ (g.bracket_mem i j x y hx hy) hz, ZMod.val_zero,
    mul_zero, pow_zero, one_mul, h.invariant]

/-- Two vectors with the same pairings with the dual vectors of a basis are equal. -/
theorem eq_of_forall_form_dualVec {w : Module.Basis ι K L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) {X Y : L}
    (hXY : ∀ a, B X (dualVec B w a) = B Y (dualVec B w a)) : X = Y := by
  rw [← sum_form_dualVec_smul hG X, ← sum_form_dualVec_smul hG Y]
  exact Finset.sum_congr rfl fun a _ => by rw [hXY a]

/-- If the ladder operator with `k` rungs multiplies the brackets of the even dual vectors of a
homogeneous basis with all dual vectors by a scalar `c`, then it multiplies `ad z` by `c` for
every even `z`. -/
theorem ladderOp_bracket_eq_smul_of_dualVec (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {k : ℕ} {c : K}
    (hc : ∀ a₂, b.degree a₂ = 0 → ∀ a₀,
      ladderOp g B b k (g.bracket (dualVec B b.basis a₂)) (dualVec B b.basis a₀) =
        c • g.bracket (dualVec B b.basis a₂) (dualVec B b.basis a₀))
    {z : L} (hz : z ∈ g.part 0) (y : L) :
    ladderOp g B b k (g.bracket z) y = c • g.bracket z y := by
  have hG := h.isUnit_det_toMatrix b.basis
  have h1 : ∀ a₂, b.degree a₂ = 0 → ∀ y' : L,
      ladderOp g B b k (g.bracket (dualVec B b.basis a₂)) y' =
        c • g.bracket (dualVec B b.basis a₂) y' := by
    intro a₂ h2 y'
    conv_lhs => rw [← sum_form_smul_dualVec hG y']
    conv_rhs => rw [← sum_form_smul_dualVec hG y']
    simp only [map_sum, map_smul, hc a₂ h2, Finset.smul_sum, smul_comm c]
  have h2 : ∀ a, ladderOp g B b k (g.bracket (B (b.basis a) z • dualVec B b.basis a)) y =
      c • g.bracket (B (b.basis a) z • dualVec B b.basis a) y := by
    intro a
    by_cases ha : b.degree a = 0
    · rw [map_smul, ladderOp_smul, LinearMap.smul_apply, LinearMap.smul_apply, h1 a ha,
        smul_comm]
    · have ha1 : b.degree a = 1 := by
        have key : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
        exact key _ ha
      have hB : B (b.basis a) z = 0 := (h.even z hz (b.basis a) (ha1 ▸ b.mem_part a)).2
      have h0 := ladderOp_smul (B := B) b k 0 (0 : Module.End K L)
      rw [zero_smul, zero_smul] at h0
      rw [hB, zero_smul, map_zero, h0, LinearMap.zero_apply, smul_zero]
  conv_lhs => rw [← sum_form_smul_dualVec hG z]
  conv_rhs => rw [← sum_form_smul_dualVec hG z]
  rw [map_sum, ladderOp_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => h2 a

variable [Algebra ℚ K]

/-- If the tensor of the tripod times `c` is, in the coordinates of a homogeneous basis, the
tensor read off from the ladder operator with `k` rungs, whose coefficient at three vectors of
the basis is minus the sign of their degrees times the form on `M_k (ad z₂) z₀` and `z₁` for the
dual vectors `z₀`, `z₁`, `z₂`, then `M_k (ad z) = c • ad z` for every even `z`. -/
theorem ladderOp_bracket_eq_smul_of_diagramTensor (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {k : ℕ} {c : K}
    (hc : ∀ a : Fin 3 → ι,
      -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * ksgn K (b.degree (a 0)) (b.degree (a 2)) *
          ksgn K (b.degree (a 1)) (b.degree (a 2))) *
        B (ladderOp g B b k (g.bracket (dualVec B b.basis (a 2))) (dualVec B b.basis (a 0)))
          (dualVec B b.basis (a 1)) =
      (c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ)) a)
    {z : L} (hz : z ∈ g.part 0) (y : L) :
    ladderOp g B b k (g.bracket z) y = c • g.bracket z y := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hd := fun a => dualVec_mem_part h b hG a
  refine ladderOp_bracket_eq_smul_of_dualVec h b (fun a₂ h2 a₀ => ?_) hz y
  refine eq_of_forall_form_dualVec hG fun a₁ => ?_
  have e1 := hc ![a₀, a₁, a₂]
  rw [Pi.smul_apply, Diagram.cls_fin, diagramTensor_of_isMetrized ℚ h,
    tensorCoeff_tripod h b hG] at e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul] at e1
  have e2 := h.form_bracket_eq_of_mem_part_zero (hd a₀) (hd a₁) (h2 ▸ hd a₂)
  have k1 := ksgn_mul_self (R := K) (b.degree a₀) (b.degree a₁)
  have k2 := ksgn_mul_self (R := K) (b.degree a₀) (b.degree a₂)
  have k3 := ksgn_mul_self (R := K) (b.degree a₁) (b.degree a₂)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← e2]
  set s₁ := ksgn K (b.degree a₀) (b.degree a₁)
  set s₂ := ksgn K (b.degree a₀) (b.degree a₂)
  set s₃ := ksgn K (b.degree a₁) (b.degree a₂)
  set P := B (ladderOp g B b k (g.bracket (dualVec B b.basis a₂)) (dualVec B b.basis a₀))
    (dualVec B b.basis a₁)
  set Q := B (g.bracket (dualVec B b.basis a₀) (dualVec B b.basis a₁)) (dualVec B b.basis a₂)
  have e3 : s₁ * s₂ * s₃ * (s₁ * s₂ * s₃) = 1 := by
    linear_combination (s₂ * s₂ * (s₃ * s₃)) * k1 + (s₃ * s₃) * k2 + k3
  linear_combination (-(s₁ * s₂ * s₃)) * e1 - (P - c * Q) * e3

/-- **The character from one matrix element.** Let `g` be a simple metrized Lie superalgebra of
finite dimension over an algebraically closed field and `u` an element of `Λ` whose tensor is
read off from the ladder operator with `k` rungs in every homogeneous basis: its coefficient at
three vectors of the basis is minus the sign of their degrees times the form on
`M_k (ad z₂) z₀` and `z₁` for the dual vectors `z₀`, `z₁`, `z₂`. If `M_k (ad z)` multiplies one
nonzero bracket `[z, y]` with `z` even by `c`, then the character of `g` at `u` is `c`. -/
theorem HasLadderValue.vogelCharacter_eq [IsAlgClosed K] [FiniteDimensional K L]
    (h : g.IsMetrized B) (hs : g.IsSimple) {k : ℕ} {c : K} (hc : g.HasLadderValue B k c)
    (u : Lambda)
    (hu : ∀ (n : ℕ) (w : g.HomogeneousBasis (Fin n)) (a : Fin 3 → Fin n),
      g.diagramTensor ℚ B w 3 (Lambda.val u) a =
        -(ksgn K (w.degree (a 0)) (w.degree (a 1)) * ksgn K (w.degree (a 0)) (w.degree (a 2)) *
            ksgn K (w.degree (a 1)) (w.degree (a 2))) *
          B (ladderOp g B w k (g.bracket (dualVec B w.basis (a 2))) (dualVec B w.basis (a 0)))
            (dualVec B w.basis (a 1))) :
    g.vogelCharacter B u = c := by
  obtain ⟨n, w, z, y, hz, hzy, hval⟩ := hc
  obtain ⟨c', hc'⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs w u
  have h1 := ladderOp_bracket_eq_smul_of_diagramTensor h w (k := k) (c := c')
    (fun a => by rw [← hu n w a, hc']) hz y
  have h2 : (c - c') • g.bracket z y = 0 := by rw [sub_smul, ← hval, ← h1, sub_self]
  have h3 : c = c' := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hzy)
  rw [h3]
  exact vogelCharacter_eq_of_tripod h hs.1 w hc'

/-- **The triangle and the Killing form.** For a metrized Lie superalgebra whose Killing form,
the supertrace of `ad x ∘ ad y`, is `2 t` times the form, the tensor of the triangle is `t` times
the tensor of the tripod, in every homogeneous basis. -/
theorem diagramTensor_triangle_eq_smul_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {t : K} (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    g.diagramTensor ℚ B b 3 (triangle.cls ℚ) = t • g.diagramTensor ℚ B b 3 (tripod.cls ℚ) := by
  have : CharZero K := algebraRat.charZero K
  have hG := h.isUnit_det_toMatrix b.basis
  have hanti : ∀ a : Fin 3 → ι, g.tensorCoeff B b triangle (a ∘ Equiv.swap 0 1) =
      -(ksgn K (b.degree (a 0)) (b.degree (a 1)) * g.tensorCoeff B b triangle a) := by
    intro a
    have h1 := diagramTensor_relabelLegs_swap h b (i := (0 : Fin 3)) (j := 1) rfl
      (triangle.cls ℚ) a
    rw [relabelLegs_swap_triangle_cls ℚ (by decide), map_neg, Pi.neg_apply, Diagram.cls_fin,
      diagramTensor_of_isMetrized ℚ h] at h1
    have hk := ksgn_mul_self (R := K) (b.degree (a 0)) (b.degree (a 1))
    unfold ksgn at hk ⊢
    linear_combination
      (-(if b.degree (a 0) = 1 ∧ b.degree (a 1) = 1 then (-1 : K) else 1)) * h1 -
        g.tensorCoeff B b triangle (a ∘ Equiv.swap 0 1) * hk
  funext a
  have h2 := two_mul_tensorCoeff_triangle h b hG ht hanti a
  have h3 : (2 : K) ≠ 0 := two_ne_zero
  rw [Diagram.cls_fin, Diagram.cls_fin, diagramTensor_of_isMetrized ℚ h, Pi.smul_apply,
    diagramTensor_of_isMetrized ℚ h, smul_eq_mul]
  exact mul_left_cancel₀ h3 (by linear_combination h2)

/-- The character at the triangle: for a simple metrized Lie superalgebra of finite dimension
whose Killing form, the supertrace of `ad x ∘ ad y`, is `2 t` times the form, the character
sends an element of `Λ` whose underlying element is the class of the triangle to `t`. -/
theorem vogelCharacter_eq_of_val_eq_triangle [FiniteDimensional K L] (h : g.IsMetrized B)
    (hs : g.IsSimple) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) : g.vogelCharacter B u = t := by
  obtain ⟨d, ⟨w⟩⟩ := g.nonempty_homogeneousBasis
  exact vogelCharacter_eq_of_tripod h hs.1 w
    (by rw [hu]; exact diagramTensor_triangle_eq_smul_tripod h w ht)

end LieSuperalgebraB
