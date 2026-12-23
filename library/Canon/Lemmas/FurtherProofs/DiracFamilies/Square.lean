/-
The square of a solvable operator is invertible on a part where the operator has no kernel.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.LowerOrder

/-!
# The square on a part

Let `P` be an orthogonal projection of the smooth sections such that the square of a solvable
operator `T` keeps the image of `P` up to a term `R` of order zero: on pairs of a section and a
one-form with the operator `(θ, b) ↦ (d* b, dθ + * db)` this holds for the projection to sections,
with the curvature as `R`.  If `T` has no kernel in the image of `P`, the equation `P T² u = f` has
one solution there for each `f` there, and it gains two orders.

## Main results

* `SpectralFlow.SolvableOperator.IsScaleBounded.add`, `sub`, `smul`: combinations of bounded maps.
* `SpectralFlow.SolvableOperator.exists_inverse_square`: the inverse of `P T²`.
* `SpectralFlow.SolvableOperator.exists_inverse_square_sub`: the inverse of `P T² - μ`.
* `SpectralFlow.SolvableOperator.exists_lowest_eigenvector`: the lowest eigenvector of `P T²`.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {a b : ℕ} {A B : S →ₗ[ℝ] S}

/-- The sum of bounded maps. -/
theorem IsScaleBounded.add (hA : hT.IsScaleBounded a b A) (hB : hT.IsScaleBounded a b B) :
    hT.IsScaleBounded a b (A + B) := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  refine ⟨C + D, fun u => ?_⟩
  rw [LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC u) (hD u))

/-- A multiple of a bounded map. -/
theorem IsScaleBounded.smul (hA : hT.IsScaleBounded a b A) (r : ℝ) :
    hT.IsScaleBounded a b (r • A) := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨|r| * C, fun u => ?_⟩
  rw [LinearMap.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg r)

/-- The difference of bounded maps. -/
theorem IsScaleBounded.sub (hA : hT.IsScaleBounded a b A) (hB : hT.IsScaleBounded a b B) :
    hT.IsScaleBounded a b (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact hA.add (hB.smul (-1))

variable (hT) in
/-- The shift is bounded from each order to the one below. -/
theorem isScaleBounded_shiftEquiv (m : ℕ) :
    hT.IsScaleBounded (m + 1) m hT.shiftEquiv.toLinearMap :=
  ⟨1, fun u => by rw [one_mul, pow_succ]; rfl⟩

variable {P R : End ℝ S}

/-- **The square on a part, with a spectral parameter.**  If the square of the operator keeps the
image of the projection `P` up to a term of order zero, and `μ` is no eigenvalue of its compression
to that image, the difference of the compression and `μ` is invertible there with a gain of two
orders. -/
theorem exists_inverse_square_sub (μ : ℝ) (hS : ∀ (m : ℕ) (x : Completion S),
      (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ p, hT.embed m p = x)
    (hPP : ∀ u, P (P u) = P u) (hP : P.IsSymmetric) (hPb : ∀ m, hT.IsScaleBounded m m P)
    (hR : ∀ u, T (T (P u)) = P (T (T (P u))) + R (P u)) (hRb : ∀ m, hT.IsScaleBounded m m R)
    (hinj : ∀ u, P u = u → P (T (T u)) = μ • u → u = 0) :
    ∃ G : End ℝ S, (∀ f, P (G f) = G f) ∧ (∀ f, P (T (T (G f))) - μ • G f = P f) ∧
      (∀ u, P u = u → G (P (T (T u)) - μ • u) = u) ∧ ∀ m, hT.IsScaleBounded m (m + 2) G := by
  set c := hT.shiftConst with hc
  set A := hT.shiftEquiv with hA
  set Z : End ℝ S := LinearMap.id - P - (R ∘ₗ P + μ • P) with hZ
  have hZb : ∀ m, hT.IsScaleBounded m m Z := fun m =>
    ((hT.isScaleBounded_id le_rfl).sub (hPb m)).sub (((hRb m).comp (hPb m)).add ((hPb m).smul μ))
  set L : End ℝ S := T ∘ₗ T + Z with hL
  have hLu : ∀ u, L u = T (T u) + (u - P u - (R (P u) + μ • P u)) := fun u => rfl
  have hTA : ∀ u, T u = A u + c • u := fun u => by rw [hA, shiftEquiv_apply, sub_add_cancel]
  -- on the image of the projection the operator is the compression of the square
  have hpart : ∀ u, P u = u → L u = P (T (T u)) - μ • u := fun u hu => by
    have h := hR u
    rw [hu] at h
    rw [hLu, hu, sub_self, zero_sub]
    nth_rewrite 1 [h]
    abel
  -- the complementary part of a vector with image in the part vanishes
  have hcompl : ∀ u, P (L u) = L u → P u = u := fun u hu => by
    set w := u - P u with hw
    have hPw : P w = 0 := by rw [hw, map_sub, hPP, sub_self]
    have h1 : L u = P (T (T (P u)) - μ • u) + (T (T w) + w) := by
      have h := sub_eq_of_eq_add (hR u)
      rw [hLu, hw, map_sub, map_sub, map_sub, map_smul, ← h]
      abel
    have h2 : T (T w) + w = P (T (T w)) := by
      rw [h1, map_add, map_add, hPP, hPw, add_zero, add_left_cancel_iff] at hu
      exact hu.symm
    have h3 : ⟪T w, T w⟫ + ⟪w, w⟫ = 0 := by
      rw [hT.isSymmetric, ← inner_add_right, h2, ← hP, hPw, inner_zero_left]
    have h4 : ⟪w, w⟫ = 0 := le_antisymm (by linarith [real_inner_self_nonneg (x := T w)])
      real_inner_self_nonneg
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h4)).symm
  have hker : ∀ u, L u = 0 → u = 0 := fun u hu => by
    have h1 := hcompl u (by rw [hu, map_zero])
    exact hinj u h1 (sub_eq_zero.1 ((hpart u h1).symm.trans hu))
  obtain ⟨G, hG1, hG2, hGb⟩ := hT.exists_inverse_of_lowerOrder (r := 1) (L := L)
    (B := (2 * c) • A.toLinearMap + c ^ 2 • LinearMap.id + Z) (fun u => by
      simp only [hL, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe, hTA, map_add, map_smul, smul_add, smul_smul]
      rw [show A ^ (1 + 1) = A * A from pow_two A, LinearEquiv.mul_apply, two_mul, add_smul,
        pow_two]
      abel)
    (fun m => (((isScaleBounded_shiftEquiv hT m).smul _).add
      ((hT.isScaleBounded_id m.le_succ).smul _)).add
        ((hT.isScaleBounded_id m.le_succ).comp (hZb (m + 1)))) hS hker
  have hG3 : ∀ f, P (G (P f)) = G (P f) := fun f => hcompl _ (by rw [hG1, hPP])
  refine ⟨G ∘ₗ P, hG3, fun f => ?_, fun u hu => ?_, fun m => (hGb m).comp (hPb m)⟩
  · exact (hpart _ (hG3 f)).symm.trans (hG1 _)
  · rw [LinearMap.comp_apply, map_sub, hPP, map_smul, hu, ← hpart u hu, hG2]

/-- **The square on a part.**  If the square of the operator keeps the image of the projection `P`
up to a term of order zero, and the operator has no kernel there, the compression of the square is
invertible there with a gain of two orders. -/
theorem exists_inverse_square (hS : ∀ (m : ℕ) (x : Completion S),
      (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ p, hT.embed m p = x)
    (hPP : ∀ u, P (P u) = P u) (hP : P.IsSymmetric) (hPb : ∀ m, hT.IsScaleBounded m m P)
    (hR : ∀ u, T (T (P u)) = P (T (T (P u))) + R (P u)) (hRb : ∀ m, hT.IsScaleBounded m m R)
    (hinj : ∀ u, T (P u) = 0 → P u = 0) :
    ∃ G : End ℝ S, (∀ f, P (G f) = G f) ∧ (∀ f, P (T (T (G f))) = P f) ∧
      (∀ u, P u = u → G (P (T (T u))) = u) ∧ ∀ m, hT.IsScaleBounded m (m + 2) G := by
  simpa using exists_inverse_square_sub 0 hS hPP hP hPb hR hRb fun u hu h0 => by
    have h1 : ⟪T u, T u⟫ = 0 := by
      rw [hT.isSymmetric]
      nth_rewrite 1 [← hu]
      rw [hP, h0, zero_smul, inner_zero_right]
    rw [← hu]
    exact hinj u (by rw [hu]; exact inner_self_eq_zero.mp h1)

/-- **The lowest eigenvector of the square on a part.**  If the square of the operator keeps the
image of the projection `P` up to a term of order zero, the quotient of `‖T v‖²` and `‖v‖²` has a
minimum on that image, which is an eigenvalue of the compression of the square. -/
theorem exists_lowest_eigenvector (hS : ∀ (m : ℕ) (x : Completion S),
      (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ p, hT.embed m p = x)
    (hPP : ∀ u, P (P u) = P u) (hP : P.IsSymmetric) (hPb : ∀ m, hT.IsScaleBounded m m P)
    (hR : ∀ u, T (T (P u)) = P (T (T (P u))) + R (P u)) (hRb : ∀ m, hT.IsScaleBounded m m R)
    {w : S} (hw : P w = w) (hw0 : w ≠ 0) :
    ∃ (μ : ℝ) (u : S), P u = u ∧ ‖u‖ = 1 ∧ P (T (T u)) = μ • u ∧
      ∀ v, P v = v → μ * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
  set s : Set ℝ := {r | ∃ v, P v = v ∧ ‖v‖ = 1 ∧ ‖T v‖ ^ 2 = r} with hs
  have hunit (v : S) (hv : P v = v) (hv0 : v ≠ 0) : ‖T v‖ ^ 2 / ‖v‖ ^ 2 ∈ s :=
    ⟨‖v‖⁻¹ • v, by rw [map_smul, hv], norm_smul_inv_norm hv0, by
      rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, mul_comm, div_eq_mul_inv]⟩
  have hbdd : BddBelow s := ⟨0, by rintro _ ⟨v, -, -, rfl⟩; positivity⟩
  set μ := sInf s with hμ
  have hle (v : S) (hv : P v = v) : μ * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact (le_div_iff₀ (by positivity)).1 (csInf_le hbdd (hunit v hv hv0))
  by_contra! h
  have hinj (u : S) (hu : P u = u) (hu' : P (T (T u)) = μ • u) : u = 0 := by
    by_contra hu0
    obtain ⟨v, hv, hv'⟩ := h μ (‖u‖⁻¹ • u) (by rw [map_smul, hu]) (norm_smul_inv_norm hu0)
      (by rw [map_smul, map_smul, map_smul, hu', smul_comm])
    exact hv'.not_ge (hle v hv)
  obtain ⟨G, hG, hG', -, hGb⟩ := exists_inverse_square_sub μ hS hPP hP hPb hR hRb hinj
  obtain ⟨C, hC⟩ := hGb 0
  obtain ⟨D, hD, hD'⟩ := hT.exists_norm_pow_le (Nat.zero_le 2)
  set K := D * |C| with hK
  have hK0 : 0 < K + 1 := by positivity
  obtain ⟨_, ⟨v, hv, hv1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨_, hunit w hw hw0⟩
    (lt_add_of_pos_right μ (inv_pos.2 hK0))
  have hGv : ‖G v‖ ≤ K := (hD' _).trans (mul_le_mul_of_nonneg_left ((hC v).trans (by
    rw [pow_zero, LinearEquiv.coe_one, id, hv1, mul_one]
    exact le_abs_self C)) hD)
  -- the form of `P T² - μ` on the solution `G v` and on the part
  have hform (x : S) (hx : P x = x) : ⟪T (G v), T x⟫ = μ * ⟪G v, x⟫ + ⟪v, x⟫ := by
    have h1 := hG' v
    rw [hv, sub_eq_iff_eq_add] at h1
    rw [← hT.isSymmetric, ← hx, ← hP, h1, inner_add_left, real_inner_smul_left, hx, add_comm]
  have h1 := hle (G v - (K + 1) • v) (by rw [map_sub, map_smul, hG, hv])
  have h2 : ⟪v, G v⟫ ≤ K := (real_inner_le_norm _ _).trans (by rwa [hv1, one_mul])
  have h3 := hform (G v) (hG v)
  have h4 := hform v hv
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
  rw [real_inner_self_eq_norm_sq, hv1] at h4
  rw [map_sub, map_smul, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hK0, hv1, h3,
    h4] at h1
  have h5 : (K + 1) * (K + 1)⁻¹ = 1 := mul_inv_cancel₀ hK0.ne'
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hK0 hK0)]

end SpectralFlow.SolvableOperator
