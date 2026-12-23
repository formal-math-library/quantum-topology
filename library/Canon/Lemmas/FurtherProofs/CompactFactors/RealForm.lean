import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Lie.MatrixGroup.CompactForm

/-!
# The real form of a compact group and the simple factors

The complexified Lie algebra of a compact group of unitary matrices is the sum of its simple
factors.  The conjugation of the real form maps each factor to itself, because different factors are
orthogonal for the trace form, which is definite on the real form.  So the projections to the
factors preserve the Lie algebra of the group.

## Main results

* `LieHom.lie_apply_eq_zero`: complementary projections have commuting images.
* `LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.mem_lieAlgebra_iff`: the real form consists of
  the skew-Hermitian matrices.
* `LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.map_mem_lieAlgebra`: projections to factors
  preserve it.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The images of complementary projections of a Lie algebra commute. -/
theorem LieHom.lie_apply_eq_zero {R L J : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Fintype J] {P : J → L →ₗ⁅R⁆ L} (hP : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0)
    (hsum : ∀ x, ∑ j, P j x = x) {i j : J} (h : i ≠ j) (x y : L) : ⁅P i x, P j y⁆ = 0 := by
  rw [← hsum ⁅P i x, P j y⁆]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [LieHom.map_lie]
  rcases eq_or_ne k i with rfl | hk
  · rw [hP k j h, lie_zero]
  · rw [hP k i hk, zero_lie]

namespace LieAlgebra.IsKilling.IsSimplyConnectedCompactForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hG : IsSimplyConnectedCompactForm G φ)

include hG

/-- An element of the complexified Lie algebra has a real and an imaginary part. -/
theorem exists_eq_add_smul (x : L) : ∃ a b, φ a ∈ Gauge.lieAlgebra G ∧ φ b ∈ Gauge.lieAlgebra G ∧
    x = a + Complex.I • b := by
  obtain ⟨K, hK, hspan⟩ := hG.exists_realForm
  have hx : x ∈ Submodule.span ℂ (K : Set L) := hspan ▸ Submodule.mem_top
  simp only [← hK]
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x, 0, hx, zero_mem K, by simp⟩
  | zero => exact ⟨0, 0, zero_mem K, zero_mem K, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨c, d, hc, hd, rfl⟩ := hy
    exact ⟨a + c, b + d, add_mem ha hc, add_mem hb hd, by rw [smul_add]; abel⟩
  | smul z x _ hx =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    refine ⟨z.re • a - z.im • b, z.im • a + z.re • b, sub_mem (K.smul_mem _ ha) (K.smul_mem _ hb),
      add_mem (K.smul_mem _ ha) (K.smul_mem _ hb), ?_⟩
    simp only [← Complex.coe_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    match_scalars
    · ring
    · linear_combination (z.im : ℂ) * Complex.I_mul_I

variable (hu : G ≤ unitaryGroup n ℂ)

omit hG in
include hu in
/-- The Lie algebra of a group of unitary matrices consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg {X : Matrix n n ℂ} (hX : X ∈ Gauge.lieAlgebra G) : Xᴴ = -X :=
  Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hu (hX t)

include hu

/-- The complexified Lie algebra has a conjugation. -/
theorem exists_eq_neg_conjTranspose (x : L) : ∃ y, φ y = -(φ x)ᴴ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hG.exists_eq_add_smul x
  refine ⟨a - Complex.I • b, ?_⟩
  simp [conjTranspose_eq_neg hu ha, conjTranspose_eq_neg hu hb, sub_eq_add_neg, add_comm]

/-- The Lie algebra of the group consists of the skew-Hermitian matrices of its complexification. -/
theorem mem_lieAlgebra_iff {x : L} : φ x ∈ Gauge.lieAlgebra G ↔ (φ x)ᴴ = -φ x := by
  refine ⟨conjTranspose_eq_neg hu, fun hx => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hG.exists_eq_add_smul x
  have h : φ b = 0 := by
    rw [map_add, map_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_eq_neg hu ha,
      conjTranspose_eq_neg hu hb, neg_add, add_right_inj, RCLike.star_def, Complex.conj_I,
      neg_smul_neg, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at hx
    exact (smul_eq_zero.1 hx).resolve_left (by simp)
  simpa [h] using ha

variable {J : Type*} [Fintype J] {P : J → L →ₗ⁅ℂ⁆ L} (hP : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0)
  (hsum : ∀ x, ∑ j, P j x = x) (hcentre : ∀ j x, (∀ y, ⁅P j x, P j y⁆ = 0) → P j x = 0)

include hP hsum hcentre

/-- **The projections to the simple factors preserve the Lie algebra of the group.** -/
theorem map_mem_lieAlgebra {x : L} (hx : φ x ∈ Gauge.lieAlgebra G) (j : J) :
    φ (P j x) ∈ Gauge.lieAlgebra G := by
  classical
  have hself {j : J} {w : L} (hw : ∀ i, i ≠ j → P i w = 0) : P j w = w :=
    (Finset.sum_eq_single j (fun i _ hi => hw i hi) (by simp)).symm.trans (hsum w)
  -- the conjugation maps each factor to itself
  have key {j k : J} (hkj : k ≠ j) {x y : L} (hy : φ y = -(φ (P j x))ᴴ) : P k y = 0 := by
    refine hcentre k y fun c => ?_
    obtain ⟨c', hc'⟩ := hG.exists_eq_neg_conjTranspose hu (P k c)
    have hyc : ⁅P k y, P k c⁆ = ⁅y, P k c⁆ := by
      have h := hself (j := k) (w := ⁅y, P k c⁆) fun i hi => by
        rw [LieHom.map_lie, hP i k hi, lie_zero]
      rw [← h, LieHom.map_lie, hself fun i hi => hP i k hi c]
    have hw : P j ⁅c', P j x⁆ = ⁅c', P j x⁆ := hself fun i hi => by
      rw [LieHom.map_lie, hP i j hi, lie_zero]
    have hstar : (φ ⁅P k y, P k c⁆)ᴴ = φ ⁅c', P j x⁆ := by
      rw [hyc, hG.map_lie, hG.map_lie, hc', hy]
      simp
    refine hG.injective (trace_mul_conjTranspose_self_eq_zero_iff.1 ?_ |>.trans (map_zero φ).symm)
    rw [hstar, hG.map_lie, sub_mul, trace_sub, mul_assoc, mul_assoc, ← hw]
    have h0 : φ (P k c) * φ (P j ⁅c', P j x⁆) = φ (P j ⁅c', P j x⁆) * φ (P k c) :=
      sub_eq_zero.1 (by rw [← hG.map_lie, LieHom.lie_apply_eq_zero hP hsum hkj, map_zero])
    rw [h0, ← mul_assoc, trace_mul_comm, sub_self]
  choose y hy using fun j => hG.exists_eq_neg_conjTranspose hu (P j x)
  have hsum' : ∑ j, y j = x := hG.injective (by
    rw [map_sum, Finset.sum_congr rfl fun j _ => hy j, Finset.sum_neg_distrib,
      ← conjTranspose_sum, ← map_sum, hsum, (hG.mem_lieAlgebra_iff hu).1 hx, neg_neg])
  have hyj : P j x = y j := by
    rw [← hsum', map_sum, Finset.sum_eq_single j (fun i _ hi => key hi.symm (hy i)) (by simp)]
    exact hself fun i hi => key hi (hy j)
  rw [hG.mem_lieAlgebra_iff hu, ← neg_eq_iff_eq_neg, ← hy, hyj]

end LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
