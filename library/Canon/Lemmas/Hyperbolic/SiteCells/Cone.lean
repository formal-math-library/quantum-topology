/-
The future cone of the Lorentzian space of Hermitian two by two matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The future cone of Hermitian matrices

The Hermitian matrix `(α, w; conj w, β)` is the triple `(α, β, w)`. Its determinant is a quadratic
form of signature `(1, 3)`; the positive semidefinite matrices are the closed future cone and the
positive definite ones the open future cone. Twice the polar form of the determinant is the form
in which horospherical and distance functions of hyperbolic space are linear.

## Main results

* `Hyperbolic.SiteCells.polar_nonneg`, `polar_pos`: the polar form is nonnegative on the closed
  cone and positive if one argument is in the open cone and the other is not zero.
* `Hyperbolic.SiteCells.add_mem_future`: the open cone absorbs the closed cone.
* `Hyperbolic.SiteCells.isCompact_le`: the order intervals of the closed cone are compact.
-/

noncomputable section

open Complex ComplexConjugate Set

namespace Hyperbolic.SiteCells

/-- The space of Hermitian two by two matrices, as triples of two diagonal entries and one
off-diagonal entry. -/
abbrev Space : Type := ℝ × ℝ × ℂ

/-- The determinant. -/
def quad (x : Space) : ℝ := x.1 * x.2.1 - normSq x.2.2

/-- The polar form of the determinant, `quad (x + y) - quad x - quad y`. -/
def polar : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.2.1 + x.2.1 * y.1 - 2 * (x.2.2 * conj y.2.2).re)
    (fun x x' y => by simp [add_mul]; ring)
    (fun c x y => by simp; ring)
    (fun x y y' => by simp [mul_add]; ring)
    (fun c x y => by simp; ring)

/-- The value of the polar form. -/
theorem polar_apply (x y : Space) :
    polar x y = x.1 * y.2.1 + x.2.1 * y.1 - 2 * (x.2.2 * conj y.2.2).re := rfl

/-- The polar form is symmetric. -/
theorem polar_comm (x y : Space) : polar x y = polar y x := by
  simp [polar_apply]; ring

/-- The polar form on the diagonal is twice the determinant. -/
theorem polar_self (x : Space) : polar x x = 2 * quad x := by
  simp [polar_apply, quad, normSq_apply]; ring

/-- The determinant of a sum. -/
theorem quad_add (x y : Space) : quad (x + y) = quad x + quad y + polar x y := by
  simp [quad, polar_apply, normSq_apply]; ring

/-- The determinant is homogeneous of degree two. -/
theorem quad_smul (c : ℝ) (x : Space) : quad (c • x) = c ^ 2 * quad x := by
  simp [quad, normSq_apply]; ring

/-- The determinant is continuous. -/
theorem continuous_quad : Continuous quad := by
  unfold quad
  fun_prop

/-- The value of the polar form at a fixed first argument is continuous. -/
theorem continuous_polar (x : Space) : Continuous fun y => polar x y :=
  LinearMap.continuous_of_finiteDimensional _

/-- The open future cone: the positive definite matrices. -/
def future : Set Space := {x | 0 < x.1 ∧ 0 < quad x}

/-- The closed future cone: the positive semidefinite matrices. -/
def causal : Set Space := {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ quad x}

/-- The second diagonal entry of a positive definite matrix is positive. -/
theorem snd_pos_of_mem_future {x : Space} (hx : x ∈ future) : 0 < x.2.1 := by
  obtain ⟨h₁, h₂⟩ := hx
  unfold quad at h₂
  nlinarith [normSq_nonneg x.2.2]

/-- The open cone lies in the closed one. -/
theorem future_subset_causal : future ⊆ causal := fun _ hx =>
  ⟨hx.1.le, (snd_pos_of_mem_future hx).le, hx.2.le⟩

/-- The open cone is open. -/
theorem isOpen_future : IsOpen future :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_quad)

/-- The closed cone is closed. -/
theorem isClosed_causal : IsClosed causal :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
      (isClosed_le continuous_const continuous_quad))

/-- The vertex of the cone is not in the open cone. -/
theorem zero_notMem_future : (0 : Space) ∉ future := fun h => lt_irrefl _ h.1

/-- The open cone is invariant under positive scalings. -/
theorem smul_mem_future {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ future) : c • x ∈ future :=
  ⟨by simpa using mul_pos hc hx.1, by rw [quad_smul]; exact mul_pos (pow_pos hc 2) hx.2⟩

/-- The closed cone is invariant under nonnegative scalings. -/
theorem smul_mem_causal {c : ℝ} (hc : 0 ≤ c) {x : Space} (hx : x ∈ causal) : c • x ∈ causal :=
  ⟨by simpa using mul_nonneg hc hx.1, by simpa using mul_nonneg hc hx.2.1,
    by rw [quad_smul]; exact mul_nonneg (sq_nonneg c) hx.2.2⟩

/-- The product of the moduli bounds twice the mixed term of the polar form. -/
theorem re_mul_conj_le (w w' : ℂ) : (w * conj w').re ≤ ‖w‖ * ‖w'‖ := by
  simpa using re_le_norm (w * conj w')

/-- The modulus of the off-diagonal entry is at most the root of the product of the diagonal. -/
theorem norm_sq_le_of_mem_causal {x : Space} (hx : x ∈ causal) :
    ‖x.2.2‖ ^ 2 ≤ x.1 * x.2.1 := by
  have := hx.2.2
  rw [quad, ← Complex.sq_norm] at this
  linarith

/-- The polar form is nonnegative on the closed cone. -/
theorem polar_nonneg {x y : Space} (hx : x ∈ causal) (hy : y ∈ causal) : 0 ≤ polar x y := by
  have hx' := norm_sq_le_of_mem_causal hx
  have hy' := norm_sq_le_of_mem_causal hy
  rw [polar_apply]
  nlinarith [re_mul_conj_le x.2.2 y.2.2, sq_nonneg (x.1 * y.2.1 - x.2.1 * y.1),
    mul_le_mul hx' hy' (sq_nonneg _) (mul_nonneg hx.1 hx.2.1), norm_nonneg x.2.2,
    norm_nonneg y.2.2, mul_nonneg hx.1 hy.2.1, mul_nonneg hx.2.1 hy.1,
    mul_nonneg (norm_nonneg x.2.2) (norm_nonneg y.2.2)]

/-- The closed cone is closed under sums. -/
theorem add_mem_causal {x y : Space} (hx : x ∈ causal) (hy : y ∈ causal) : x + y ∈ causal :=
  ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, by
    rw [quad_add]; linarith [hx.2.2, hy.2.2, polar_nonneg hx hy]⟩

/-- The open cone absorbs the closed cone. -/
theorem add_mem_future {x y : Space} (hx : x ∈ future) (hy : y ∈ causal) : x + y ∈ future :=
  ⟨add_pos_of_pos_of_nonneg hx.1 hy.1, by
    rw [quad_add]
    linarith [hx.2, hy.2.2, polar_nonneg (future_subset_causal hx) hy]⟩

/-- The polar form of a point of the open cone and a nonzero point of the closed cone is
positive. -/
theorem polar_pos {x y : Space} (hx : x ∈ future) (hy : y ∈ causal) (hy0 : y ≠ 0) :
    0 < polar x y := by
  obtain ⟨c, hc, hxc⟩ : ∃ c : ℝ, 0 < c ∧ x - c • y ∈ future := by
    have h : Continuous fun c : ℝ => x - c • y := by fun_prop
    have hmem := (isOpen_future.preimage h).mem_nhds
      (show (0 : ℝ) ∈ (fun c : ℝ => x - c • y) ⁻¹' future by simpa using hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨ε / 2, by linarith, hball (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]; linarith)⟩
  refine lt_of_le_of_ne (polar_nonneg (future_subset_causal hx) hy) fun h => hy0 ?_
  have h1 : polar (x - c • y) y = polar x y - c * (2 * quad y) := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, polar_self, smul_eq_mul]
  have h2 := polar_nonneg (future_subset_causal hxc) hy
  have hq : quad y = 0 := by nlinarith [hy.2.2]
  have hpe : x.1 * y.2.1 + x.2.1 * y.1 = 2 * (x.2.2 * conj y.2.2).re := by
    have := h.symm
    rw [polar_apply] at this
    linarith
  have hn : ‖y.2.2‖ ^ 2 = y.1 * y.2.1 := by
    rw [quad, ← Complex.sq_norm] at hq
    linarith
  have hx' : ‖x.2.2‖ ^ 2 < x.1 * x.2.1 := by
    have := hx.2
    rw [quad, ← Complex.sq_norm] at this
    linarith
  have hw : y.2.2 = 0 := by
    rw [← norm_eq_zero]
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg y.2.2) (Ne.symm hne)
    nlinarith [re_mul_conj_le x.2.2 y.2.2, sq_nonneg (x.1 * y.2.1 - x.2.1 * y.1),
      mul_lt_mul_of_pos_right hx' (pow_pos hpos 2), norm_nonneg x.2.2,
      mul_nonneg (norm_nonneg x.2.2) hpos.le, mul_nonneg hx.1.le hy.2.1,
      mul_nonneg (snd_pos_of_mem_future hx).le hy.1]
  rw [hw] at hpe
  simp only [map_zero, mul_zero, zero_re] at hpe
  have hA := mul_nonneg hx.1.le hy.2.1
  have hB := mul_nonneg (snd_pos_of_mem_future hx).le hy.1
  have hy1 : y.1 = 0 := (mul_eq_zero.1 (by linarith : x.2.1 * y.1 = 0)).resolve_left
    (snd_pos_of_mem_future hx).ne'
  have hy2 : y.2.1 = 0 := (mul_eq_zero.1 (by linarith : x.1 * y.2.1 = 0)).resolve_left hx.1.ne'
  exact Prod.ext hy1 (Prod.ext hy2 hw)

/-- A point of the boundary of the closed cone has determinant zero. -/
theorem quad_eq_zero_of_mem_causal {x : Space} (hx : x ∈ causal) (h : x ∉ future) :
    quad x = 0 := by
  rcases hx.2.2.lt_or_eq with hq | hq
  · exact absurd ⟨lt_of_le_of_ne hx.1 fun h0 => by
      have : quad x ≤ 0 := by rw [quad, ← h0]; simp [normSq_nonneg]
      linarith, hq⟩ h
  · exact hq.symm

/-- Two boundary points of the closed cone with polar form zero are linearly dependent. -/
theorem exists_smul_eq_of_polar_eq_zero {x y : Space} (hx : x ∈ causal) (hy : y ∈ causal)
    (hy0 : y ≠ 0) (h : polar y x = 0) : ∃ c : ℝ, c • y = x := by
  by_cases hxf : x ∈ future
  · exact absurd (by rw [polar_comm]; exact h) (polar_pos hxf hy hy0).ne'
  by_cases hyf : y ∈ future
  · by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · exact absurd h (polar_pos hyf hx hx0).ne'
  have hqx := quad_eq_zero_of_mem_causal hx hxf
  have hqy := quad_eq_zero_of_mem_causal hy hyf
  by_cases hy1 : y.1 = 0
  · have hw : y.2.2 = 0 := by
      simpa [quad, hy1, normSq_eq_zero] using hqy
    have hy2 : y.2.1 ≠ 0 := fun h0 => hy0 (Prod.ext hy1 (Prod.ext h0 hw))
    have hx1 : x.1 = 0 := by
      rw [polar_apply, hy1, hw] at h
      simpa [hy2] using h
    have hxw : x.2.2 = 0 := by simpa [quad, hx1, normSq_eq_zero] using hqx
    exact ⟨x.2.1 / y.2.1, Prod.ext (by simp [hy1, hx1])
      (Prod.ext (by simp [hy2]) (by simp [hw, hxw]))⟩
  · set c := x.1 / y.1 with hc
    have hcx : x.1 = c * y.1 := by rw [hc, div_mul_cancel₀ _ hy1]
    simp only [polar_apply, quad, normSq_apply, mul_re, conj_re, conj_im] at h hqx hqy
    have hw : (x.2.2.re - c * y.2.2.re) ^ 2 + (x.2.2.im - c * y.2.2.im) ^ 2 = 0 := by
      rw [hcx] at h hqx
      linear_combination c * h - hqx - c ^ 2 * hqy
    have hre : x.2.2.re = c * y.2.2.re := sub_eq_zero.1 ((sq_eq_zero_iff).1 (le_antisymm
      (by nlinarith) (sq_nonneg _)))
    have him : x.2.2.im = c * y.2.2.im := sub_eq_zero.1 ((sq_eq_zero_iff).1 (le_antisymm
      (by nlinarith) (sq_nonneg _)))
    have h2 : x.2.1 = c * y.2.1 := by
      rw [hcx, hre, him] at h
      exact mul_left_cancel₀ hy1 (by linear_combination h - 2 * c * hqy)
    exact ⟨c, Prod.ext (by simp [hcx]) (Prod.ext (by simp [h2])
      (Complex.ext (by simp [hre]) (by simp [him])))⟩

/-- The part of the closed cone below a point is compact. -/
theorem isCompact_le (y : Space) : IsCompact {z | z ∈ causal ∧ y - z ∈ causal} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_causal.inter (isClosed_causal.preimage (continuous_const.sub continuous_id))) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨|y.1| + |y.2.1| + |y.1 * y.2.1| + 1, fun z hz => ?_⟩
  obtain ⟨hz, hyz⟩ := hz
  have h1 : z.1 ≤ y.1 := by simpa using hyz.1
  have h2 : z.2.1 ≤ y.2.1 := by simpa using hyz.2.1
  have h3 : ‖z.2.2‖ ≤ |y.1 * y.2.1| + 1 := by
    nlinarith [norm_sq_le_of_mem_causal hz, mul_le_mul h1 h2 hz.2.1 (hz.1.trans h1),
      le_abs_self (y.1 * y.2.1), norm_nonneg z.2.2, sq_nonneg (‖z.2.2‖ - 1)]
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hz.1, abs_of_nonneg hz.2.1,
    max_le_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [le_abs_self y.1, le_abs_self y.2.1, abs_nonneg y.1, abs_nonneg y.2.1,
      abs_nonneg (y.1 * y.2.1)]

end Hyperbolic.SiteCells
