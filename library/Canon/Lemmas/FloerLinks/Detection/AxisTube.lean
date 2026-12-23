/-
Lemmas only: thin tubes round the lines along a coordinate.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tubes along a coordinate

Through a point runs a line on which only one coordinate changes, and space projects to it along
that coordinate.  In a tube that is much thinner than long a cut-off function changes so little
along the line that moving points towards it by that fraction turns the line direction as little as
wished, and the tube is carried into itself.

## Main definitions

* `FloerLinks.Detection.axisProj`: the projection to the line.

## Main results

* `FloerLinks.Detection.exists_axisTube`: the tube and its cut-off function.
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace FloerLinks.Detection

variable {n : ℕ}

/-- The projection to the line through `y` along which only the coordinate `i` changes. -/
def axisProj (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y + (z i - y i) • EuclideanSpace.single i (1 : ℝ)

variable {y z : EuclideanSpace ℝ (Fin n)} {i : Fin n}

/-- The coordinates of the projection. -/
theorem axisProj_apply (j : Fin n) : axisProj y i z j = if j = i then z i else y j := by
  by_cases h : j = i <;> simp [axisProj, h]

/-- The projection is smooth. -/
theorem contDiff_axisProj : ContDiff ℝ ∞ (axisProj y i) :=
  contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).smul
    contDiff_const)

/-- The offset from the line does not change along it. -/
theorem axisProj_sub_add (t : ℝ) :
    axisProj y i (z + t • EuclideanSpace.single i 1) - (z + t • EuclideanSpace.single i 1) =
      axisProj y i z - z := by
  ext j
  by_cases h : j = i <;> simp [axisProj_apply, h]

/-- **A thin tube** inside a neighbourhood of a point: a cut-off function that is one near the
point and changes along the line as little as wished in proportion to the distance from it, and
the tube is carried into itself by moving points towards the line. -/
theorem exists_axisTube (y : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W ∈ 𝓝 y) {η : ℝ} (hη : 0 < η) :
    ∃ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ ∞ χ ∧ IsCompact K ∧ K ⊆ W ∧ K ∈ 𝓝 y ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
        χ =ᶠ[𝓝 y] (fun _ => 1) ∧ (∀ z ∉ K, χ z = 0) ∧
        (∀ z ∈ K, ‖fderiv ℝ χ z (EuclideanSpace.single i 1) • (axisProj y i z - z)‖ < η) ∧
        ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, z + t • (axisProj y i z - z) ∈ K := by
  obtain ⟨d, hd, hdW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  set R := d / 2 with hR
  have hR0 : 0 < R := half_pos hd
  let α : ContDiffBump (y i) := ⟨R / 2, R, half_pos hR0, half_lt_self hR0⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, ‖deriv α s‖ ≤ M := by
    refine Continuous.bounded_above_of_compact_support ?_ ?_
    · exact (α.contDiff (n := 1)).continuous_deriv le_rfl
    · exact α.hasCompactSupport.deriv
  set ρ := min R (η / (2 * (|M| + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min hR0 (div_pos hη (by positivity))
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  set K := {z : EuclideanSpace ℝ (Fin n) | |z i - y i| ≤ R ∧ ‖axisProj y i z - z‖ ≤ ρ} with hK
  have hcp : Continuous fun z => axisProj y i z - z :=
    (contDiff_axisProj (n := n)).continuous.sub continuous_id
  have hci : Continuous fun z : EuclideanSpace ℝ (Fin n) => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hball : K ⊆ closedBall y d := by
    rintro z ⟨h₁, h₂⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z - y‖ = ‖(z i - y i) • EuclideanSpace.single i (1 : ℝ) - (axisProj y i z - z)‖ := by
          simp only [axisProj]; congr 1; abel
      _ ≤ |z i - y i| + ρ := (norm_sub_le _ _).trans (by simp [norm_smul, h₂])
      _ ≤ d := by linarith [min_le_left R (η / (2 * (|M| + 1))), hR]
  have hχ : ContDiff ℝ ∞ fun z => α (z i) * β (axisProj y i z - z) :=
    (α.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
      (β.contDiff.comp (contDiff_axisProj.sub contDiff_id))
  refine ⟨fun z => α (z i) * β (axisProj y i z - z), K, hχ,
    (isCompact_closedBall y d).of_isClosed_subset (hK ▸ (isClosed_le
      ((hci.sub continuous_const).abs) continuous_const).inter
        (isClosed_le hcp.norm continuous_const)) hball,
    hball.trans hdW, ?_, fun z => ⟨mul_nonneg α.nonneg β.nonneg, mul_le_one₀ α.le_one β.nonneg
      β.le_one⟩, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz t ht => ?_⟩
  · rw [hK]
    refine Filter.inter_mem ?_ ?_
    · exact (((hci.sub continuous_const).abs.tendsto y).eventually
        (eventually_lt_nhds (b := R) (by simpa using hR0))).mono fun z hz => le_of_lt hz
    · exact ((hcp.norm.tendsto y).eventually
        (eventually_lt_nhds (b := ρ) (by simpa [axisProj] using hρ0))).mono fun z hz => le_of_lt hz
  · filter_upwards [(hci.tendsto y).eventually α.eventuallyEq_one,
      (show Tendsto (fun z => axisProj y i z - z) (𝓝 y) (𝓝 0) from by
        simpa [axisProj] using hcp.tendsto y).eventually β.eventuallyEq_one] with z h₁ h₂
    simp [h₁, h₂]
  · rcases not_and_or.1 hz with h | h
    · simp [α.zero_of_le_dist (le_of_lt (not_le.1 h))]
    · simp [β.zero_of_le_dist (by simpa using le_of_lt (not_le.1 h))]
  · have hd' : fderiv ℝ (fun z => α (z i) * β (axisProj y i z - z)) z
        (EuclideanSpace.single i 1) = deriv α (z i) * β (axisProj y i z - z) := by
      have hdiff : DifferentiableAt ℝ (fun z => α (z i) * β (axisProj y i z - z)) z :=
        hχ.differentiable (by simp) z
      rw [← DifferentiableAt.lineDeriv_eq_fderiv hdiff, lineDeriv]
      simp only [axisProj_sub_add, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        if_pos, smul_eq_mul, mul_one]
      rw [deriv_mul_const_field, deriv_comp_const_add, add_zero]
    rw [hd', norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
    calc |deriv α (z i)| * β (axisProj y i z - z) * ‖axisProj y i z - z‖ ≤ |M| * 1 * ρ := by
          refine mul_le_mul (mul_le_mul ((hM _).trans (le_abs_self M)) β.le_one β.nonneg
            (abs_nonneg M)) hz.2 (norm_nonneg _) (by positivity)
      _ ≤ |M| * 1 * (η / (2 * (|M| + 1))) := by gcongr; exact min_le_right _ _
      _ < η := by
        rw [mul_one, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg M]
  · have e : axisProj y i (z + t • (axisProj y i z - z)) -
        (z + t • (axisProj y i z - z)) = (1 - t) • (axisProj y i z - z) := by
      ext j
      by_cases h : j = i <;> simp [axisProj_apply, h]
      ring
    refine ⟨?_, ?_⟩
    · simpa [axisProj_apply] using hz.1
    · rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hz.2

end FloerLinks.Detection

end
