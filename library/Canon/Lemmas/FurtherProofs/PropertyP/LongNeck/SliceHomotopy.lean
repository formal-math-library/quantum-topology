/-
Unit functions on a slice which come from a surface.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitHomotopy

/-!
# Unit functions from a surface

A smooth function with values in the unit quaternions which factors through a surface misses a
point of the three-sphere, so that it is homotopic to one.

## Main definition

* `FurtherProofs.PropertyP.IsSliceHomotopy H`: homotopies of unit functions on the slice from one.

## Main result

* `FurtherProofs.PropertyP.exists_isSliceHomotopy`
-/

open scoped Manifold ContDiff Quaternion
open Set Module AffineMap Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
  {S : Type*} [TopologicalSpace S] [ChartedSpace K S] [IsManifold I ∞ S]
  [SecondCountableTopology S] {v : S → ℍ[ℝ]}

/-- A unit function on a manifold of dimension at most two misses a point. -/
theorem exists_ne_neg (hF : finrank ℝ F ≤ 2) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ c ≠ -1 ∧ ∀ x, v x ≠ -c := by
  have h1 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) 1 fun p : ℝ × S => p.1 • v p.2 :=
    (contMDiff_fst.smul (hv.comp contMDiff_snd)).of_le (by simp)
  have h2 : finrank ℝ (ℝ × F) < finrank ℝ ℍ[ℝ] := by
    rw [finrank_prod, finrank_self, Quaternion.finrank_eq_four]
    omega
  have h3 : IsOpen {q : ℍ[ℝ] | q.re < 0} := isOpen_lt Quaternion.continuous_re continuous_const
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨q, hq, hq'⟩ := (dense_compl_image_of_contMDiffOn isOpen_univ h1.contMDiffOn
    h2).inter_open_nonempty _ h3 ⟨-1, by simp⟩
  have h4 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simp [h] at hq
  refine ⟨-(‖q‖⁻¹ • q), by rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4],
    fun h => ?_, fun x h => hq' ⟨(‖q‖, x), trivial, ?_⟩⟩
  · have h5 := congrArg (fun x : ℍ[ℝ] => x.re) (neg_injective h)
    have h6 : ‖q‖⁻¹ * q.re < 0 := mul_neg_of_pos_of_neg (by positivity) hq
    simp only [Quaternion.re_smul, Quaternion.re_one, smul_eq_mul] at h5
    linarith
  · simp only [h, neg_neg, smul_smul, mul_inv_cancel₀ h4, one_smul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N]

variable (J) in
/-- The functions `H` join one to an invariant unit function on the slice. -/
structure IsSliceHomotopy (G : Type*) [Group G] [MulAction G N] (H : ℝ × N → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ H
  norm_eq (p : ℝ × N) : ‖H p‖ = 1
  smul_eq (g : G) (t : ℝ) (y : N) : H (t, g • y) = H (t, y)
  apply_zero (y : N) : H (0, y) = 1

/-- **Unit functions from a surface** are homotopic to one. -/
theorem exists_isSliceHomotopy (hF : finrank ℝ F ≤ 2) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ x, ‖v x‖ = 1) {p : N → S} (hp : ContMDiff J I ∞ p)
    (hpG : ∀ (g : G) y, v (p (g • y)) = v (p y)) :
    ∃ H : ℝ × N → ℍ[ℝ], IsSliceHomotopy J G H ∧ ∀ y, H (1, y) = v (p y) := by
  obtain ⟨c, hc, hc1, hcv⟩ := exists_ne_neg hF hv
  have hcw x : ‖star c * v x‖ = 1 := by rw [norm_mul, norm_star, hc, hv1, one_mul]
  have hcc := self_mul_star_of_norm_eq_one hc
  have h1 x (t : ℝ) : lineMap 1 (star c * v x) t ≠ (0 : ℍ[ℝ]) :=
    lineMap_one_ne_zero (hcw x) (fun h => hcv x (by
      rw [← one_mul (v x), ← hcc, mul_assoc, h, mul_neg, mul_one])) t
  refine ⟨fun q => unitSegment (q.1, c) * unitSegment (q.1, star c * v (p q.2)),
    ⟨fun q => ?_, fun q => ?_, fun g t y => ?_, fun y => ?_⟩, fun y => ?_⟩
  · have h2 : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × N => star c * v (p q.2)) q :=
      (contDiff_const.mul contDiff_id).contDiffAt.comp_contMDiffAt
        (g := fun w : ℍ[ℝ] => star c * w) ((hv.comp (hp.comp contMDiff_snd)) q)
    have h3 : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × N => unitSegment (q.1, c)) q :=
      (contDiffAt_unitSegment (lineMap_one_ne_zero hc hc1 q.1)).comp_contMDiffAt
        (f := fun q : ℝ × N => (q.1, c)) (contMDiffAt_fst.prodMk_space contMDiffAt_const)
    exact contDiff_mul.contDiffAt.comp_contMDiffAt (h3.prodMk_space
      ((contDiffAt_unitSegment (h1 (p q.2) q.1)).comp_contMDiffAt
        (f := fun q : ℝ × N => (q.1, star c * v (p q.2))) (contMDiffAt_fst.prodMk_space h2)))
  · rw [norm_mul, norm_unitSegment (lineMap_one_ne_zero hc hc1 _), norm_unitSegment (h1 _ _),
      one_mul]
  · simp only [hpG]
  · simp only [unitSegment_zero, mul_one]
  · simp only [unitSegment_one hc, unitSegment_one (hcw _), ← mul_assoc, hcc, one_mul]

end FurtherProofs.PropertyP
