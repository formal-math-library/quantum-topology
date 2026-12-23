/-
Gauge transformations which carry a connection near to the same model.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearlyParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakGauge

/-!
# Two gauge transformations on a neck

On a closed manifold, or on a neck over it, let two gauge transformations carry a connection near to
the same connection of the slice, which has a gap.  Then they are close to each other up to the
sign at each point.  On connected sets the sign is the same at all points.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.forall_norm_sub_le_or`: connected sets.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_norm_sub_le_or`: closed manifolds.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_norm_sub_le_or_slice`: necks.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- A unit quaternion which is nearly real is close to `1` or to `-1`. -/
theorem norm_sub_one_le_or {a : ℍ[ℝ]} (ha : ‖a‖ = 1) :
    ‖a - 1‖ ≤ ‖a - star a‖ ∨ ‖a + 1‖ ≤ ‖a - star a‖ := by
  have h1 (b : ℍ[ℝ]) : ‖b‖ ^ 2 = b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 := h1 a
  have h3 := h1 (a - 1)
  have h4 := h1 (a + 1)
  have h5 := h1 (a - star a)
  rw [ha] at h2
  simp only [Quaternion.re_sub, Quaternion.re_add, Quaternion.re_one, Quaternion.imI_sub,
    Quaternion.imI_add, Quaternion.imI_one, Quaternion.imJ_sub, Quaternion.imJ_add,
    Quaternion.imJ_one, Quaternion.imK_sub, Quaternion.imK_add, Quaternion.imK_one,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h3 h4 h5
  rcases le_total 0 a.re with h | h
  · refine Or.inl (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith
  · refine Or.inr (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A X Y : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : N → ℍ[ℝ]} {y : N}

/-- If `u` carries `A` near to `X` and `v` carries it near to `Y`, then their quotient carries `X`
near to `Y`. -/
theorem norm_defect_inv_mul_le (hu : F.IsSmoothAt u y) (hu1 : ‖u y‖ = 1) (hv : F.IsSmoothAt v y)
    (hv1 : ‖v y‖ = 1) : ‖F.defect X Y (fun z => (u z)⁻¹ * v z) y‖ ≤
      ‖F.gaugeTransform v A y - Y y‖ + ‖F.gaugeTransform u A y - X y‖ := by
  have hu0 : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have hv0 : v y ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
  refine le_trans (le_of_eq (congrArg norm (PiLp.ext fun i => ?_)))
    (norm_unit_mul_sub_mul_unit_le (p := (u y)⁻¹ * v y) (by simp [hu1, hv1]) _ _)
  have h1 := defect_mul_apply (B := A) (A := F.gaugeTransform u A) (C := F.gaugeTransform v A)
    (isSmoothAt_inv hu hu0).isDiffAt hv.isDiffAt i
  rw [defect_gaugeTransform_inv hu hu0, defect_gaugeTransform hv0] at h1
  simp only [defect_apply, PiLp.zero_apply, PiLp.sub_apply, zero_mul, mul_zero, add_zero] at h1 ⊢
  refine sub_eq_zero.1 (Eq.trans ?_ h1)
  noncomm_ring

/-- The covariant derivative of the imaginary part of a section. -/
theorem norm_covForm_sub_star_le (hX : ∀ i, (X y i).re = 0) (hu : F.IsDiffAt u y) :
    ‖F.covForm X (fun z => u z - star (u z)) y‖ ≤ 2 * ‖F.defect X X u y‖ := by
  set D := F.defect X X u y with hD
  have h1 : F.covForm X (fun z => u z - star (u z)) y =
      D - WithLp.toLp 2 fun i => star (D i) := PiLp.ext fun i => by
    rw [covForm_apply, MetricBundle.deriv_sub hu (isDiffAt_star hu), deriv_star hu]
    simp only [hD, PiLp.sub_apply, defect_apply, star_add, star_sub, star_mul,
      Quaternion.star_eq_neg.2 (hX i), Ring.lie_def]
    noncomm_ring
  have h2 : ‖(WithLp.toLp 2 fun i => star (D i) : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ = ‖D‖ := by
    simp [PiLp.norm_eq_of_L2]
  rw [h1, two_mul]
  exact (norm_sub_le _ _).trans_eq (congrArg (‖D‖ + ·) h2)

/-- **On connected sets** the sign is the same at all points. -/
theorem forall_norm_sub_le_or {S : Set N} (hS : IsPreconnected S)
    (hu : ∀ y ∈ S, F.IsSmoothAt u y ∧ ‖u y‖ = 1) (hv : ∀ y ∈ S, F.IsSmoothAt v y) {δ : ℝ}
    (hδ : δ < 1) (h : ∀ y ∈ S, ‖u y - v y‖ ≤ δ ∨ ‖u y + v y‖ ≤ δ) :
    (∀ y ∈ S, ‖u y - v y‖ ≤ δ) ∨ ∀ y ∈ S, ‖u y + v y‖ ≤ δ := by
  have h1 (y : N) (hy : y ∈ S) (hy' : ‖u y + v y‖ ≤ δ) : 1 < ‖u y - v y‖ := by
    have h2 : ‖(2 : ℝ) • u y‖ ≤ ‖u y - v y‖ + ‖u y + v y‖ := by
      rw [two_smul, show u y + u y = u y - v y + (u y + v y) by abel]
      exact norm_add_le _ _
    rw [norm_smul, (hu y hy).2, Real.norm_ofNat, mul_one] at h2
    linarith
  have hcont : ContinuousOn (fun y => ‖u y - v y‖) S := fun y hy => by
    have h2 := ((hu y hy).1.add ((hv y hy).smul (contMDiffAt_const (c := -1)))).continuousAt_norm
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h2
    exact h2.continuousWithinAt
  by_contra! hc
  obtain ⟨⟨x, hx, hxδ⟩, z, hz, hzδ⟩ := hc
  have hx' := h1 x hx ((h x hx).resolve_left hxδ.not_ge)
  have hz' := (h z hz).resolve_right hzδ.not_ge
  obtain ⟨y, hy, hy1⟩ := hS.intermediate_value hz hx hcont ⟨hz'.trans hδ.le, hx'.le⟩
  have hy1' : ‖u y - v y‖ = 1 := hy1
  exact (h y hy).elim (fun h2 => by linarith) fun h2 => (h1 y hy h2).ne' hy1'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [CompactSpace N]

/-- **Two gauge transformations which carry a connection near to the same model** are close to each
other up to the sign. -/
theorem HasGap.exists_norm_sub_le_or {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.IsConnection X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ], ∀ u ∈ F.gaugeGroup,
      ∀ v ∈ F.gaugeGroup, ∀ ε : ℝ, (∀ y, ‖F.gaugeTransform u A y - X y‖ ≤ ε) →
        (∀ y, ‖F.gaugeTransform v A y - X y‖ ≤ ε) →
          ∀ y, ‖u y - v y‖ ≤ C * ε ∨ ‖u y + v y‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_le hX.1
  refine ⟨C * 4, by positivity, fun A u hu v hv ε huA hvA y => ?_⟩
  set w : N → ℍ[ℝ] := fun z => (u z)⁻¹ * v z
  have hw : w ∈ F.gaugeGroup := mul_mem (inv_mem_gaugeGroup hu) hv
  have h1 := hC (fun z => w z - star (w z)) ⟨hw.1.sub (isSmooth_star hw.1),
    HasCompactSupport.of_compactSpace _, fun z => by simp⟩ (4 * ε) (fun z => by
      refine (norm_covForm_sub_star_le (fun i => hX.2 z i) (hw.1.isDiffAt z)).trans ?_
      have h2 := norm_defect_inv_mul_le (A := A) (X := X) (Y := X) (hu.1.isSmoothAt z) (hu.2 z)
        (hv.1.isSmoothAt z) (hv.2 z)
      linarith [huA z, hvA z]) y
  have h2 : u y ≠ 0 := ne_zero_of_mem_gaugeGroup hu y
  have h3 (a : ℍ[ℝ]) : ‖u y * a‖ = ‖a‖ := by rw [norm_mul, hu.2, one_mul]
  have h4 : u y * w y = v y := mul_inv_cancel_left₀ h2 _
  rw [mul_assoc]
  refine (norm_sub_one_le_or (hw.2 y)).imp (fun h => ?_) fun h => ?_
  · rw [← h3, mul_sub, h4, mul_one, norm_sub_rev] at h
    exact h.trans h1
  · rw [← h3, mul_add, h4, mul_one, add_comm] at h
    exact h.trans h1

/-- **Two gauge transformations on a slice of a neck** which carry a connection near to the same
model are close to each other up to the sign. -/
theorem HasGap.exists_norm_sub_le_or_slice {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.IsConnection X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (u v : ℝ × N → ℍ[ℝ])
      (t ε : ℝ), (∀ w ∈ ({u, v} : Set (ℝ × N → ℍ[ℝ])), ∀ y, F.cylinder.IsSmoothAt w (t, y) ∧
        ‖w (t, y)‖ = 1 ∧
        ‖WithLp.toLp 2 (fun i : Fin n => F.cylinder.gaugeTransform w A (t, y) i.succ) - X y‖ ≤ ε) →
          ∀ y, ‖u (t, y) - v (t, y)‖ ≤ C * ε ∨ ‖u (t, y) + v (t, y)‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_sub_le_or hX
  refine ⟨C, hC0, fun A u v t ε h => ?_⟩
  have key (w : ℝ × N → ℍ[ℝ]) (hw : w ∈ ({u, v} : Set (ℝ × N → ℍ[ℝ]))) :
      (fun y => w (t, y)) ∈ F.gaugeGroup ∧ ∀ y, ‖F.gaugeTransform (fun y => w (t, y))
        (fun y => WithLp.toLp 2 fun i => A (t, y) i.succ) y - X y‖ ≤ ε := by
    refine ⟨⟨MetricBundle.isSmooth_iff.2 fun y => ContMDiffAt.comp (f := fun y => (t, y)) y
      (h w hw y).1 (contMDiffAt_const.prodMk contMDiffAt_id), fun y => (h w hw y).2.1⟩,
        fun y => le_trans (le_of_eq ?_) (h w hw y).2.2⟩
    refine congrArg norm (congrArg (· - X y) (PiLp.ext fun i => ?_))
    have h1 := MetricBundle.cylinder_deriv_succ (h w hw y).1.isDiffAt i
    exact congrArg (fun d => (w (t, y))⁻¹ * A (t, y) i.succ * w (t, y) + (w (t, y))⁻¹ * d) h1.symm
  exact hC _ _ (key u (by simp)).1 _ (key v (by simp)).1 ε (key u (by simp)).2 (key v (by simp)).2

end FurtherProofs.InstantonKnot.QuaternionBundle
