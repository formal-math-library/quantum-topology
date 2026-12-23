/-
Moving a curve inside a tetrahedron along its levels.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Cells
import Canon.Lemmas.TopManifold.MovePoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Moving a curve along the levels of a tetrahedron

The levels of a tetrahedron are the planes parallel to a face.  A curve that meets every level in
one point can be moved to any other such curve, inside a region in which the segments between the
two curves lie: a chain of small pushes translates every level near the curve.

## Main definitions

* `FurtherNotions.DualGraph.push`: a push.

## Main results

* `FurtherNotions.DualGraph.exists_isCellMove_add`: the chain.
-/

open Set Filter Function FieldTheoryResults.Orbifold.Dual
open scoped ContDiff Topology NNReal

noncomputable section

namespace FurtherNotions.DualGraph

/-- A bump about the origin. -/
def tubeBump : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The map that translates every level near the curve `σ`. -/
def push (i : Fin 4) (ρ : ℝ) (σ w : ℝ → ℝ × ℝ × ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  z + tubeBump ((2 / ρ) • (z - σ (bary z i))) • w (bary z i)

variable {i : Fin 4} {ρ : ℝ} {σ w : ℝ → ℝ × ℝ × ℝ}

/-- The map is the identity away from the curve. -/
theorem push_eq_self (hρ : 0 < ρ) {z : ℝ × ℝ × ℝ} (h : ρ ≤ ‖z - σ (bary z i)‖) :
    push i ρ σ w z = z := by
  rw [push, tubeBump.zero_of_le_dist, zero_smul, add_zero]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  exact (le_div_iff₀ hρ).2 (mul_le_mul_of_nonneg_left h zero_le_two)

/-- The map is a translation of every level near the curve. -/
theorem push_eq_add (hρ : 0 < ρ) {z : ℝ × ℝ × ℝ} (h : ‖z - σ (bary z i)‖ ≤ ρ / 2) :
    push i ρ σ w z = z + w (bary z i) := by
  rw [push, tubeBump.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  exact (div_le_one₀ hρ).2 (by linarith)

/-- Steps inside a level. -/
theorem bary_add_smul_apply {v : ℝ × ℝ × ℝ} (hv : rate v i = 0) (z : ℝ × ℝ × ℝ) (t : ℝ) :
    bary (z + t • v) i = bary z i := by
  rw [bary, map_add, map_smul, ← add_assoc, Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero]
  rfl

/-- The bump has bounded differentials. -/
theorem exists_norm_fderiv_tubeBump_le : ∃ K > 0, ∀ z, ‖fderiv ℝ tubeBump z‖ ≤ K := by
  obtain ⟨K, hK⟩ := (tubeBump.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (tubeBump.hasCompactSupport.fderiv ℝ)
  exact ⟨max K 1, lt_max_of_lt_right one_pos, fun z => (hK z).trans (le_max_left _ _)⟩

/-- A small push is bijective. -/
theorem bijective_push {K c : ℝ} (hK : ∀ z, ‖fderiv ℝ tubeBump z‖ ≤ K) (hρ : 0 < ρ)
    (hw : ∀ x, rate (w x) i = 0) (hc : ∀ x, ‖w x‖ ≤ c) (hcρ : 4 * (K * c) ≤ ρ) :
    Bijective (push i ρ σ w) := by
  have hlev : ∀ x, Bijective fun z => z + tubeBump ((2 / ρ) • (z - σ x)) • w x := fun x => by
    refine TopManifold.bijective_add_of_lipschitzWith (K := 1 / 2) (by norm_num)
      (LipschitzWith.of_dist_le_mul fun z z' => ?_)
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (tubeBump.contDiff (n := 1)).differentiable one_ne_zero z) (fun z _ => hK z)
      (mem_univ ((2 / ρ) • (z' - σ x))) (mem_univ ((2 / ρ) • (z - σ x)))
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul]
    refine (mul_le_mul h1 (hc x) (norm_nonneg _) ((norm_nonneg _).trans h1)).trans ?_
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : K * (2 / ρ * ‖z - z'‖) * c = 4 * (K * c) / ρ * (‖z - z'‖ / 2) := by ring
    rw [h2]
    refine (mul_le_of_le_one_left (by positivity) ((div_le_one₀ hρ).2 hcρ)).trans (le_of_eq ?_)
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hb : ∀ z, bary (push i ρ σ w z) i = bary z i := fun z => bary_add_smul_apply (hw _) z _
  refine ⟨fun z z' h => ?_, fun y => ?_⟩
  · have h1 : bary z i = bary z' i := by rw [← hb z, h, hb z']
    rw [push, push, ← h1] at h
    exact (hlev _).1 h
  · obtain ⟨z, hz⟩ := (hlev (bary y i)).2 y
    have h1 : bary z i = bary y i := hz ▸ (bary_add_smul_apply (hw _) z _).symm
    exact ⟨z, by rw [push, h1]; exact hz⟩

/-- The level as a linear form. -/
def levelRate (i : Fin 4) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp rate

/-- The derivative of the level. -/
theorem hasFDerivAt_level (i : Fin 4) (z : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun z => bary z i) (levelRate i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp z
    (hasFDerivAt_bary z)

/-- Curves read at the levels of the tetrahedron are of class `C¹`. -/
theorem contDiffOn_level (hσ : ContDiffOn ℝ 1 σ (Ici 0)) :
    ContDiffOn ℝ 1 (fun z => σ (bary z i)) closedCell :=
  hσ.comp ((contDiff_apply ℝ ℝ i).comp (contDiff_const.add rate.contDiff)).contDiffOn
    fun _ hz => hz i

/-- The push is of class `C¹` on the tetrahedron. -/
theorem contDiffOn_push (hσ : ContDiffOn ℝ 1 σ (Ici 0)) (hw : ContDiffOn ℝ 1 w (Ici 0)) :
    ContDiffOn ℝ 1 (push i ρ σ w) closedCell :=
  contDiffOn_id.add (((tubeBump.contDiff (n := 1)).comp_contDiffOn
    ((contDiffOn_id.sub (contDiffOn_level hσ)).const_smul (2 / ρ))).smul (contDiffOn_level hw))

/-- The differentials of a small push are injective. -/
theorem injective_fderivWithin_push {K c : ℝ} (hK : ∀ z, ‖fderiv ℝ tubeBump z‖ ≤ K) (hρ : 0 < ρ)
    (hσC : ContDiffOn ℝ 1 σ (Ici 0)) (hwC : ContDiffOn ℝ 1 w (Ici 0)) (hw : ∀ x, rate (w x) i = 0)
    (hc : ∀ x, ‖w x‖ ≤ c) (hcρ : 4 * (K * c) ≤ ρ) {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    Injective (fderivWithin ℝ (push i ρ σ w) closedCell z) := by
  -- the derivatives of the curves
  have hcurve : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiffOn ℝ 1 f (Ici 0) →
      HasFDerivWithinAt (fun z => f (bary z i))
        ((ContinuousLinearMap.toSpanSingleton ℝ (derivWithin f (Ici 0) (bary z i))).comp
          (levelRate i)) closedCell z := fun hf =>
    ((hf _ (hz i)).differentiableWithinAt one_ne_zero).hasDerivWithinAt.hasFDerivWithinAt.comp z
      (hasFDerivAt_level i z).hasFDerivWithinAt fun _ (hz : _ ∈ closedCell) => hz i
  have h1 : levelRate i (derivWithin w (Ici 0) (bary z i)) = 0 := by
    have h := (levelRate i).hasFDerivAt.comp_hasDerivWithinAt _
      ((hwC _ (hz i)).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have h' : HasDerivWithinAt (levelRate i ∘ w) 0 (Ici 0) (bary z i) := by
      rw [show levelRate i ∘ w = fun _ => 0 from funext hw]
      exact hasDerivWithinAt_const _ _ _
    exact (uniqueDiffOn_Ici 0 _ (hz i)).eq_deriv _ h h'
  have h2 := (hasFDerivWithinAt_id z closedCell).add
    ((((tubeBump.contDiff (n := 1)).differentiable one_ne_zero
      ((2 / ρ) • (z - σ (bary z i)))).hasFDerivAt.comp_hasFDerivWithinAt z
        (((hasFDerivWithinAt_id z closedCell).sub (hcurve hσC)).const_smul (2 / ρ))).smul
          (hcurve hwC))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [HasFDerivWithinAt.fderivWithin (f := push i ρ σ w) h2 (uniqueDiffOn_closedCell z hz)] at hv
  set D := fderiv ℝ tubeBump ((2 / ρ) • (z - σ (bary z i)))
  have h3 : v + (tubeBump ((2 / ρ) • (z - σ (bary z i))) •
      (levelRate i v • derivWithin w (Ici 0) (bary z i)) +
      D ((2 / ρ) • (v - levelRate i v • derivWithin σ (Ici 0) (bary z i))) • w (bary z i)) = 0 := hv
  have h4 : levelRate i v = 0 := by
    have h := congrArg (levelRate i) h3
    simp only [map_add, map_smul, h1, smul_zero, map_zero] at h
    rwa [show levelRate i (w (bary z i)) = 0 from hw _, smul_zero, add_zero, add_zero] at h
  rw [h4, zero_smul, smul_zero, zero_smul, sub_zero, zero_add] at h3
  have h5 : ‖v‖ ≤ ‖v‖ / 2 := by
    calc ‖v‖ = ‖D ((2 / ρ) • v) • w (bary z i)‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left h3)).trans (norm_neg _)
      _ ≤ K * (2 / ρ * ‖v‖) * c := by
          have h : ‖D ((2 / ρ) • v)‖ ≤ K * (2 / ρ * ‖v‖) := by
            refine (D.le_of_opNorm_le (hK _) _).trans (le_of_eq ?_)
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [norm_smul]
          exact mul_le_mul h (hc _) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = 4 * (K * c) / ρ * (‖v‖ / 2) := by ring
      _ ≤ ‖v‖ / 2 := mul_le_of_le_one_left (by positivity) ((div_le_one₀ hρ).2 hcρ)
  exact norm_le_zero_iff.1 (by linarith)

/-- A small push inside a region is a move inside the tetrahedron. -/
theorem isCellMove_push {K c a : ℝ} {R : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ z, ‖fderiv ℝ tubeBump z‖ ≤ K) (hρ : 0 < ρ) (hσC : ContDiffOn ℝ 1 σ (Ici 0))
    (hwC : ContDiffOn ℝ 1 w (Ici 0)) (hw : ∀ x, rate (w x) i = 0) (hc : ∀ x, ‖w x‖ ≤ c)
    (hcρ : 4 * (K * c) ≤ ρ) (hwa : ∀ x, x ∉ Ioo 0 a → w x = 0)
    (hR : ∀ z ∈ R, 0 < bary z i → z ∈ openCell)
    (hσR : ∀ x ∈ Icc 0 a, Metric.ball (σ x) ρ ⊆ R) :
    IsCellMove (push i ρ σ w) ∧ ∀ z, z ∉ R → push i ρ σ w z = z := by
  have h : ∀ z, (bary z i ∈ Ioo 0 a → z ∉ R) → push i ρ σ w z = z := fun z hz => by
    by_cases h1 : bary z i ∈ Ioo 0 a
    · refine push_eq_self hρ (not_lt.1 fun h2 => hz h1 (hσR _ (Ioo_subset_Icc_self h1) ?_))
      rwa [mem_ball_iff_norm]
    · rw [push, hwa _ h1, smul_zero, add_zero]
  exact ⟨isCellMove_of_bijective (contDiffOn_push hσC hwC) (bijective_push hK hρ hw hc hcρ)
    (fun z hz => h z fun h1 h2 => hz (hR z h2 h1.1)) fun z =>
      injective_fderivWithin_push hK hρ hσC hwC hw hc hcρ, fun z hz => h z fun _ => hz⟩

/-- **A chain of pushes.**  If the segments from the curve `σ` to the curve `σ + w` lie in the
region `R`, a move inside the tetrahedron translates every level near `σ` by `w`, and is the
identity off `R`. -/
theorem exists_isCellMove_add {a : ℝ} {R : Set (ℝ × ℝ × ℝ)} (hσ : ContDiffOn ℝ 1 σ (Ici 0))
    (hw : ContDiffOn ℝ 1 w (Ici 0)) (hwi : ∀ x, rate (w x) i = 0)
    (hwa : ∀ x, x ∉ Ioo 0 a → w x = 0) (hR : IsOpen R) (hRi : ∀ z ∈ R, 0 < bary z i → z ∈ openCell)
    (hσR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc 0 a, σ x + s • w x ∈ R) :
    ∃ e, IsCellMove e ∧ (∃ δ > 0, ∀ z, ‖z - σ (bary z i)‖ ≤ δ → e z = z + w (bary z i)) ∧
      ∀ z, z ∉ R → e z = z := by
  have hσa : ContinuousOn σ (Icc 0 a) := hσ.continuousOn.mono Icc_subset_Ici_self
  have hwc : ContinuousOn w (Icc 0 a) := hw.continuousOn.mono Icc_subset_Ici_self
  -- a radius for all intermediate curves
  obtain ⟨ρ, hρ, hρR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := 0) (b := a))).image_of_continuousOn
      (f := fun p : ℝ × ℝ => σ p.2 + p.1 • w p.2)
      ((hσa.comp continuousOn_snd fun p hp => hp.2).add
        (continuousOn_fst.smul (hwc.comp continuousOn_snd fun p hp => hp.2)))
      |>.exists_thickening_subset_open hR (by
        rintro _ ⟨p, hp, rfl⟩
        exact hσR _ hp.1 _ hp.2)
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_tubeBump_le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  have hwC : ∀ x, ‖w x‖ ≤ max C 0 := fun x => by
    by_cases h : x ∈ Ioo 0 a
    · exact (hC x (Ioo_subset_Icc_self h)).trans (le_max_left _ _)
    · rw [hwa x h, norm_zero]
      exact le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (K * max C 0) / ρ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  -- the partial chains
  have key : ∀ k : ℕ, k ≤ n → ∃ e, IsCellMove e ∧
      (∀ z, ‖z - σ (bary z i)‖ ≤ ρ / 2 → e z = z + (k / n : ℝ) • w (bary z i)) ∧
      ∀ z, z ∉ R → e z = z := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨id, isCellMove_of_bijective contDiffOn_id bijective_id (fun _ _ => rfl)
        fun z hz => ?_, fun z _ => by simp, fun _ _ => rfl⟩
      rw [fderivWithin_id (uniqueDiffOn_closedCell z hz)]
      exact injective_id
    | succ k ih =>
      intro hk
      obtain ⟨e, he, heσ, heR⟩ := ih (Nat.le_of_succ_le hk)
      have hkn : (k / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one₀ hn0).2 (mod_cast Nat.le_of_succ_le hk)⟩
      have hball : ∀ x ∈ Icc 0 a, Metric.ball (σ x + (k / n : ℝ) • w x) ρ ⊆ R := fun x hx =>
        (Metric.ball_subset_thickening (mem_image_of_mem (fun p : ℝ × ℝ => σ p.2 + p.1 • w p.2)
          (mk_mem_prod hkn hx)) ρ).trans hρR
      obtain ⟨hp, hpR⟩ := isCellMove_push (σ := fun x => σ x + (k / n : ℝ) • w x)
        (w := fun x => (1 / n : ℝ) • w x) (c := max C 0 / n) hK hρ (hσ.add (hw.const_smul _))
        (hw.const_smul _) (fun x => by rw [map_smul, Pi.smul_apply, hwi, smul_zero])
        (fun x => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (hwC x) hn0.le)
        (by
          rw [div_lt_iff₀ hρ] at hn
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hn0]
          linarith)
        (fun x hx => by rw [hwa x hx, smul_zero]) hRi hball
      refine ⟨_, hp.comp he, fun z hz => ?_, fun z hz => ?_⟩
      · have h1 : bary (z + (k / n : ℝ) • w (bary z i)) i = bary z i :=
          bary_add_smul_apply (hwi _) z _
        rw [comp_apply, heσ z hz, push_eq_add hρ, h1, add_assoc, ← add_smul, ← add_div,
          Nat.cast_succ]
        rwa [h1, add_sub_add_right_eq_sub]
      · rw [comp_apply, heR z hz, hpR z hz]
  obtain ⟨e, he, he', heR⟩ := key n le_rfl
  exact ⟨e, he, ⟨ρ / 2, half_pos hρ, fun z hz => by
    rw [he' z hz, div_self hn0.ne', one_smul]⟩, heR⟩

end FurtherNotions.DualGraph

end
