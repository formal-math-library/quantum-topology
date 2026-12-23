/-
Nearly flat half-planes about an axis.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.Manifold.GermExtension

/-!
# Nearly flat half-planes about an axis

Finitely many half-planes of different directions are attached to an axis of space.  A
diffeomorphism close to the identity carries them, between two radii, to given surfaces which are
close to them in the sense of Lipschitz maps.

## Main definitions

* `HandleCalculus.Gompf.halfPlane`: the half-plane of a direction.

## Main results

* `HandleCalculus.Gompf.exists_homeomorph_halfPlanes`: the diffeomorphism.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace HandleCalculus.Gompf

/-- The half-plane of a direction `e` which is normal to the axis. -/
def halfPlane (e : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] CellModel 1 3 :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).smulRight e)

/-- The coordinates in the half-plane of a direction. -/
def planeCoords (e : EuclideanSpace ℝ (Fin 3)) :
    CellModel 1 3 →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).prod (innerSL ℝ e ∘L ContinuousLinearMap.snd ℝ _ _)

/-- The coordinates of the points of the half-plane. -/
theorem planeCoords_halfPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (q : EuclideanSpace ℝ (Fin 1) × ℝ) : planeCoords e (halfPlane e q) = q := by
  refine Prod.ext rfl ?_
  show ⟪e, q.2 • e⟫ = q.2
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- The coordinates are at most the norm. -/
theorem norm_planeCoords_le {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (v : CellModel 1 3) :
    ‖planeCoords e v‖ ≤ ‖v‖ := by
  refine max_le (norm_fst_le v) ?_
  show ‖⟪e, v.2⟫‖ ≤ _
  exact (norm_inner_le_norm _ _).trans (by rw [he, one_mul]; exact norm_snd_le v)

/-- A cut-off Lipschitz map. -/
theorem lipschitzWith_smul {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {χ : E → ℝ} {f : E → F} {K c b : ℝ≥0} (hχ : LipschitzWith K χ)
    (hχ1 : ∀ v, χ v ∈ Icc (0 : ℝ) 1) (hf : LipschitzWith c f) (hb : ∀ v, χ v ≠ 0 → ‖f v‖ ≤ b) :
    LipschitzWith (K * b + c) fun v => χ v • f v := by
  have key : ∀ v v', χ v ≠ 0 → ‖χ v • f v - χ v' • f v'‖ ≤ (K * b + c) * ‖v - v'‖ := by
    intro v v' hv
    have h1 : χ v • f v - χ v' • f v' = (χ v - χ v') • f v + χ v' • (f v - f v') := by module
    rw [h1]
    calc _ ≤ ‖χ v - χ v'‖ * ‖f v‖ + ‖χ v'‖ * ‖f v - f v'‖ := by
          rw [← norm_smul, ← norm_smul]
          exact norm_add_le _ _
      _ ≤ (K * ‖v - v'‖) * b + 1 * (c * ‖v - v'‖) := by
          gcongr
          · exact hχ.norm_sub_le v v'
          · exact hb v hv
          · rw [Real.norm_of_nonneg (hχ1 v').1]
            exact (hχ1 v').2
          · exact hf.norm_sub_le v v'
      _ = _ := by ring
  refine LipschitzWith.of_dist_le_mul fun v v' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hv : χ v = 0
  · by_cases hv' : χ v' = 0
    · simp only [hv, hv', zero_smul, sub_zero, norm_zero]
      positivity
    · rw [norm_sub_rev, norm_sub_rev v]
      exact key v' v hv'
  · exact key v v' hv

/-- Cut-off functions about the half-planes of finitely many directions. -/
theorem exists_cutoffs {ι : Type*} [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ i, ‖e i‖ = 1) (hi : Injective e) :
    ∃ χ : ι → CellModel 1 3 → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i v, χ i v ∈ Icc (0 : ℝ) 1) ∧
      (∃ K : ℝ≥0, ∀ i, LipschitzWith K (χ i)) ∧
      (∀ i, ∀ v ∈ tsupport (χ i), ‖v‖ < 2 ∧ 0 < ⟪e i, v.2⟫) ∧
      ∀ i q, ‖q.1‖ ≤ 1 / 2 → q.2 ∈ Icc (1 / 2 : ℝ) (3 / 2) → χ i (halfPlane (e i) q) = 1 ∧
        ∀ j, j ≠ i → χ j (halfPlane (e i) q) = 0 := by
  classical
  cases nonempty_fintype ι
  let C : ι → Set (CellModel 1 3) := fun i =>
    halfPlane (e i) '' (closedBall 0 (1 / 2) ×ˢ Icc (1 / 2 : ℝ) (3 / 2))
  have hC : ∀ i, IsCompact (C i) := fun i =>
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)).prod
      (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2))).image (halfPlane (e i)).continuous
  let U : ι → Set (CellModel 1 3) := fun i =>
    {v | ‖v‖ < 2 ∧ 0 < ⟪e i, v.2⟫} ∩ ⋂ j, ⋂ _ : j ≠ i, (C j)ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i => by
    have h1 : IsOpen {v : CellModel 1 3 | 0 < ⟪e i, v.2⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_snd)
    exact ((isOpen_lt continuous_norm continuous_const).inter h1).inter (isOpen_iInter_of_finite
      fun j => isOpen_iInter_of_finite fun _ => (hC j).isClosed.isOpen_compl)
  have hCU : ∀ i, C i ⊆ U i := by
    rintro i _ ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    refine ⟨⟨?_, ?_⟩, mem_iInter₂.2 fun j hj => ?_⟩
    · refine max_lt ((mem_closedBall_zero_iff.1 ha).trans_lt (by norm_num)) ?_
      show ‖r • e i‖ < 2
      rw [norm_smul, he, Real.norm_of_nonneg hr0.le]
      linarith [hr.2]
    · show 0 < ⟪e i, r • e i⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      linarith
    · rintro ⟨⟨a', r'⟩, ⟨-, hr'⟩, h⟩
      have h1 : r' • e j = r • e i := congrArg Prod.snd h
      have h2 : r' = r := by
        have := congrArg norm h1
        rwa [norm_smul, norm_smul, he, he, mul_one, mul_one, Real.norm_of_nonneg hr0.le,
          Real.norm_of_nonneg (by linarith [hr'.1])] at this
      rw [h2] at h1
      exact hj (hi (smul_right_injective _ hr0.ne' h1))
  choose χ hχ hχ1 hχC D hD hDU hχD using fun i =>
    Manifold.exists_contDiff_eq_one_near (hC i) (hU i) (hCU i)
  have hsD : ∀ i, tsupport (χ i) ⊆ D i := fun i =>
    closure_minimal (fun v hv => by_contra fun h => hv (hχD i v h)) (hD i).isClosed
  choose K hK using fun i => (hχ i).lipschitzWith_of_hasCompactSupport
    ((hD i).of_isClosed_subset (isClosed_tsupport _) (hsD i)) (by simp)
  refine ⟨χ, hχ, hχ1, ⟨Finset.univ.sup K, fun i =>
    (hK i).weaken (Finset.le_sup (f := K) (Finset.mem_univ i))⟩, fun i v hv =>
      (hDU i (hsD i hv)).1, fun i q hq1 hq2 => ?_⟩
  have hq : halfPlane (e i) q ∈ C i := ⟨q, ⟨mem_closedBall_zero_iff.2 hq1, hq2⟩, rfl⟩
  refine ⟨(hχC i).self_of_nhdsSet _ hq, fun j hj => hχD j _ fun h => ?_⟩
  exact mem_iInter₂.1 (hDU j h).2 i hj.symm hq

/-- **Nearly flat half-planes are flattened.** -/
theorem exists_homeomorph_halfPlanes {ι : Type*} [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ i, ‖e i‖ = 1) (hi : Injective e) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F : ι → EuclideanSpace ℝ (Fin 1) × ℝ → CellModel 1 3, (∀ i, F i 0 = 0) →
      (∀ i, LipschitzOnWith c (fun q => F i q - halfPlane (e i) q) (ball 0 4 ∩ {q | 0 ≤ q.2})) →
      (∀ i, ∀ q ∈ ball 0 4, 0 < q.2 → ContDiffAt ℝ ∞ (F i) q) →
      ∃ Θ : CellModel 1 3 ≃ₜ CellModel 1 3, (∀ v, ‖Θ v - v‖ ≤ 1 / 8) ∧ ContDiff ℝ ∞ Θ ∧
        (∀ v, Injective (fderiv ℝ Θ v)) ∧
        ∀ i q, ‖q.1‖ ≤ 1 / 2 → q.2 ∈ Icc (1 / 2 : ℝ) (3 / 2) → Θ (halfPlane (e i) q) = F i q := by
  cases nonempty_fintype ι
  obtain ⟨χ, hχ, hχ1, ⟨K, hK⟩, hχs, hχe⟩ := exists_cutoffs he hi
  set A : ℝ≥0 := lipschitzExtensionConstant (CellModel 1 3)
  set n : ℝ≥0 := ((Fintype.card ι : ℕ) : ℝ≥0)
  let c : ℝ≥0 := (16 * (n * (A * (K * 2 + 1)) + 1))⁻¹
  refine ⟨c, by positivity, fun F hF0 hFc hFs => ?_⟩
  choose R hR hRF using fun i => (hFc i).extend_finite_dimension
  have hR0 : ∀ i, R i 0 = 0 := fun i => by
    rw [← hRF i ⟨mem_ball_self four_pos, le_refl (0 : ℝ)⟩]
    simp [hF0]
  -- the displacements
  let g : ι → CellModel 1 3 → CellModel 1 3 := fun i v => χ i v • R i (planeCoords (e i) v)
  have hp : ∀ i, LipschitzWith 1 (planeCoords (e i)) := fun i =>
    AddMonoidHomClass.lipschitz_of_bound_nnnorm _ 1 fun v => by
      rw [one_mul]
      exact norm_planeCoords_le (he i) v
  have hb : ∀ i v, χ i v ≠ 0 → ‖R i (planeCoords (e i) v)‖ ≤ (A * c * 2 : ℝ≥0) := fun i v hv => by
    have h1 := (hR i).norm_sub_le (planeCoords (e i) v) 0
    rw [hR0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((norm_planeCoords_le (he i) v).trans
      (hχs i v (subset_tsupport _ hv)).1.le) (A * c).coe_nonneg)
  have hg : ∀ i, LipschitzWith (A * (K * 2 + 1) * c) (g i) := fun i => by
    have h1 := lipschitzWith_smul (hK i) (hχ1 i) ((hR i).comp (hp i)) (hb i)
    refine h1.weaken (le_of_eq ?_)
    ring
  have hc : n * (A * (K * 2 + 1) * c) ≤ 1 / 16 := by
    have h1 : 16 * (n * (A * (K * 2 + 1)) + 1) * c = 1 := mul_inv_cancel₀ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc _ = 16 * (n * (A * (K * 2 + 1))) * c := by ring
      _ ≤ 16 * (n * (A * (K * 2 + 1)) + 1) * c := by gcongr; exact le_self_add
      _ = 1 := h1
  let E : CellModel 1 3 → CellModel 1 3 := fun v => ∑ i, g i v
  have hE : LipschitzWith (1 / 16) E := LipschitzWith.of_dist_le_mul fun v v' => by
    rw [dist_eq_norm, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      (hg i).norm_sub_le v v').trans ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)
  have hE8 : ∀ v, ‖E v‖ ≤ 1 / 8 := fun v => by
    have h1 : ∀ i, ‖g i v‖ ≤ (A * c * 2 : ℝ≥0) := fun i => by
      by_cases h : χ i v = 0
      · show ‖χ i v • R i (planeCoords (e i) v)‖ ≤ _
        rw [h, zero_smul, norm_zero]
        positivity
      · show ‖χ i v • R i (planeCoords (e i) v)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (hχ1 i v).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 i v).2).trans (hb i v h)
    have h2 : n * (A * c * 2) ≤ 1 / 8 := by
      calc n * (A * c * 2) ≤ 2 * (n * (A * (K * 2 + 1) * c)) := by
            rw [show 2 * (n * (A * (K * 2 + 1) * c)) = n * (A * c * 2) + 2 * (n * (A * (K * 2) * c))
              by ring]
            exact le_self_add
        _ ≤ 2 * (1 / 16) := by gcongr
        _ = 1 / 8 := by norm_num
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans ?_)
    rw [nsmul_eq_mul]
    exact_mod_cast h2
  -- the displacements are smooth
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => contDiff_iff_contDiffAt.2 fun v => by
    by_cases hv : v ∈ tsupport (χ i)
    · have hv' := hχs i v hv
      have hq : planeCoords (e i) v ∈ ball 0 4 := mem_ball_zero_iff.2
        ((norm_planeCoords_le (he i) v).trans_lt (hv'.1.trans (by norm_num)))
      have hq2 : 0 < (planeCoords (e i) v).2 := hv'.2
      have h1 : R i =ᶠ[𝓝 (planeCoords (e i) v)] fun q => F i q - halfPlane (e i) q := by
        filter_upwards [isOpen_ball.mem_nhds hq,
          (isOpen_lt continuous_const continuous_snd).mem_nhds hq2] with q h h'
        exact (hRF i ⟨h, le_of_lt h'⟩).symm
      have h2 : ContDiffAt ℝ ∞ (R i) (planeCoords (e i) v) :=
        ((hFs i _ hq hq2).sub (halfPlane (e i)).contDiff.contDiffAt).congr_of_eventuallyEq h1
      exact (hχ i).contDiffAt.smul (h2.comp v (planeCoords (e i)).contDiff.contDiffAt)
    · refine contDiffAt_const (c := (0 : CellModel 1 3)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds hv] with w hw
      show χ i w • _ = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  have hEs : ContDiff ℝ ∞ E := ContDiff.sum fun i _ => hgs i
  have hΘ : ContDiff ℝ ∞ fun v => v + E v := contDiff_id.add hEs
  have hA : ApproximatesLinearOn (fun v => v + E v)
      (ContinuousLinearEquiv.refl ℝ (CellModel 1 3) : CellModel 1 3 →L[ℝ] CellModel 1 3) univ
      (1 / 16) := fun v _ v' _ => by
    have h1 : v + E v - (v' + E v') - (v - v') = E v - E v' := by abel
    exact (congrArg norm h1).trans_le (hE.norm_sub_le v v')
  have hid : ‖ContinuousLinearMap.id ℝ (CellModel 1 3)‖₊ = 1 :=
    NNReal.eq ContinuousLinearMap.norm_id
  let Θ := hA.toHomeomorph (fun v => v + E v) (Or.inr (by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl, hid, inv_one]
    exact one_div_lt_one_div_of_lt one_pos (by norm_num) |>.trans_eq one_div_one))
  refine ⟨Θ, fun v => ?_, hΘ, fun v => ?_, fun i q hq1 hq2 => ?_⟩
  · have h1 : v + E v - v = E v := by abel
    exact (congrArg norm h1).trans_le (hE8 v)
  · have h1 : HasFDerivAt (fun v => v + E v) (ContinuousLinearMap.id ℝ _ + fderiv ℝ E v) v :=
      (hasFDerivAt_id v).add (hEs.differentiable (by simp) v).hasFDerivAt
    show Injective (fderiv ℝ (fun v => v + E v) v)
    rw [h1.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : ‖fderiv ℝ E v w‖ ≤ 1 / 16 * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ hE) (norm_nonneg _))
    have h3 : fderiv ℝ E v w = -w := (neg_eq_of_add_eq_zero_right hw).symm
    rw [h3, norm_neg] at h2
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg w])
  · obtain ⟨h1, h2⟩ := hχe i q hq1 hq2
    have h3 : E (halfPlane (e i) q) = R i q := by
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
      · show χ j _ • _ = 0
        rw [h2 j hj, zero_smul]
      · show χ i _ • R i (planeCoords (e i) _) = _
        rw [h1, one_smul, planeCoords_halfPlane (he i)]
    have hq0 : 0 ≤ q.2 := by linarith [hq2.1]
    have h4 : q ∈ ball 0 4 ∩ {q : EuclideanSpace ℝ (Fin 1) × ℝ | 0 ≤ q.2} :=
      ⟨mem_ball_zero_iff.2 (max_lt (by linarith) (by
        rw [Real.norm_of_nonneg hq0]
        linarith [hq2.2])), hq0⟩
    show halfPlane (e i) q + E (halfPlane (e i) q) = _
    rw [h3, ← hRF i h4]
    simp

end HandleCalculus.Gompf
