/-
The oriented lines through the points of a conical Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyBounds

/-!
# Lines through the points of a conical Lagrangian

The form `p dq` vanishes on a conical Lagrangian, so near one of its points the position of the
points on their lines is stationary: it differs from that of the given point by the square of the
distance of the lines at most.

## Main result

* `KnotContact.Compactness.IsLagrangianCone.eventually_abs_inner_sub_le`.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {L : Set Phase} {x₀ : Phase}

theorem contDiffAt_orientedLine {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ orientedLine x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : Phase => ‖x.2‖⁻¹ • x.2) x :=
    ((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_snd
  exact (contDiffAt_fst.sub ((contDiffAt_fst.inner ℝ h1).smul h1)).prodMk h1

theorem inner_orientedLine_fst {x : Phase} (hx : x.2 ≠ 0) :
    ⟪(orientedLine x).1, ‖x.2‖⁻¹ • x.2⟫ = 0 := by
  have h1 : ⟪‖x.2‖⁻¹ • x.2, ‖x.2‖⁻¹ • x.2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_pow]
  rw [orientedLine, inner_sub_left, real_inner_smul_left, h1, mul_one, sub_self]

/-- The point of the oriented line next to the origin and the given one differ by a multiple of the
direction. -/
theorem inner_orientedLine_fst_sub (x y : Phase) {v : Space} (hv : ⟪x.2, v⟫ = 0) :
    ⟪(orientedLine x).1 - y.1, v⟫ = ⟪x.1 - y.1, v⟫ := by
  simp [orientedLine, inner_sub_left, real_inner_smul_left, hv]

theorem inner_contactPart_snd {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ⟪x.2, (contactPart x v).2⟫ = 0 := by
  have h1 : ⟪‖x.2‖⁻¹ • x.2, (contactPart x v).2⟫ = 0 := (contactPart_mem hx v).2
  rw [real_inner_smul_left] at h1
  exact (mul_eq_zero_iff_left (inv_ne_zero (norm_ne_zero_iff.2 hx))).1 h1

theorem direction_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) :
    ‖(scaleFibre c x).2‖⁻¹ • (scaleFibre c x).2 = ‖x.2‖⁻¹ • x.2 := by
  simp only [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1
  field_simp

/-- The oriented line does not depend on the length of the covector. -/
theorem orientedLine_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) :
    orientedLine (scaleFibre c x) = orientedLine x := by
  simp only [orientedLine, direction_scaleFibre hc]
  rfl

private theorem exists_forall_chart (hL : IsLagrangianCone L) (hx₀ : x₀ ∈ L) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, x ∈ L → ‖x.2‖ = ‖x₀.2‖ →
      |⟪x.1 - (orientedLine x₀).1, ‖x.2‖⁻¹ • x.2⟫ - ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫| ≤
        C * ‖orientedLine x - orientedLine x₀‖ ^ 2 := by
  have hp : x₀.2 ≠ 0 := hL.subset hx₀
  obtain ⟨φ, V, hx, hsub, hφ, hφ', -, hV⟩ := hL.straight x₀ hx₀
  set v₀ := φ x₀ with hv₀
  have ht : v₀ ∈ φ.target := φ.map_source hx
  have hv₀V : v₀ ∈ V := (hV _ hx).1 hx₀
  have hψ₀ : φ.symm v₀ = x₀ := φ.left_inv hx
  set ψ := φ.symm with hψ
  have hψd {v : Phase} (hv : v ∈ φ.target) : HasFDerivAt ψ (fderiv ℝ ψ v) v :=
    ((hφ'.contDiffAt (φ.open_target.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hψp {v : Phase} (hv : v ∈ φ.target) : (ψ v).2 ≠ 0 := hsub (φ.map_target hv)
  -- the lines are a Lipschitz function of the coordinates
  set Λ := fun v => orientedLine (ψ v) with hΛ
  have hΛd {v : Phase} (hv : v ∈ φ.target) : ContDiffAt ℝ ∞ Λ v :=
    (contDiffAt_orientedLine (hψp hv)).comp v (hφ'.contDiffAt (φ.open_target.mem_nhds hv))
  obtain ⟨K, t, htn, hK⟩ := ((hΛd ht).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hK' : LipschitzOnWith K (fun v => (Λ v).2) t := .of_dist_le_mul fun a ha b hb =>
    (le_max_right _ _).trans (hK.dist_le_mul a ha b hb)
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 (inter_mem htn (φ.open_target.mem_nhds ht))
  -- the position is stationary
  have hG {v : Phase} (hv : v ∈ ball v₀ δ) (hvV : v ∈ V) :
      |⟪(ψ v).1 - (orientedLine x₀).1, ‖(ψ v).2‖⁻¹ • (ψ v).2⟫ - ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫| ≤
        K ^ 2 * ‖v - v₀‖ ^ 2 := by
    have hmem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
        v₀ + τ • (v - v₀) ∈ ball v₀ δ ∧ v₀ + τ • (v - v₀) ∈ V := by
      refine ⟨?_, V.add_mem hv₀V (V.smul_mem _ (V.sub_mem hvV hv₀V))⟩
      rw [mem_ball_iff_norm] at hv ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hv
    have hl (τ : ℝ) : HasDerivAt (fun τ : ℝ => v₀ + τ • (v - v₀)) (v - v₀) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (v - v₀)).const_add v₀
    set f : ℝ → ℝ := fun τ => ⟪(ψ (v₀ + τ • (v - v₀))).1 - (orientedLine x₀).1,
      ‖(ψ (v₀ + τ • (v - v₀))).2‖⁻¹ • (ψ (v₀ + τ • (v - v₀))).2⟫ with hf
    have hfd {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ a : ℝ, HasDerivAt f a τ ∧
        |a| ≤ K ^ 2 * ‖v - v₀‖ ^ 2 := by
      obtain ⟨h1, h2⟩ := hmem hτ
      set y := v₀ + τ • (v - v₀) with hy
      have hyt := (hδt h1).2
      obtain ⟨D, hD, hDv⟩ := hasFDerivAt_direction (hψp hyt)
      have h3 := (hψd hyt).comp_hasDerivAt τ (hl τ)
      have h4 := hD.comp_hasDerivAt τ h3
      have h5 := ((hasFDerivAt_fst (p := ψ y) (𝕜 := ℝ)).comp_hasDerivAt τ h3).sub_const
        (orientedLine x₀).1
      refine ⟨_, h5.inner ℝ h4, ?_⟩
      set w := fderiv ℝ ψ y (v - v₀)
      have h6 : ⟪(ψ y).2, w.1⟫ = 0 :=
        hL.inner_fderiv_symm_eq_zero hφ' hV hyt h2 (V.sub_mem hvV hv₀V)
      have h7 : ⟪w.1, ‖(ψ y).2‖⁻¹ • (ψ y).2⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, h6, mul_zero]
      have h8 : ‖D w‖ ≤ K * ‖v - v₀‖ := (D.comp (fderiv ℝ ψ y)).le_of_opNorm_le
        ((hD.comp y (hψd hyt)).le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds h1)
          fun z hz => (hδt hz).1) hK') _
      have h9 : ‖(orientedLine (ψ y)).1 - (orientedLine x₀).1‖ ≤ K * ‖v - v₀‖ := by
        have h10 := hK.dist_le_mul y (hδt h1).1 v₀ (hδt (mem_ball_self hδ)).1
        rw [dist_eq_norm, dist_eq_norm, hy, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hτ.1, ← hy] at h10
        simp only [hΛ, hψ₀] at h10
        refine (le_max_left _ _).trans (h10.trans ?_)
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
      show |⟪(ψ y).1 - (orientedLine x₀).1, D w⟫ + ⟪w.1, ‖(ψ y).2‖⁻¹ • (ψ y).2⟫| ≤ _
      rw [h7, add_zero, hDv, ← inner_orientedLine_fst_sub _ _ (inner_contactPart_snd (hψp hyt) w),
        ← hDv]
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul h9 h8 (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    choose! a ha hab using @hfd
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f)
      (fun τ hτ => (ha hτ).hasDerivWithinAt) fun τ hτ => hab (Ico_subset_Icc_self hτ)
    have h0 : ⟪x₀.1 - (orientedLine x₀).1, ‖x₀.2‖⁻¹ • x₀.2⟫ = ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫ := by
      rw [inner_sub_left, inner_orientedLine_fst hp, sub_zero]
    simpa [hf, hψ₀, h0] using h1
  -- and the lines determine the points
  obtain ⟨K', hK', hF⟩ : ∃ K', 0 ≤ K' ∧ ∀ᶠ v in 𝓝 v₀, v ∈ V → ‖(ψ v).2‖ = ‖x₀.2‖ →
      ‖v - v₀‖ ≤ K' * ‖Λ v - Λ v₀‖ := by
    obtain ⟨D, hD, hDv⟩ := hasFDerivAt_orientedLine hp
    set N := ‖x₀.2‖⁻¹ • (innerSL ℝ x₀.2).comp (ContinuousLinearMap.snd ℝ Space Space) with hN
    have h1 : HasFDerivAt (fun x => (orientedLine x, ‖x.2‖)) (D.prod N) (ψ v₀) := by
      rw [hψ₀]
      exact hD.prodMk (hasFDerivAt_norm_snd hp)
    have h2 := h1.comp v₀ (hψd ht)
    set A := (D.prod N).comp (fderiv ℝ ψ v₀) with hA
    have hinj : LinearMap.ker (A.toLinearMap.comp V.subtype) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext ?_
      set y := fderiv ℝ ψ v₀ w with hy
      have h3 : D y = 0 := congrArg Prod.fst hw
      have h4 : N y = 0 := congrArg Prod.snd hw
      have h5 : ⟪x₀.2, y.1⟫ = 0 := by
        have := hL.inner_fderiv_symm_eq_zero hφ' hV ht hv₀V w.2
        rwa [← hψ, hψ₀] at this
      have h6 : ⟪x₀.2, y.2⟫ = 0 := by simpa [hN, hp] using h4
      rw [hDv] at h3
      have h7 : (contactPart x₀ y).2 = 0 := congrArg Prod.snd h3
      have h8 : (contactPart x₀ y).1 = 0 := by simpa [h7] using congrArg Prod.fst h3
      have h9 : y = 0 := by
        refine Prod.ext ?_ ?_
        · simpa [contactPart, real_inner_smul_right, real_inner_comm x₀.2, h5] using h8
        · simpa [contactPart, real_inner_smul_right, real_inner_comm x₀.2, h6, hp] using h7
      have h10 := fderiv_symm_fderiv (φ := ψ) hφ' hφ ht w
      rw [← hy, h9, map_zero] at h10
      exact h10.symm
    obtain ⟨K', hK0, hK'⟩ := LinearMap.exists_antilipschitzWith _ hinj
    refine ⟨2 * K', by positivity, ?_⟩
    have hK0 : (0 : ℝ) < K' := hK0
    filter_upwards [h2.isLittleO.def (c := (2 * (K' : ℝ))⁻¹) (by positivity)] with v hv hvV hvn
    have h3 : ‖v - v₀‖ ≤ K' * ‖A (v - v₀)‖ := by
      simpa using hK'.le_mul_dist ⟨v - v₀, V.sub_mem hvV hv₀V⟩ 0
    have h4 : ‖(Λ v - Λ v₀, (0 : ℝ)) - A (v - v₀)‖ ≤ (2 * (K' : ℝ))⁻¹ * ‖v - v₀‖ := by
      simpa [hvn, hψ₀, hΛ] using hv
    have h5 : ‖A (v - v₀)‖ ≤ ‖Λ v - Λ v₀‖ + (2 * (K' : ℝ))⁻¹ * ‖v - v₀‖ := by
      refine (norm_le_norm_add_norm_sub (Λ v - Λ v₀, (0 : ℝ)) _).trans (add_le_add ?_ h4)
      simp [Prod.norm_def]
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 hK0.le)
    have h7 : K' * ((2 * (K' : ℝ))⁻¹ * ‖v - v₀‖) = ‖v - v₀‖ / 2 := by field_simp
    rw [mul_add, h7] at h6
    linarith
  refine ⟨K ^ 2 * K' ^ 2, by positivity, ?_⟩
  have hφc : Tendsto φ (𝓝 x₀) (𝓝 v₀) := φ.continuousAt hx
  filter_upwards [hφc.eventually (hF.and (ball_mem_nhds v₀ hδ)), φ.open_source.mem_nhds hx]
    with x hx1 hxs hxL hxn
  have hxV := (hV _ hxs).1 hxL
  have hψx : ψ (φ x) = x := φ.left_inv hxs
  have h1 := hG hx1.2 hxV
  have h2 := hx1.1 hxV (by rw [hψx, hxn])
  simp only [hΛ, hψx, hψ₀] at h1 h2
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow K']
  gcongr

/-- **The position of a point on its line is stationary** near a point of a conical Lagrangian. -/
theorem IsLagrangianCone.eventually_abs_inner_sub_le (hL : IsLagrangianCone L) (hx₀ : x₀ ∈ L) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x₀, x ∈ L →
      |⟪x.1 - (orientedLine x₀).1, ‖x.2‖⁻¹ • x.2⟫ - ⟪x₀.1, ‖x₀.2‖⁻¹ • x₀.2⟫| ≤
        C * ‖orientedLine x - orientedLine x₀‖ ^ 2 := by
  have hp : x₀.2 ≠ 0 := hL.subset hx₀
  obtain ⟨C, hC, h⟩ := exists_forall_chart hL hx₀
  refine ⟨C, hC, ?_⟩
  have h1 : Tendsto (fun x : Phase => scaleFibre (‖x₀.2‖ / ‖x.2‖) x) (𝓝 x₀) (𝓝 x₀) := by
    have h2 : ContinuousAt (fun x : Phase => scaleFibre (‖x₀.2‖ / ‖x.2‖) x) x₀ :=
      continuousAt_fst.prodMk ((continuousAt_const.div continuousAt_snd.norm
        (norm_ne_zero_iff.2 hp)).smul continuousAt_snd)
    have h3 := h2.tendsto
    rwa [div_self (norm_ne_zero_iff.2 hp), scaleFibre, one_smul] at h3
  filter_upwards [h1.eventually h] with x hx hxL
  have hx0 : x.2 ≠ 0 := hL.subset hxL
  have hc : 0 < ‖x₀.2‖ / ‖x.2‖ := div_pos (norm_pos_iff.2 hp) (norm_pos_iff.2 hx0)
  have h2 := hx (hL.scale_mem x hxL _ hc) (by simp [scaleFibre, norm_smul, hx0])
  rwa [orientedLine_scaleFibre hc, direction_scaleFibre hc] at h2

end KnotContact.Compactness
