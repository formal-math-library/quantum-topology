/-
A one-form on three-space, made vertical near a point or near a part of the vertical axis.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Glue
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.VerticalForm

/-!
# Forms made vertical on three-space

A one-form on three-space is changed near a point, or near a part of the vertical axis, so that the
vertical direction lies there in the kernel of its exterior derivative.  The new form is near to the
old one, and its exterior derivative is near to a convex combination of the old one and a horizontal
two-form.

## Main definitions

* `FurtherProofs.TautFoliation.IsBlend`: the relation between the new form and the old one.

## Main results

* `FurtherProofs.TautFoliation.exists_vertical_near_axis`
* `FurtherProofs.TautFoliation.exists_vertical_near_point`
-/

open Set Filter
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- At `y` the form `a'` is near to `a`, and its exterior derivative is near to a convex combination
of `da` at `y` and the horizontal part of `da` at `b`. -/
structure IsBlend (a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (ε : ℝ) (b y : Space3) (u : ℝ) :
    Prop where
  mem_Icc : u ∈ Icc (0 : ℝ) 1
  abs_sub_le : ∀ v, |a' y ![v] - a y ![v]| ≤ ε * ‖v‖
  abs_extDeriv_sub_le : ∀ v v', |extDeriv a' y ![v, v'] - ((1 - u) * extDeriv a y ![v, v'] +
    u * extDeriv a b ![flat v, flat v'])| ≤ ε * ‖v‖ * ‖v'‖

theorem IsBlend.mono {a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {ε ε' u : ℝ} {b y : Space3}
    (h : IsBlend a a' ε b y u) (hε : ε ≤ ε') : IsBlend a a' ε' b y u where
  mem_Icc := h.mem_Icc
  abs_sub_le v := (h.abs_sub_le v).trans (by gcongr)
  abs_extDeriv_sub_le v v' := (h.abs_extDeriv_sub_le v v').trans (by gcongr)

/-- The value of a one-form on three-space is bounded by its norm. -/
theorem abs_apply_le (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (v : Space3) : |p ![v]| ≤ ‖p‖ * ‖v‖ := by
  simpa using p.le_opNorm ![v]

/-- **Gluing on three-space.** -/
theorem exists_glue_space {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc 0 δ,
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ s, w s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ≤ δ * σ, w s = 1) ∧
      (∀ s, σ ≤ s → w s = 0) ∧ ∀ (a m : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (q χ : Space3 → ℝ),
        ContDiff ℝ ∞ a → ContDiff ℝ ∞ m → ContDiff ℝ ∞ q → ContDiff ℝ ∞ χ → (∀ y, 0 ≤ q y) →
        (∀ y, χ y ∈ Icc (0 : ℝ) 1) → (∀ y ∈ tsupport χ, ‖m y - a y‖ ≤ C * √(q y) ∧
          ‖fderiv ℝ q y‖ ≤ C * √(q y) ∧ ‖fderiv ℝ χ y‖ ≤ C) →
        ∀ y, (∀ v, |w (q y) * χ y * (m y ![v] - a y ![v])| ≤ ε * ‖v‖) ∧ ∀ v v',
          |extDeriv (fun y => a y + (w (q y) * χ y) • (m y - a y)) y ![v, v'] -
            (extDeriv a y ![v, v'] + w (q y) * χ y *
              (extDeriv m y ![v, v'] - extDeriv a y ![v, v']))| ≤ ε * ‖v‖ * ‖v'‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_glue (I := 𝓡 3) (M := Space3) hC hε
  refine ⟨δ, hδ, fun σ hσ => ?_⟩
  obtain ⟨w, hw, hw1, h1, h0, hg⟩ := h σ hσ
  refine ⟨w, hw, hw1, h1, h0, fun a m q χ ha hm hq hχ hq0 hχ1 hc y => ?_⟩
  have hd : ∀ {f : Space3 → ℝ}, ContDiff ℝ ∞ f → ∀ y (v : TangentSpace (𝓡 3) y),
      Manifold.differential (𝓡 3) f y ![v] = fderiv ℝ f y v := fun hf y v => by
    rw [Manifold.differential_apply (hf.contMDiff.mdifferentiable (by simp) y), mfderiv_eq_fderiv]
    rfl
  obtain ⟨h2, h3⟩ := hg (fun _ v => norm (E := Space3) v) a m q χ
    ⟨(Manifold.isSmoothForm_self_iff a).2 ha, (Manifold.isSmoothForm_self_iff m).2 hm,
      hq.contMDiff, hχ.contMDiff, hq0, hχ1, fun _ v => norm_nonneg (E := Space3) v,
      fun y hy v => (abs_apply_le (m y - a y) v).trans
        (mul_le_mul_of_nonneg_right (hc y hy).1 (norm_nonneg (E := Space3) v)),
      fun y hy v => by
        rw [hd hq]
        exact ((fderiv ℝ q y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hc y hy).2.1 (norm_nonneg (E := Space3) v)),
      fun y hy v => by
        rw [hd hχ]
        exact ((fderiv ℝ χ y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hc y hy).2.2 (norm_nonneg (E := Space3) v))⟩
  refine ⟨fun v => h2 y v, fun v v' => ?_⟩
  have hE : ∀ η : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.extDeriv (𝓡 3) (M := Space3) η y = extDeriv η y := fun η =>
    congrFun (Manifold.extDeriv_self η) y
  rw [← hE, ← hE, ← hE]
  exact h3 y v v'

/-- The exterior derivative of a form between two one-forms. -/
theorem extDeriv_add_smul_sub {a m : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {u : Space3 → ℝ} {y : Space3}
    (ha : DifferentiableAt ℝ a y) (hm : DifferentiableAt ℝ m y) (hu : DifferentiableAt ℝ u y)
    (p q : Space3) :
    extDeriv (fun y => a y + u y • (m y - a y)) y ![p, q] = extDeriv a y ![p, q] +
      u y * (extDeriv m y ![p, q] - extDeriv a y ![p, q]) +
        (fderiv ℝ u y p * (m y ![q] - a y ![q]) - fderiv ℝ u y q * (m y ![p] - a y ![p])) := by
  have h1 := ha.hasFDerivAt.add (hu.hasFDerivAt.smul (hm.hasFDerivAt.sub ha.hasFDerivAt))
  have h2 : fderiv ℝ (fun y => a y + u y • (m y - a y)) y = _ := h1.fderiv
  rw [← extDerivWithin_univ, ← extDerivWithin_univ, ← extDerivWithin_univ,
    Manifold.extDerivWithin_apply_pair, Manifold.extDerivWithin_apply_pair,
    Manifold.extDerivWithin_apply_pair, fderivWithin_univ, fderivWithin_univ, fderivWithin_univ, h2]
  simp
  ring

/-- A tube about a part of the vertical axis is compact and convex. -/
theorem isCompact_tube (r c d : ℝ) :
    IsCompact {y : Space3 | ‖flat y‖ ≤ r ∧ y 2 ∈ Icc c d} ∧
      Convex ℝ {y : Space3 | ‖flat y‖ ≤ r ∧ y 2 ∈ Icc c d} := by
  have h1 : {y : Space3 | ‖flat y‖ ≤ r ∧ y 2 ∈ Icc c d} = flat ⁻¹' Metric.closedBall 0 r ∩
      (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) ⁻¹' Icc c d := by
    ext y
    rw [mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]
    rfl
  rw [h1]
  refine ⟨Metric.isCompact_of_isClosed_isBounded
    ((Metric.isClosed_closedBall.preimage flat.continuous).inter
      (isClosed_Icc.preimage (ContinuousLinearMap.continuous _)))
    ((Metric.isBounded_closedBall (x := (0 : Space3)) (r := r + (|c| + |d|))).subset
      fun y hy => ?_), ((convex_closedBall _ _).linear_preimage flat.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).toLinearMap)⟩
  have h2 : y 2 ∈ Icc c d := hy.2
  have h3 : |y 2| ≤ |c| + |d| := abs_le.2 ⟨by linarith [h2.1, neg_abs_le c, abs_nonneg d],
    by linarith [h2.2, le_abs_self d, abs_nonneg c]⟩
  have h4 : ‖y‖ ≤ ‖flat y‖ + |y 2| := by
    calc ‖y‖ = ‖flat y + y 2 • EuclideanSpace.single 2 1‖ := by rw [flat_apply, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_smul]; simp)
  rw [mem_closedBall_zero_iff]
  linarith [mem_closedBall_zero_iff.1 hy.1]

/-- A cut-off of a tube about a part of the vertical axis. -/
theorem exists_tubeCutoff (c d : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ : Space3 → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ tsupport χ, ‖flat y‖ ≤ 2 ∧ y 2 ∈ Icc (c - ε) (d + ε)) ∧
      ∀ y, ‖flat y‖ ≤ 1 → y 2 ∈ Icc (c - ε / 2) (d + ε / 2) → ∀ᶠ z in 𝓝 y, χ z = 1 := by
  have h1 : Continuous fun y : Space3 => ‖flat y‖ := flat.continuous.norm
  have h2 : Continuous fun y : Space3 => y 2 := by fun_prop
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    (t := {y : Space3 | ‖flat y‖ ≤ 2 ∧ y 2 ∈ Icc (c - ε) (d + ε)})
    (isCompact_tube 1 (c - ε / 2) (d + ε / 2)).1.isClosed (fun y hy => mem_interior.2
      ⟨{y | ‖flat y‖ < 2} ∩ (fun y : Space3 => y 2) ⁻¹' Ioo (c - ε) (d + ε),
        fun z hz => ⟨hz.1.le, Ioo_subset_Icc_self hz.2⟩,
        (isOpen_lt h1 continuous_const).inter (isOpen_Ioo.preimage h2),
        hy.1.trans_lt one_lt_two, by linarith [hy.2.1], by linarith [hy.2.2]⟩)
  refine ⟨χ, χ.contMDiff.contDiff, hχ, fun y hy => ?_, fun y h h' =>
    eventually_nhdsSet_iff_forall.1 hχ1 y ⟨h, h'⟩⟩
  exact closure_minimal (fun z (hz : χ z ≠ 0) => by_contra fun h => hz (hχ0 z h))
    (isCompact_tube 2 _ _).1.isClosed hy

/-- **Making a form vertical near an axis.** -/
theorem exists_vertical_near_axis {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (c d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ a' ∧
      (∀ y, a' y ≠ a y → ‖flat y‖ ≤ ε ∧ y 2 ∈ Icc (c - ε) (d + ε)) ∧
      (∃ ρ > 0, ∀ y, y 2 ∈ Icc (c - ρ) (d + ρ) → (‖flat y‖ < ρ ∨
        (∀ v, extDeriv a y ![EuclideanSpace.single 2 1, v] = 0) ∧
          ∀ v, extDeriv a (y 2 • EuclideanSpace.single 2 1) ![EuclideanSpace.single 2 1, v] = 0) →
        ∀ v, extDeriv a' y ![EuclideanSpace.single 2 1, v] = 0) ∧
      ∀ y, ∃ u, IsBlend a a' ε (flat y) y u := by
  set e : Space3 := EuclideanSpace.single 2 1 with he
  obtain ⟨m, hm, hmd, hma, hme⟩ := exists_verticalForm ha
  have hq : ContDiff ℝ ∞ fun y : Space3 => ‖flat y‖ ^ 2 := flat.contDiff.norm_sq ℝ
  obtain ⟨χ, hχ, hχ1, hχt, hχe⟩ := exists_tubeCutoff c d hε
  -- the constant
  obtain ⟨hK, hKc⟩ := isCompact_tube 2 (c - ε) (d + ε)
  have hs : ∀ y, √(‖flat y‖ ^ 2) = ‖flat y‖ := fun y => Real.sqrt_sq (norm_nonneg _)
  obtain ⟨C, hC, hg⟩ : ∃ C, 0 ≤ C ∧ ∀ y ∈ tsupport χ, ‖m y - a y‖ ≤ C * √(‖flat y‖ ^ 2) ∧
      ‖fderiv ℝ (fun y : Space3 => ‖flat y‖ ^ 2) y‖ ≤ C * √(‖flat y‖ ^ 2) ∧ ‖fderiv ℝ χ y‖ ≤ C := by
    have hF : ContDiff ℝ ∞ fun y => m y - a y := hm.sub ha
    obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn
      (hF.continuous_fderiv (by simp)).continuousOn
    obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn
      (hχ.continuous_fderiv (by simp)).continuousOn
    refine ⟨max (max C₁ C₂) (2 * ‖flat‖), (by positivity : 0 ≤ 2 * ‖flat‖).trans (le_max_right _ _),
      fun y hy => ⟨?_, ?_, (h2 y (hχt y hy)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
    · have h3 := hKc.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hF.differentiable (by simp) z) h1 (x := y 2 • e) (y := y) ?_ (hχt y hy)
      · rw [hma, sub_self, sub_zero, ← flat_apply] at h3
        rw [hs]
        exact h3.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          (norm_nonneg _))
      · have h4 : (y 2 • e) 2 = y 2 := by simp [he]
        rw [mem_ofPred_eq, h4, map_smul, flat_vertical, smul_zero, norm_zero]
        exact ⟨zero_le_two, (hχt y hy).2⟩
    · rw [hs, (flat.hasFDerivAt (x := y)).norm_sq.fderiv]
      have h3 : ‖(innerSL ℝ (flat y)).comp flat‖ ≤ ‖flat y‖ * ‖flat‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
      calc ‖2 • (innerSL ℝ (flat y)).comp flat‖ ≤ 2 * (‖flat y‖ * ‖flat‖) :=
            (norm_nsmul_le).trans (by gcongr; norm_num)
        _ = 2 * ‖flat‖ * ‖flat y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨δ, hδ, h⟩ := exists_glue_space hC hε
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = min δ (ε ^ 2) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσd ▸ lt_min hδ.1 (by positivity)
  have hσ1 : σ < 1 := hσd ▸ (min_le_left _ _).trans_lt hδ.2
  have hσε : σ ≤ ε ^ 2 := hσd ▸ min_le_right _ _
  obtain ⟨w, hw, hw1, h1, h0, hwg⟩ := h σ ⟨hσ0, hσd ▸ min_le_left _ _⟩
  have hwq : ContDiff ℝ ∞ fun y : Space3 => w (‖flat y‖ ^ 2) := hw.comp hq
  have hG := hwg a m _ χ ha hm hq hχ (fun y => by positivity) hχ1 hg
  refine ⟨fun y => a y + (w (‖flat y‖ ^ 2) * χ y) • (m y - a y),
    ha.add ((hwq.mul hχ).smul (hm.sub ha)), fun y hy => ?_, ?_, fun y =>
      ⟨w (‖flat y‖ ^ 2) * χ y, ⟨mul_nonneg (hw1 _).1 (hχ1 y).1,
        mul_le_one₀ (hw1 _).2 (hχ1 y).1 (hχ1 y).2⟩, fun v => ?_, fun v v' => ?_⟩⟩
  · have h2 : w (‖flat y‖ ^ 2) * χ y ≠ 0 := fun h2 => hy (by
      simp only [h2, zero_smul, add_zero])
    refine ⟨not_lt.1 fun h3 => left_ne_zero_of_mul h2 (h0 _ (hσε.trans ?_)),
      (hχt y (subset_tsupport χ (right_ne_zero_of_mul h2))).2⟩
    exact pow_le_pow_left₀ hε.le h3.le 2
  · have hδσ : δ * σ < 1 := mul_lt_one_of_nonneg_of_lt_one_left hδ.1.le hδ.2 hσ1.le
    refine ⟨min (ε / 2) (δ * σ), lt_min (half_pos hε) (mul_pos hδ.1 hσ0), fun y hy hy' v => ?_⟩
    have hy2 : y 2 ∈ Icc (c - ε / 2) (d + ε / 2) :=
      Icc_subset_Icc (sub_le_sub_left (min_le_left _ _) c) (add_le_add_right (min_le_left _ _) d) hy
    have hev : extDeriv m y ![e, v] = 0 := by
      rw [hmd, he, flat_vertical]
      exact (extDeriv a (flat y)).map_coord_zero 0 rfl
    rcases le_or_gt ‖flat y‖ 1 with h2 | h2
    · have h3 : (fun y => a y + (w (‖flat y‖ ^ 2) * χ y) • (m y - a y)) =ᶠ[𝓝 y]
          fun y => a y + w (‖flat y‖ ^ 2) • (m y - a y) := by
        filter_upwards [hχe y h2 hy2] with z hz
        rw [hz, mul_one]
      rw [h3.extDeriv_eq, extDeriv_add_smul_sub (ha.differentiable (by simp) y)
        (hm.differentiable (by simp) y) (hwq.differentiable (by simp) y), hev]
      rcases hy' with hy' | ⟨hy', hy''⟩
      · have h4 : (fun z => w (‖flat z‖ ^ 2)) =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [flat.continuous.norm.continuousAt.eventually_lt continuousAt_const
            (hy'.trans_le (min_le_right _ _))] with z hz
          exact h1 _ ((pow_le_of_le_one (norm_nonneg _) (hz.trans hδσ).le two_ne_zero).trans hz.le)
        have h5 : w (‖flat y‖ ^ 2) = 1 := h4.self_of_nhds
        rw [h4.fderiv_eq, h5]
        simp
      · have h4 : fderiv ℝ (fun z => w (‖flat z‖ ^ 2)) y e = 0 := by
          have h5 : ContDiff ℝ ∞ fun z : Space3 => w (‖z‖ ^ 2) := hw.comp (contDiff_id.norm_sq ℝ)
          have h6 : fderiv ℝ (fun z => w (‖flat z‖ ^ 2)) y = _ :=
            ((h5.differentiable (by simp) (flat y)).hasFDerivAt.comp y flat.hasFDerivAt).fderiv
          rw [h6, ContinuousLinearMap.comp_apply, flat_vertical, map_zero]
        have h5 : m y ![e] = a y ![e] := by rw [he, hme, hy'', add_zero]
        rw [hy', h4, h5]
        simp
    · have h3 : (fun y => a y + (w (‖flat y‖ ^ 2) * χ y) • (m y - a y)) =ᶠ[𝓝 y] a := by
        filter_upwards [continuousAt_const.eventually_lt flat.continuous.norm.continuousAt h2]
          with z hz
        rw [h0 _ (hσ1.le.trans (one_le_pow₀ hz.le)), zero_mul, zero_smul, add_zero]
      rw [h3.extDeriv_eq]
      exact (hy'.resolve_left fun h4 => (h2.trans (h4.trans_le
        ((min_le_right _ _).trans hδσ.le))).false).1 v
  · have h2 := (hG y).1 v
    convert h2 using 2
    simp
  · have h2 := (hG y).2 v v'
    rw [hmd] at h2
    convert h2 using 2
    ring

/-- **Making a form vertical near a point.** -/
theorem exists_vertical_near_point {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc 0 δ, ∀ p : Space3,
      ∃ a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ a' ∧
        (∀ y, σ ≤ ‖y - p‖ → a' y = a y) ∧
        (∀ y, ‖y - p‖ < δ * σ → ∀ v, extDeriv a' y ![EuclideanSpace.single 2 1, v] = 0) ∧
        ∀ y, ∃ u, IsBlend a a' ε p y u := by
  obtain ⟨C, hC⟩ := exists_verticalForm_at ha hc
  obtain ⟨δ, hδ, h⟩ := exists_glue_space (le_max_right C 2 |>.trans' zero_le_two) hε
  refine ⟨δ, hδ, fun σ hσ p => ?_⟩
  have hσ1 : σ < 1 := hσ.2.trans_lt hδ.2
  obtain ⟨w, hw, hw1, h1, h0, hwg⟩ := h (σ ^ 2) ⟨by have := hσ.1; positivity,
    (pow_le_of_le_one hσ.1.le hσ1.le two_ne_zero).trans hσ.2⟩
  obtain ⟨m, hm, hmd, hma⟩ := hC p
  have hq : ContDiff ℝ ∞ fun y : Space3 => ‖y - p‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hs : ∀ y, √(‖y - p‖ ^ 2) = ‖y - p‖ := fun y => Real.sqrt_sq (norm_nonneg _)
  have hG := hwg a m _ (fun _ => 1) ha hm hq contDiff_const (fun y => by positivity)
    (fun _ => ⟨zero_le_one, le_rfl⟩) fun y _ => by
      refine ⟨?_, ?_, ?_⟩
      · rw [hs]
        exact (hma y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · have h2 : fderiv ℝ (fun y : Space3 => ‖y - p‖ ^ 2) y = _ :=
          (((hasFDerivAt_id y).sub_const p).norm_sq).fderiv
        rw [hs, h2]
        refine (norm_nsmul_le).trans ((mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
            ContinuousLinearMap.norm_id_le)) (by positivity)).trans ?_)
        rw [innerSL_apply_norm]
        exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)
      · rw [fderiv_fun_const]
        simp
  have hwq : ContDiff ℝ ∞ fun y : Space3 => w (‖y - p‖ ^ 2) := hw.comp hq
  simp only [mul_one] at hG
  refine ⟨fun y => a y + w (‖y - p‖ ^ 2) • (m y - a y), ha.add (hwq.smul (hm.sub ha)),
    fun y hy => ?_, fun y hy v => ?_, fun y =>
      ⟨w (‖y - p‖ ^ 2), hw1 _, fun v => ?_, fun v v' => ?_⟩⟩
  · simp only [h0 _ (pow_le_pow_left₀ hσ.1.le hy 2), zero_smul, add_zero]
  · have h2 : (fun y => a y + w (‖y - p‖ ^ 2) • (m y - a y)) =ᶠ[𝓝 y] m := by
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const hy] with z hz
      have h3 : ‖z - p‖ ^ 2 ≤ δ * σ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
        refine this.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.1.le hδ.2.le two_ne_zero)
          (by positivity)
      rw [h1 _ h3, one_smul, add_sub_cancel]
    rw [h2.extDeriv_eq, hmd, flat_vertical]
    exact (extDeriv a p).map_coord_zero 0 rfl
  · have h2 := (hG y).1 v
    convert h2 using 2
    simp
  · have h2 := (hG y).2 v v'
    rw [hmd] at h2
    convert h2 using 2
    ring

end FurtherProofs.TautFoliation
