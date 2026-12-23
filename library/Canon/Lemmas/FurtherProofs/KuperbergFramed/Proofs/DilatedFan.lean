/-
A fan which is known on a large part of the half space.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DilatedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanBall
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ScaledFan

/-!
# Fans which are known on a large part of the half space

Far from the origin a fan is given by the inversion of the half space, in the chart around the
singular point of the combing.  After a homotopy of the framing this holds off a ball as small as we
want.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.exists_dilated`: the fan.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan fanInversion fanVelocity)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

section Velocity

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {Θ Θ' : EuclideanSpace ℝ (Fin 3) → M} {v : EuclideanSpace ℝ (Fin 3)}

/-- The velocity of a fan carried by a diffeomorphism. -/
theorem fanVelocity_mapFraming (φ : M ≃ₘ⟮I, I⟯ M) (hΘ : MDifferentiableAt (𝓡 3) I Θ v) :
    fanVelocity (mapFraming φ (by simp) F) (fun v => φ (Θ v)) v = fanVelocity F Θ v :=
  (congrArg (mapFraming φ (by simp) F (φ (Θ v))).symm
    (IsPresentedFraming.mfderiv_diffeomorph_comp φ hΘ _)).trans
    (IsPresentedFraming.symm_apply_mfderiv_diffeomorph φ (mapFraming_apply φ (by simp) F) _ _)

/-- A vector which is normal to the curves in a set is normal to those in the image of the set, in
the carried frame. -/
theorem inner_mapFraming_symm_eq_zero (φ : M ≃ₘ⟮I, I⟯ M) {ν : EuclideanSpace ℝ (Fin 3)} {p q : M}
    {S S' : Set M} (hq : φ q = p) (hS : ∀ y, φ y ∈ S' → y ∈ S)
    (h : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → (∀ t, c t ∈ S) → c 0 = q →
      inner ℝ ν ((F q).symm (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ))) = 0) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hcS : ∀ t, c t ∈ S') (hc0 : c 0 = p) :
    inner ℝ ν ((mapFraming φ (by simp) F p).symm (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ))) = 0 := by
  subst hc0
  obtain rfl : φ.symm (c 0) = q := by rw [← hq, φ.symm_apply_apply]
  refine Eq.trans ?_ (h (φ.symm ∘ c) (φ.symm.contMDiff.comp hc) (fun t => hS _ ?_) rfl)
  · rw [mfderiv_comp 0 (φ.symm.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    rfl
  · rw [Function.comp_apply, φ.apply_symm_apply]
    exact hcS t

/-- The velocity of a fan at a point off the origin is determined by the points which are not closer
to the origin. -/
theorem fanVelocity_congr_of_norm_le (hv : v ≠ 0) (hΘ : MDifferentiableAt (𝓡 3) I Θ v)
    (hΘ' : MDifferentiableAt (𝓡 3) I Θ' v) (h : ∀ᶠ w in 𝓝 v, ‖v‖ ≤ ‖w‖ → Θ' w = Θ w) :
    fanVelocity F Θ' v = fanVelocity F Θ v := by
  set s : Set (EuclideanSpace ℝ (Fin 3)) := {w | ‖v‖ ^ 2 ≤ inner ℝ v w}
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs : UniqueMDiffWithinAt (𝓡 3) s v := by
    refine (uniqueDiffWithinAt_convex (convex_halfSpace_ge (innerSL ℝ v).isBoundedLinearMap.1 _)
      ⟨(2 : ℝ) • v, interior_maximal (fun w (hw : ‖v‖ ^ 2 < inner ℝ v w) => hw.le)
        (isOpen_lt continuous_const (innerSL ℝ v).continuous) ?_⟩
      (subset_closure (real_inner_self_eq_norm_sq v).ge)).uniqueMDiffWithinAt
    change ‖v‖ ^ 2 < inner ℝ v ((2 : ℝ) • v)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [pow_pos hv0 2]
  have h1 : Θ' =ᶠ[𝓝[s] v] Θ := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hws
    refine hw (le_of_mul_le_mul_left ?_ hv0)
    rw [← sq]
    exact hws.trans (real_inner_le_norm v w)
  have h2 : Θ' v = Θ v := h.self_of_nhds le_rfl
  have h3 : (mfderiv (𝓡 3) I Θ' v : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) I Θ v :=
    (mfderivWithin_eq_mfderiv hs hΘ').symm.trans
      ((h1.mfderivWithin_eq h2).trans (mfderivWithin_eq_mfderiv hs hΘ))
  have h4 : ∀ q, q = Θ v → ∀ w : EuclideanSpace ℝ (Fin 3), (F q).symm w = (F (Θ v)).symm w := by
    rintro _ rfl w
    rfl
  exact (h4 _ h2 _).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) => (F (Θ v)).symm (L (EuclideanSpace.single 2 1))) h3)

end Velocity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ r : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ Θ : VecThree → M} {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {T : M → unitInterval}
  {G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Near the point from which a fan starts only the far part of the half space arrives. -/
theorem eq_fanInversion_of_isFan (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {w q : VecThree} (hw : 0 ≤ σ * w 2) (hq : ‖q‖ < 1 / 2) (hwq : Θ w = χ (!₂[0, σ / 2, 0] + q)) :
    2 < ‖w‖ ∧ fanInversion w = q := by
  obtain ⟨hc, -, hinj, -, ⟨d, -, -, hop, -⟩, hfar, -⟩ := hΘ
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  have key {w q : VecThree} (hw : 0 < σ * w 2) (hq : ‖q‖ < 1 / 2)
      (hwq : Θ w = χ (!₂[0, σ / 2, 0] + q)) : 2 ≤ ‖w‖ := by
    have h1 := (hop.subset (mem_image_of_mem Θ hw)).1.2
    rw [hwq, mem_ofPred, not_le] at h1
    obtain ⟨v, hv, hv2, e⟩ := exists_apply_eq_of_mem_startBall hσ hχ.2.2.2 hfar
      (mem_closedBall_iff_norm.2 (by simpa using hq.le)) h1
    rwa [hinj hw hv (hwq.trans e.symm)]
  have h2 : 2 ≤ ‖w‖ := by
    rcases hw.eq_or_lt with h0 | h0
    · by_contra! hw2
      have := neBot_nhdsWithin_half (by rcases hσ with rfl | rfl <;> norm_num) hw
      have h3 : (fun q => χ (!₂[0, σ / 2, 0] + q)) '' ball 0 (1 / 2) ∈ 𝓝 (Θ w) := by
        rw [hwq]
        exact (hE.2.2.1.isLocalDiffeomorph hE.1).isOpenMap.image_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))
      have h4 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] w) (𝓝 (Θ w)) :=
        (hc w hw).mono_left (nhdsWithin_mono w fun v (hv : 0 < σ * v 2) => hv.le)
      have h5 : Tendsto norm (𝓝[{v : VecThree | 0 < σ * v 2}] w) (𝓝 ‖w‖) :=
        (continuous_norm.tendsto w).mono_left nhdsWithin_le_nhds
      obtain ⟨v, hv, ⟨q', hq', e⟩, hv2⟩ := (eventually_mem_nhdsWithin.and
        ((h4.eventually h3).and (h5.eventually (gt_mem_nhds hw2)))).exists
      exact hv2.not_ge (key hv (mem_ball_zero_iff.1 hq') e.symm)
    · exact key h0 hq hwq
  have h3 : fanInversion w = q := hE.2.1 ((hfar w hw h2).symm.trans hwq)
  refine ⟨?_, h3⟩
  rw [← h3, (fanInversion_fanInversion (norm_pos_iff.1 (two_pos.trans_le h2))).1, one_div] at hq
  exact (inv_lt_inv₀ (two_pos.trans_le h2) two_pos).1 hq

/-- A fan in another scale, carried by an isotopy which stretches a ball. -/
def stretchedFan (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (r : ℝ) (Θ : VecThree → M) (t : ℝ) (v : VecThree) : M :=
  Φ t (Θ ((1 + t ^ 2 * (r - 1)) • v))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Far from the origin the fan does not change. -/
theorem stretchedFan_eq (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ) (hr : 1 ≤ r)
    (hfar : ∀ v, 0 ≤ σ * v 2 → 2 ≤ ‖v‖ → Θ v = χ (!₂[0, σ / 2, 0] + fanInversion v)) {t : ℝ}
    (ht : t ∈ Icc 0 1) {v : VecThree} (hv : 0 ≤ σ * v 2) (hv2 : 2 ≤ ‖(1 + t ^ 2 * (r - 1)) • v‖) :
    stretchedFan Φ r Θ t v = χ (!₂[0, σ / 2, 0] + fanInversion v) := by
  have h1 : 0 < 1 + t ^ 2 * (r - 1) :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (sub_nonneg.2 hr)))
  have h2 : ‖fanInversion ((1 + t ^ 2 * (r - 1)) • v)‖ ≤ 1 := by
    rw [(fanInversion_fanInversion (norm_pos_iff.1 (two_pos.trans_le hv2))).1]
    exact inv_le_one_of_one_le₀ (one_le_two.trans hv2)
  rw [stretchedFan, hfar _ ?_ hv2]
  · refine (hΦ.apply_eq ht h2).trans (congrArg (fun q => χ (!₂[0, σ / 2, 0] + q)) ?_)
    rw [fanInversion_smul, smul_inv_smul₀ h1.ne']
  · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg h1.le hv

/-- The part of the half space in which the times are smaller than `1`. -/
theorem eq_one_or_of_stretchedFan (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ) (hr : 1 < r)
    (hT : ∀ p, T p ≠ 1 → ∃ q, χ (!₂[0, σ / 2, 0] + q) = p ∧ 2 * ‖q‖ < r ∧
      2 * ‖q‖ ≤ 1 + (T p : ℝ) ^ 2 * (r - 1)) {v : VecThree} (hv : 0 ≤ σ * v 2) :
    T (stretchedFan Φ r Θ 1 v) = 1 ∨ 2 < ‖r • v‖ ∧
      2 ≤ ‖(1 + (T (stretchedFan Φ r Θ 1 v) : ℝ) ^ 2 * (r - 1)) • v‖ := by
  refine or_iff_not_imp_left.2 fun h1 => ?_
  obtain ⟨q, hq, hqr, hqm⟩ := hT _ h1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  have h2 : ‖r⁻¹ • q‖ < 1 / 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0]
    linarith
  have h3 : Θ (r • v) = χ (!₂[0, σ / 2, 0] + r⁻¹ • q) := by
    refine (Φ 1).injective ?_
    have h4 := hΦ.apply_eq (t := 1) (by simp) (h2.le.trans (by norm_num))
    simp only [one_pow, one_mul, add_sub_cancel, smul_inv_smul₀ hr0.ne'] at h4
    change Φ 1 _ = Φ 1 _
    rw [h4, hq, stretchedFan, one_pow, one_mul, add_sub_cancel]
  have h5 : 0 ≤ σ * (r • v) 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg hr0.le hv
  obtain ⟨h6, h7⟩ := eq_fanInversion_of_isFan hσ hχ hΘ h5 h2 h3
  have h8 : v ≠ 0 := by
    rintro rfl
    rw [smul_zero, norm_zero] at h6
    exact two_pos.not_gt h6
  rw [fanInversion_smul, (smul_right_injective VecThree (inv_ne_zero hr0.ne')).eq_iff] at h7
  rw [← h7, (fanInversion_fanInversion h8).1, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 h8)]
    at hqm
  refine ⟨h6, ?_⟩
  rwa [norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one
    (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hr.le)))]

/-- At every point the new fan is the old one, carried for the time at which the framing is carried
there. -/
theorem stretchedFan_time (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ) (hr : 1 < r)
    (hT : ∀ p, T p ≠ 1 → ∃ q, χ (!₂[0, σ / 2, 0] + q) = p ∧ 2 * ‖q‖ < r ∧
      2 * ‖q‖ ≤ 1 + (T p : ℝ) ^ 2 * (r - 1)) {v : VecThree} (hv : 0 ≤ σ * v 2) :
    stretchedFan Φ r Θ (T (stretchedFan Φ r Θ 1 v)) v = stretchedFan Φ r Θ 1 v := by
  obtain ⟨-, -, -, -, -, hfar, -⟩ := id hΘ
  rcases eq_one_or_of_stretchedFan hσ hχ hΘ hΦ hr hT hv with h1 | ⟨h1, h2⟩
  · rw [h1, Icc.coe_one]
  · rw [stretchedFan_eq hΦ hr.le hfar (Subtype.mem _) hv h2,
      stretchedFan_eq hΦ hr.le hfar (by simp) hv (by simpa using h1.le)]

/-- **The velocity of the new fan in the framing which is carried for these times.** -/
theorem fanVelocity_stretchedFan (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ) (hr : 1 < r)
    (hT : ∀ p, T p ≠ 1 → ∃ q, χ (!₂[0, σ / 2, 0] + q) = p ∧ 2 * ‖q‖ < r ∧
      2 * ‖q‖ ≤ 1 + (T p : ℝ) ^ 2 * (r - 1)) {v : VecThree} (hv : 0 < σ * v 2) :
    fanVelocity (fun p => mapFraming (Φ (T p)) (by simp) G p) (stretchedFan Φ r Θ 1) v =
      (1 + (T (stretchedFan Φ r Θ 1 v) : ℝ) ^ 2 * (r - 1)) • fanVelocity G Θ
        ((1 + (T (stretchedFan Φ r Θ 1 v) : ℝ) ^ 2 * (r - 1)) • v) := by
  obtain ⟨-, hsm, -, -, -, hfar, -⟩ := id hΘ
  have hopen : IsOpen {v : VecThree | 0 < σ * v 2} := isOpen_lt continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hm (t : ℝ) : 0 < 1 + t ^ 2 * (r - 1) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg t) (sub_nonneg.2 hr.le))
  have hmv (t : ℝ) : 0 < σ * ((1 + t ^ 2 * (r - 1)) • v) 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos (hm t) hv
  have hd (t : ℝ) : MDifferentiableAt (𝓡 3) (𝓡 3) Θ ((1 + t ^ 2 * (r - 1)) • v) :=
    (hsm.contMDiffAt (hopen.mem_nhds (hmv t))).mdifferentiableAt (by simp)
  have hd' (t : ℝ) : MDifferentiableAt (𝓡 3) (𝓡 3) (fun v => Θ ((1 + t ^ 2 * (r - 1)) • v)) v :=
    (hd t).comp v ((contDiff_const_smul _).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hd'' (t : ℝ) : MDifferentiableAt (𝓡 3) (𝓡 3) (stretchedFan Φ r Θ t) v :=
    ((Φ t).contMDiff.mdifferentiableAt (by simp)).comp v (hd' t)
  refine Eq.trans ?_ ((fanVelocity_mapFraming (Φ (T (stretchedFan Φ r Θ 1 v))) (hd' _)).trans
    (fanVelocity_comp_smul (hd _)))
  change fanVelocity (mapFraming (Φ (T (stretchedFan Φ r Θ 1 v))) (by simp) G)
    (stretchedFan Φ r Θ 1) v = fanVelocity _ (stretchedFan Φ r Θ (T (stretchedFan Φ r Θ 1 v))) v
  rcases eq_one_or_of_stretchedFan hσ hχ hΘ hΦ hr hT hv.le with h1 | ⟨h1, h2⟩
  · rw [h1, Icc.coe_one]
  refine fanVelocity_congr_of_norm_le (fun h0 => ?_) (hd'' _) (hd'' 1) ?_
  · rw [h0] at hv
    simp at hv
  filter_upwards [hopen.mem_nhds hv] with w hw hvw
  have hle (t : ℝ) : ‖t • v‖ ≤ ‖t • w‖ := by
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left hvw (norm_nonneg t)
  rw [stretchedFan_eq hΦ hr.le hfar (Subtype.mem _) (le_of_lt hw) (h2.trans (hle _)),
    stretchedFan_eq hΦ hr.le hfar (by simp) (le_of_lt hw) (by simpa using h1.le.trans (hle r))]

/-- The limit of the directions of a field which is run through in a variable scale. -/
theorem tendsto_normalized_of_smul {u w : VecThree → VecThree} {m : VecThree → ℝ} {m₀ : ℝ}
    {s : Set VecThree} {x ν : VecThree} (hu : ∀ v ∈ s, u v = m v • w (m v • v)) (hm : ∀ v, 0 < m v)
    (hms : ∀ v ∈ s, m v • v ∈ s) (hmx : Tendsto m (𝓝[s] x) (𝓝 m₀))
    (hw : Tendsto (fun v => ‖w v‖⁻¹ • w v) (𝓝[s] (m₀ • x)) (𝓝 ν)) :
    Tendsto (fun v => ‖u v‖⁻¹ • u v) (𝓝[s] x) (𝓝 ν) := by
  refine (hw.comp (tendsto_nhdsWithin_iff.2 ⟨hmx.smul (tendsto_id.mono_left nhdsWithin_le_nhds),
    eventually_mem_nhdsWithin.mono hms⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [hu v hv, norm_smul, Real.norm_of_nonneg (hm v).le, mul_inv, mul_smul, smul_comm _ (m v),
    inv_smul_smul₀ (hm v).ne']
  rfl

/-- **The fan in another scale**, for the framing which is stretched around the ball in which it
starts. -/
theorem isFan_stretchedFan [T2Space M] (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hγ : ∀ v j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΦ : IsDilation (fun q => χ (!₂[0, σ / 2, 0] + q)) r Φ) (hr : 1 < r) (hTc : Continuous T)
    (hT : ∀ p, T p ≠ 1 → ∃ q, χ (!₂[0, σ / 2, 0] + q) = p ∧ 2 * ‖q‖ < r ∧
      2 * ‖q‖ ≤ 1 + (T p : ℝ) ^ 2 * (r - 1)) :
    IsFan (fun p => mapFraming (Φ (T p)) (by simp) G p) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ
      (fun q => χ (!₂[0, σ / 2, 0] + q)) (stretchedFan Φ r Θ 1) := by
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hside (t : ℝ) (p : M) := side_iff_of_sign_eq (hΦ.sign_apply hE.2.2.2 t p)
  have hγE (j : Fin g) (z : Circle) : ∀ᶠ x in 𝓝 (γ j z), ∀ t, Φ t x = x :=
    hΦ.eventually_eq hE.1.continuous fun ⟨_, hv⟩ => hγ _ j z hv
  obtain ⟨-, -, -, -, -, hfar, hopp, harr, -⟩ := id hΘ
  have hm (t : ℝ) : 0 < 1 + t ^ 2 * (r - 1) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg t) (sub_nonneg.2 hr.le))
  have hmv (t : ℝ) {v : VecThree} (hv : 0 < σ * v 2) : 0 < σ * ((1 + t ^ 2 * (r - 1)) • v) 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos (hm t) hv
  have hΘ₁ := isFan_comp_smul (isFan_mapFraming hσ hΘ (Φ 1) (fun j z => (hγE j z).self_of_nhds 1)
    (hside 1)) hr.le
  have hΞ : (fun v => (Φ 1 ∘ Θ) (r • v)) = stretchedFan Φ r Θ 1 := by
    funext v
    simp [stretchedFan]
  rw [hΞ] at hΘ₁
  obtain ⟨hc, hsm, hinj, hbij, hdisc, -, -, harr₁, hnear⟩ := hΘ₁
  refine ⟨hc, hsm, hinj, hbij, hdisc, fun v hv hv2 => stretchedFan_eq hΦ hr.le hfar (by simp) hv ?_,
    fun v hv => ?_, fun x hx hxγ => ?_, fun j => (hnear j).congr hc ?_⟩
  · rw [norm_smul, one_pow, one_mul, add_sub_cancel, Real.norm_of_nonneg hr0.le]
    exact hv2.trans (le_mul_of_one_le_left (norm_nonneg v) hr.le)
  · rw [fanVelocity_stretchedFan hσ hχ hΘ hΦ hr hT hv, norm_smul, Real.norm_of_nonneg (hm _).le,
      PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_lt_mul_of_pos_left (hopp _ (hmv _ hv)) (hm _)
  · have hx0 : 0 ≤ σ * x 2 := by rw [hx, mul_zero]
    by_cases hxS : stretchedFan Φ r Θ 1 x ∈ {p | σ * h p ≤ 0}
    · have hval := stretchedFan_time hσ hχ hΘ hΦ hr hT hx0
      obtain ⟨ν, hν, hν1, hcurve, -⟩ := harr
        ((1 + (T (stretchedFan Φ r Θ 1 x) : ℝ) ^ 2 * (r - 1)) • x) (by simp [hx]) fun j e =>
          hxγ j (by rw [← hval, stretchedFan, e, (hγE j 1).self_of_nhds])
      refine ⟨ν, tendsto_normalized_of_smul (fun v hv => fanVelocity_stretchedFan hσ hχ hΘ hΦ hr hT
        hv) (fun v => hm _) (fun v hv => hmv _ hv) ?_ hν, hν1, fun c hc' hcS hc0 => ?_,
        fun h1 => absurd hxS h1⟩
      · have h1 : Tendsto (fun v => T (stretchedFan Φ r Θ 1 v)) (𝓝[{v | 0 < σ * v 2}] x)
            (𝓝 (T (stretchedFan Φ r Θ 1 x))) := (hTc.tendsto _).comp
          ((hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le))
        have h2 : Continuous fun q : unitInterval => 1 + (q : ℝ) ^ 2 * (r - 1) := by fun_prop
        exact (h2.tendsto _).comp h1
      · refine inner_mapFraming_symm_eq_zero _ hval (fun y hy => ?_) hcurve hc' hcS hc0
        have h1 := hside (T (stretchedFan Φ r Θ 1 x)) y
        rcases hσ with rfl | rfl <;> simpa [h1] using hy
    · have hx2 : ‖r • x‖ < 2 := by
        by_contra! h1
        refine hxS ?_
        change σ * h (stretchedFan Φ r Θ 1 x) ≤ 0
        have h2 : h (χ (!₂[0, σ / 2, 0] + fanInversion x)) = 0 := by
          rw [← sign_eq_zero_iff, hE.2.2.2, fanInversion_apply_two, hx, mul_zero, sign_zero]
        rw [stretchedFan_eq hΦ hr.le hfar (by simp) hx0 (by simpa using h1), h2, mul_zero]
      have h3 : ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, ‖r • v‖ < 2 :=
        nhdsWithin_le_nhds (((continuous_const_smul r).norm.tendsto x).eventually (gt_mem_nhds hx2))
      have hG {v : VecThree} (hv : 0 ≤ σ * v 2) (hv2 : ‖r • v‖ < 2) :
          mapFraming (Φ (T (stretchedFan Φ r Θ 1 v))) (by simp) G (stretchedFan Φ r Θ 1 v) =
            mapFraming (Φ 1) (by simp) G (stretchedFan Φ r Θ 1 v) := by
        rw [(eq_one_or_of_stretchedFan hσ hχ hΘ hΦ hr hT hv).resolve_right
          fun h1 => h1.1.not_gt hv2, Icc.coe_one]
      obtain ⟨ν, hν, hν1, hcurve, hpv⟩ := harr₁ x hx hxγ
      refine ⟨ν, hν.congr' ?_, hν1, fun c hc' hcS hc0 => ?_, fun h1 => ⟨(hpv h1).1,
        fun w t hw => (hpv h1).2 w t ?_⟩⟩
      · filter_upwards [h3, self_mem_nhdsWithin] with v hv2 hv
        have h4 : fanVelocity (fun p => mapFraming (Φ (T p)) (by simp) G p)
            (stretchedFan Φ r Θ 1) v =
              fanVelocity (mapFraming (Φ 1) (by simp) G) (stretchedFan Φ r Θ 1) v := by
          rw [fanVelocity, hG (le_of_lt hv) hv2]
          rfl
        rw [h4]
      · have h4 := hcurve c hc' hcS hc0
        rw [← hG hx0 hx2] at h4
        exact h4
      · rwa [IsPresentedFraming.planeVelocity, hG hx0 hx2] at hw
  · filter_upwards [(hγE j 1).eventually_nhds] with q hq
    rw [mapFraming_of_eventuallyEq _ (hq.mono fun x hx => hx _),
      mapFraming_of_eventuallyEq _ (hq.mono fun x hx => hx _)]

/-- **The fan is known on a part of the half space which is as large as we want**, after a homotopy
of the framing. -/
theorem HasLooseFan.exists_dilated [T2Space M]
    {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : HasLooseFan o h σ γ χ F)
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hγ : ∀ v j z, χ v ≠ γ j z) (R : ℝ) :
    ∃ (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (Θ : VecThree → M),
      IsSideHomotopic o h σ γ χ F G ∧
      IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ ∧
      ∀ v, 0 ≤ σ * v 2 → 1 ≤ R * ‖v‖ → Θ v = χ (!₂[0, σ / 2, 0] + fanInversion v) := by
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  obtain ⟨δ, hδ, hG, hp⟩ : ∃ δ > 0, IsFraming o G ∧ IsSidePinned h σ γ χ δ G := by
    obtain ⟨δ, hδ, K, -, -, rfl, hK⟩ := hFG
    exact ⟨δ, hδ, hK 1⟩
  have hr : 1 < max 2 (2 * R) := one_lt_two.trans_le (le_max_left _ _)
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  have hloc := hE.2.2.1.isLocalDiffeomorph hE.1
  obtain ⟨Φ, hΦ⟩ := exists_isDilation hloc hE.2.1 hr.le
  obtain ⟨T, hT, hT0, hT1⟩ := exists_dilationTime hloc hE.2.1 hr
  obtain ⟨-, -, -, -, -, hfar, -⟩ := id hΘ
  refine ⟨_, _, hFG.trans (isSideHomotopic_dilation hG hδ hp hσ hh hreg hχ hγ hΦ hT hT0),
    isFan_stretchedFan hσ hχ hγ hΘ hΦ hr hT hT1, fun v hv hv2 =>
      stretchedFan_eq hΦ hr.le hfar (by simp) hv ?_⟩
  rw [norm_smul, one_pow, one_mul, add_sub_cancel, Real.norm_of_nonneg (zero_lt_one.trans hr).le]
  linarith [mul_le_mul_of_nonneg_right (le_max_right 2 (2 * R)) (norm_nonneg v)]

end FurtherProofs.KuperbergFramed

end
