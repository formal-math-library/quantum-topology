/-
A germ along the rim of a disc extends over the disc.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.RimGerm

/-!
# Filling a disc

A germ of a diffeomorphism along the rim of the horizontal disc which keeps the plane near the rim
is the germ of a map which carries the whole disc to itself and is a diffeomorphism near it.

## Main results

* `IsRimGerm.exists_filling`: the map.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A smooth map of the disc to itself which keeps the circle and the inside and has injective
differentials is onto. -/
theorem closedBall_subset_image {P : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall 0 1 ⊆ O)
    (hP : ContDiffOn ℝ ∞ P O) (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ P z))
    (h1 : sphere 0 1 ⊆ P '' sphere 0 1) (h1' : ∀ z, ‖z‖ = 1 → ‖P z‖ = 1)
    (hin : ∀ z, ‖z‖ < 1 → ‖P z‖ < 1) : closedBall 0 1 ⊆ P '' closedBall 0 1 := by
  have hbO : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z := fun z hz =>
    isLocalDiffeomorphAt_of_injective_fderiv (hO.mem_nhds (hDO (ball_subset_closedBall hz))) hP
      (hd z (ball_subset_closedBall hz))
  have hball : ball 0 1 ⊆ P '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union
      (v := (P '' closedBall 0 1)ᶜ) (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hbO)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hP.continuousOn.mono hDO)).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun y hy => ?_)
      ⟨P 0, mem_ball_zero_iff.2 (hin 0 (by simp)), mem_image_of_mem P (mem_ball_self one_pos)⟩
    refine or_iff_not_imp_right.2 fun hy' => ?_
    obtain ⟨z, hz, rfl⟩ := not_not.1 hy'
    refine mem_image_of_mem P (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne
      fun hz1 => ?_))
    exact (mem_ball_zero_iff.1 hy).ne (h1' z hz1)
  rw [← ball_union_sphere]
  exact union_subset (hball.trans (image_mono subset_union_left))
    (h1.trans (image_mono subset_union_right))

/-- **A germ along the rim which keeps the plane extends over the disc.** -/
theorem IsRimGerm.exists_filling {τ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)} (h : IsRimGerm τ)
    (hflat : ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), (τ (w, 0)).2 = 0) :
    ∃ b : ℂ × ℝ → ℂ × ℝ,
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ b p) ∧
      BijOn b (closedBall 0 1 ×ˢ {0}) (closedBall 0 1 ×ˢ {0}) ∧
      ∀ᶠ p in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)), b p = τ p := by
  set V : Set ℂ := {w | ((w, (0 : ℝ)) : ℂ × ℝ) ∈ τ.source}
  have hV : IsOpen V := τ.open_source.preimage (continuous_id.prodMk continuous_const)
  have hcV : sphere 0 1 ⊆ V := fun z hz => h.mem_source (mem_sphere_zero_iff_norm.1 hz)
  have hτ0 : ContDiffOn ℝ ∞ (fun w => τ (w, 0)) V :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw => hw
  set α : ℂ → ℂ := fun w => (τ (w, 0)).1
  have hα : ContDiffOn ℝ ∞ α V := contDiff_fst.comp_contDiffOn hτ0
  obtain ⟨P, O, hO, hDO, hP, hPinj, hPin, hPd, hPα⟩ := Canon.Chartwise.exists_plane_filling hV hcV
    hα (fun z hz => h.injective_fderiv (mem_sphere_zero_iff_norm.1 hz))
    (fun x hx y hy hxy => congrArg Prod.fst (τ.injOn (hcV hx) (hcV hy) (Prod.ext hxy (by
      rw [(h.apply_mem (mem_sphere_zero_iff_norm.1 hx)).2,
        (h.apply_mem (mem_sphere_zero_iff_norm.1 hy)).2]))))
    (fun z hz => (h.apply_mem (mem_sphere_zero_iff_norm.1 hz)).1)
    fun z hz hz1 => (h.lt_iff _ hz).2 hz1
  have hPα' : ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), P w = α w :=
    mem_nhdsSet_iff_forall.2 fun z hz => hPα z hz
  -- the vertical rate of growth
  set μ : ℂ → ℝ := fun w => (fderiv ℝ τ (w, 0) (0, 1)).2
  have hμ : ContinuousOn μ V := by
    refine continuous_snd.comp_continuousOn (ContinuousOn.clm_apply (ContinuousOn.comp
      (h.contDiffOn.continuousOn_fderiv_of_isOpen τ.open_source (by simp))
      (continuous_id.prodMk continuous_const).continuousOn fun w hw => hw) continuousOn_const)
  have hμ0 : ∀ w ∈ sphere (0 : ℂ) 1, μ w ≠ 0 := fun w hw hμw => by
    have hw1 := mem_sphere_zero_iff_norm.1 hw
    have hs := h.mem_source hw1
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ α w).toLinearMap)).1
      (h.injective_fderiv hw1) (fderiv ℝ τ (w, 0) (0, 1)).1
    have h2 : fderiv ℝ τ (w, 0) (v, 0) = fderiv ℝ τ (w, 0) (0, 1) := by
      have h3 := h.hasFDerivAt_plane hs
      have h4 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp w h3).fderiv
      have h5 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp w h3).unique
        ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq (mem_nhdsSet_iff_forall.1 hflat w hw))
      exact Prod.ext ((DFunLike.congr_fun h4 v).symm.trans hv)
        ((DFunLike.congr_fun h5 v).trans hμw.symm)
    have h5 := h.fderiv_symm_fderiv hs (v, 0)
    rw [h2, h.fderiv_symm_fderiv hs] at h5
    exact one_ne_zero (congrArg Prod.snd h5)
  obtain ⟨k, hk, hkμ⟩ : ∃ k : ℝ, k * k = 1 ∧ ∀ w ∈ sphere (0 : ℂ) 1, 0 < k * μ w := by
    have hc := (isConnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0
      zero_le_one).isPreconnected
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    rcases (hμ0 1 h1).lt_or_gt with h2 | h2
    · refine ⟨-1, by norm_num, fun w hw => not_le.1 fun h3 => ?_⟩
      obtain ⟨z, hz, hz0⟩ := hc.intermediate_value h1 hw (hμ.mono hcV)
        (show (0 : ℝ) ∈ Icc (μ 1) (μ w) from ⟨h2.le, by linarith⟩)
      exact hμ0 z hz hz0
    · refine ⟨1, by norm_num, fun w hw => not_le.1 fun h3 => ?_⟩
      obtain ⟨z, hz, hz0⟩ := hc.intermediate_value hw h1 (hμ.mono hcV)
        (show (0 : ℝ) ∈ Icc (μ w) (μ 1) from ⟨by linarith, h2.le⟩)
      exact hμ0 z hz hz0
  -- the cut-off
  have hμk : IsOpen (V ∩ (fun w => k * μ w) ⁻¹' Ioi 0) :=
    (hμ.const_mul k).isOpen_inter_preimage hV isOpen_Ioi
  obtain ⟨Z, hZ, hcZ, hZα⟩ := mem_nhdsSet_iff_exists.1 (hPα'.and hflat)
  obtain ⟨χ, hχ, hχI, hχ1, L, hL, hLU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_sphere (0 : ℂ) 1) (hμk.inter hZ) (subset_inter (fun w hw => ⟨hcV hw, hkμ w hw⟩) hcZ)
  set b : ℂ × ℝ → ℂ × ℝ := fun p => χ p.1 • τ p + (1 - χ p.1) • (P p.1, k * p.2)
  have hb0 : ∀ w, b (w, 0) = (P w, 0) := fun w => by
    by_cases hw : w ∈ L
    · obtain ⟨h1, h2⟩ := hZα (hLU hw).2
      have h3 : τ (w, 0) = (P w, 0) := Prod.ext h1.symm h2
      simp only [b, h3, mul_zero, ← add_smul, add_sub_cancel, one_smul]
    · simp [b, hχ0 w hw]
  have hb : ContDiffOn ℝ ∞ b {q | q.1 ∈ O ∧ (q ∈ τ.source ∨ q.1 ∈ Lᶜ)} := fun q hq => by
    refine (ContDiffAt.add ?_ ((contDiffAt_const.sub (hχ.contDiffAt.comp q contDiffAt_fst)).smul
      (((hP.contDiffAt (hO.mem_nhds hq.1)).comp q contDiffAt_fst).prodMk
        (contDiffAt_const.mul contDiffAt_snd)))).contDiffWithinAt
    rcases hq.2 with h1 | h1
    · exact (hχ.contDiffAt.comp q contDiffAt_fst).smul
        (h.contDiffOn.contDiffAt (τ.open_source.mem_nhds h1))
    · refine (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hL.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds h1] with r hr
      simp only [hχ0 r.1 hr, zero_smul]
  have hN : IsOpen {q : ℂ × ℝ | q.1 ∈ O ∧ (q ∈ τ.source ∨ q.1 ∈ Lᶜ)} :=
    (hO.preimage continuous_fst).inter
      (τ.open_source.union (hL.isClosed.isOpen_compl.preimage continuous_fst))
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1,
      ((w, 0) : ℂ × ℝ) ∈ {q : ℂ × ℝ | q.1 ∈ O ∧ (q ∈ τ.source ∨ q.1 ∈ Lᶜ)} := fun w hw =>
    ⟨hDO hw, (em (w ∈ L)).imp (fun h1 => (hLU h1).1.1) id⟩
  have hP1 : ∀ z, ‖z‖ = 1 → ‖P z‖ = 1 := fun z hz => by
    rw [hPα'.self_of_nhdsSet z (mem_sphere_zero_iff_norm.2 hz)]
    exact (h.apply_mem hz).1
  refine ⟨b, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨w, t⟩ ⟨hw, rfl : t = 0⟩
    have hbw := ((hb.contDiffAt (hN.mem_nhds (hmem w hw))).differentiableAt (by simp)).hasFDerivAt
    have h1 : ∀ v, fderiv ℝ b (w, 0) (v, 0) = (fderiv ℝ P w v, 0) := fun v => by
      have h2 : HasFDerivAt (fun z : ℂ => b (z, 0)) ((fderiv ℝ b (w, 0)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod 0)) w :=
        HasFDerivAt.comp (g := b) w hbw ((hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℝ) w))
      rw [funext hb0] at h2
      exact DFunLike.congr_fun (h2.unique (((hP.contDiffAt (hO.mem_nhds
        (hDO hw))).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) w))) v
    have hvert : HasDerivAt (fun s : ℝ => ((w, s) : ℂ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ w).prodMk (hasDerivAt_id' _)
    have h2 : 0 < k * (fderiv ℝ b (w, 0) (0, 1)).2 := by
      have h3 : HasDerivAt (fun s : ℝ => (b (w, s)).2) (fderiv ℝ b (w, 0) (0, 1)).2 0 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt (0 : ℝ)
          (hbw.comp_hasDerivAt 0 hvert)
      by_cases hwL : w ∈ L
      · have h4 : HasDerivAt (fun s : ℝ => (τ (w, s)).2) (μ w) 0 :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt (0 : ℝ)
            ((h.hasFDerivAt (hLU hwL).1.1).comp_hasDerivAt 0 hvert)
        have h5 := (h4.const_mul (χ w)).add
          (((hasDerivAt_id' (0 : ℝ)).const_mul k).const_mul (1 - χ w))
        rw [h3.unique h5]
        have h6 : 0 < k * μ w := (hLU hwL).1.2
        have h7 := hχI w
        have h8 : k * (χ w * μ w + (1 - χ w) * (k * 1)) = χ w * (k * μ w) + (1 - χ w) := by
          linear_combination (1 - χ w) * hk
        rw [h8]
        rcases h7.1.eq_or_lt with h9 | h9
        · rw [← h9]; norm_num
        · exact add_pos_of_pos_of_nonneg (mul_pos h9 h6) (sub_nonneg.2 h7.2)
      · have h4 : HasDerivAt (fun s : ℝ => k * s) (k * 1) 0 := (hasDerivAt_id' (0 : ℝ)).const_mul k
        rw [show (fun s : ℝ => (b (w, s)).2) = fun s => k * s from
          funext fun s => by simp [b, hχ0 w hwL]] at h3
        rw [h3.unique h4, mul_one, hk]
        exact one_pos
    refine isLocalDiffeomorphAt_of_injective_fderiv (hN.mem_nhds (hmem w hw)) hb
      ((injective_iff_map_eq_zero _).2 fun ⟨v, t⟩ hv => ?_)
    have h3 : ((v, t) : ℂ × ℝ) = (v, 0) + t • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [h3, map_add, map_smul, h1] at hv
    have h4 : t = 0 := by
      have h5 : t * (fderiv ℝ b (w, 0) (0, 1)).2 = 0 := by simpa using congrArg Prod.snd hv
      exact (mul_eq_zero.1 h5).resolve_right fun h6 => h2.ne' (by rw [h6, mul_zero])
    rw [h4, zero_smul, add_zero] at hv
    rw [h4, hPd w hw ((congrArg Prod.fst hv).trans (map_zero _).symm)]
    rfl
  · rintro ⟨w, t⟩ ⟨hw, rfl : t = 0⟩
    rw [hb0]
    refine ⟨mem_closedBall_zero_iff.2 ?_, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
    exacts [(hPin w h1).le, (hP1 w h1).le]
  · rintro ⟨w, t⟩ ⟨hw, rfl : t = 0⟩ ⟨z, t⟩ ⟨hz, rfl : t = 0⟩ hwz
    rw [hb0, hb0] at hwz
    exact Prod.ext (hPinj hw hz (congrArg Prod.fst hwz)) rfl
  · rintro ⟨w, t⟩ ⟨hw, rfl : t = 0⟩
    obtain ⟨z, hz, hzw⟩ := closedBall_subset_image hO hDO hP hPd (fun y hy => by
      obtain ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, hzy⟩ := h.image_eq.superset
        (show ((y, 0) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} from ⟨hy, rfl⟩)
      exact ⟨z, hz, (hPα'.self_of_nhdsSet z hz).trans (congrArg Prod.fst hzy)⟩) hP1 hPin hw
    exact ⟨(z, 0), ⟨hz, rfl⟩, (hb0 z).trans (Prod.ext hzw rfl)⟩
  · refine mem_nhdsSet_iff_forall.2 fun ⟨z, t⟩ ⟨hz, ht⟩ => ?_
    filter_upwards [(continuous_fst.tendsto (z, t)).eventually
      (mem_nhdsSet_iff_forall.1 hχ1 z hz)] with p hp
    simp [b, hp]

end FurtherProofs.KuperbergFramed
