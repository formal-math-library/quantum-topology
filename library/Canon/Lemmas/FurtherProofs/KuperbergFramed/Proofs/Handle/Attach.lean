/-
A handle is attached to a handlebody with a fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.ChangedFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.HandleFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckField
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RegularFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ShearedPath

/-!
# Handles and fans up to homotopy

A handle is attached to the lower handlebody in a chart in which the framing is constant. If the
framing has a fan up to homotopy before, then it has one afterwards, for the old circles and the
boundary circle of the middle disc of the neck.

## Main results

* `HasLooseFan.attach`: the fan of the handlebody with the handle.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open IsPresentedFraming (IsFan fanInversion)
open scoped ContDiff Topology Manifold Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h h' : M → ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {φ : OpenPartialHomeomorph M VecThree}

/-- **A handle is attached to a handlebody with a fan.** -/
theorem HasLooseFan.attach (hF : HasLooseFan o h (-1) γ χ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j)) (hγ : ∀ v j z, χ v ≠ γ j z)
    (hφ : IsNeckChart h h' φ) (hFφ : IsChartFrame φ neckBox F)
    (hφχ : φ.symm '' neckBox ⊆ range χ)
    (hdisj : Disjoint (φ.symm '' neckBox) (χ '' closedBall 0 1)) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    HasLooseFan o h' (-1)
      (Fin.cons (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) γ) χ F := by
  obtain ⟨k, hk⟩ := exists_isEndCharts
  have hFr : IsFraming o F := by
    obtain ⟨_, _, ⟨_, _, K, _, rfl, _, hp⟩, _⟩ := hF
    exact (hp 0).1
  have hκ := fun i => hk.isSurfaceChart hφ hFr hFφ i
  have hbγ : ∀ j z, γ j z ∉ φ.symm '' neckBox := fun j z hz => by
    obtain ⟨v, hv⟩ := hφχ hz
    exact hγ v j z hv
  have hbox : ∀ i v, (φ.symm ∘ k i) v ∈ φ.symm '' neckBox := fun i v =>
    mem_image_of_mem φ.symm (hk.mem_box i v)
  have hsub : ∀ i (B : Set VecThree), (φ.symm ∘ k i) '' B ⊆ φ.symm '' neckBox := fun i B => by
    rintro _ ⟨v, -, rfl⟩
    exact hbox i v
  obtain ⟨G, Θ, x, r, hr, ⟨δ, hδ, K, hK, rfl, rfl, hp⟩, hΘ, hx⟩ := hF.exists_regular (.inr rfl) hh
    hreg hχ hγc hγ hκ (fun i => hφχ (hbox i 0)) (fun i => hdisj.mono_left (hsub i _))
    (fun i j => disjoint_left.2 fun p hp => by
      rintro ⟨z, rfl⟩
      exact hbγ j z (hsub i _ hp)) (disjoint_left.2 fun p => by
      rintro ⟨v, -, rfl⟩ ⟨w, -, he⟩
      have h1 := φ.symm.injOn (hφ.subset_target (hk.mem_box 1 w))
        (hφ.subset_target (hk.mem_box 0 v)) he
      have h2 := hk.side 0 v
      have h3 := hk.side 1 w
      rw [h1] at h3
      simp only [neckSide, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
      linarith)
  obtain ⟨ρ, hρ, hρC⟩ := hk.exists_ball
  have hopen : IsOpen (⋃ i, (φ.symm ∘ k i) '' ball 0 ρ) := isOpen_iUnion fun i => by
    rw [image_comp]
    refine φ.symm.isOpen_image_of_subset_source (hk.isOpenMap i _ isOpen_ball) ?_
    rintro _ ⟨v, -, rfl⟩
    exact hφ.subset_target (hk.mem_box i v)
  have hroof : neckRoof ⊆ neckBox := fun q hq => neckCore_subset 0
    ⟨(neck_le_neckCut q).trans hq.1.le, by rw [neg_zero]; exact hq.1.ge, hq.2⟩
  have hcol : ∀ i v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p, frameColumn G (φ.symm ∘ k i) 2 v =
        c • (G (φ.symm (k i v))).symm (neckField (K 0) φ (φ.symm (k i v))) :=
    fun i v hv => hk.exists_frameColumn_eq hφ hFφ i hv
  have hU : ∀ p ∈ ⋃ i, (φ.symm ∘ k i) '' ball 0 ρ, ∃ i v, ‖v‖ < 1 ∧ φ.symm (k i v) = p := by
    intro p hp
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hp
    exact ⟨i, v, (mem_ball_zero_iff.1 hv).trans hρ, rfl⟩
  have hCU : φ.symm '' neckRoof ⊆ ⋃ i, (φ.symm ∘ k i) '' ball 0 ρ := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 (hρC hq)
    exact mem_iUnion.2 ⟨i, v, hv, rfl⟩
  have hC0 : ∀ p ∈ φ.symm '' neckRoof, h p = 0 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← sign_eq_zero_iff, hφ.sign_cut q (hroof hq), hq.1, sign_zero]
  have hZ : Disjoint (⋃ i, (φ.symm ∘ k i) '' ball 0 ρ) (sideZeros γ χ (-1)) := by
    refine disjoint_left.2 fun p hp => ?_
    obtain ⟨i, v, -, rfl⟩ := hU p hp
    rintro (⟨j, hj⟩ | ⟨w, hw, he⟩)
    · exact hbγ j 1 ((show γ j 1 = _ from hj) ▸ hbox i v)
    · exact disjoint_left.1 hdisj (hbox i v) ⟨w, mem_closedBall_zero_iff.2
        (norm_le_one_of_mem_startBall (.inr rfl) hw), he⟩
  have hY : ContinuousOn (fun p => (⟨p, neckField (K 0) φ p⟩ : TangentBundle (𝓡 3) M))
      (⋃ i, (φ.symm ∘ k i) '' ball 0 ρ) := by
    refine (continuousOn_neckField hFr).mono fun p hp => ?_
    obtain ⟨i, v, -, rfl⟩ := hU p hp
    have h1 := hφ.subset_target (hk.mem_box i v)
    refine ⟨φ.map_target h1, ?_⟩
    rw [φ.right_inv h1]
    exact right_ne_zero_of_mul (hk.side i v).ne'
  have hv0 : ∀ i v, h (φ.symm (k i v)) = 0 → v 2 = 0 := fun i v h0 => by
    have h1 := (hκ i).2.2.2 v
    rw [Function.comp_apply, h0, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact h1
  have hYh : ∀ p ∈ ⋃ i, (φ.symm ∘ k i) '' ball 0 ρ, h p = 0 →
      0 < inner ℝ ((K 0 p).symm (neckField (K 0) φ p)) (gradVec (K 0) h p) := fun p hp h0 => by
    obtain ⟨i, v, hv, rfl⟩ := hU p hp
    obtain ⟨c, hc, he⟩ := hcol i v hv.le
    have h1 := inner_frameColumn_two_pos hFr hh (hκ i) (hv0 i v h0) (hreg _ h0)
    rw [he, real_inner_smul_left] at h1
    exact (mul_pos_iff_of_pos_left hc).1 h1
  have hne : ∀ p ∈ φ.symm '' neckRoof, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a • (K 0 p).symm (neckField (K 0) φ p) + b • gradVec (K 0) h p ≠
        (-1 : ℝ) • EuclideanSpace.single 0 1 := by
    rintro _ ⟨q, hq, rfl⟩ a b ha hb
    exact hφ.neckField_ne hFφ hh hreg hq ha hb
  have hG : ∀ p ∈ ⋃ i, (φ.symm ∘ k i) '' ball 0 ρ, h p = 0 →
      ∃ c : ℝ, (K 1 p).symm (neckField (K 0) φ p) = c • gradVec (K 1) h p := fun p hp' h0 => by
    obtain ⟨i, v, hv, rfl⟩ := hU p hp'
    obtain ⟨c, hc, he⟩ := hcol i v hv.le
    obtain ⟨-, c', hc'⟩ := frameColumn_of_isFan (hp 1).1 hh (hκ i) hΘ (hx i).1 hr
      (fun v hv hv2 => (hx i).2 v hv (by linarith)) hv (hv0 i v h0)
      (fun j hj => hbγ j 1 (hj ▸ hbox i v)) (gradVec_ne_zero (hreg _ h0))
    refine ⟨c⁻¹ * c', ?_⟩
    rw [he] at hc'
    rw [mul_smul, ← inv_smul_smul₀ hc.ne' ((K 1 (φ.symm (k i v))).symm _)]
    exact congrArg (c⁻¹ • ·) hc'
  obtain ⟨V, hV, hCV, hVU, hpath⟩ := exists_path_along hK hδ hp hh (.inr rfl) hγc hopen
    (hφ.isCompact_image isCompact_neckRoof.isClosed hroof) hCU hC0 hZ hY hYh hne hG
  obtain ⟨s, hs, hsV⟩ := exists_neckCore_subset (φ.symm.isOpen_inter_preimage hV) fun q hq =>
    ⟨hφ.subset_target (hroof hq), hCV (mem_image_of_mem φ.symm hq)⟩
  have hNV : φ.symm '' neckCore s ∩ {p | 0 ≤ -1 * h p} ⊆ V := by
    rintro _ ⟨⟨q, hq, rfl⟩, hqh⟩
    have h1 : 0 ≤ -1 * h (φ.symm q) := hqh
    exact (hsV ⟨hq, (hφ.apply_nonpos_iff (neckCore_subset s hq)).1 (by linarith)⟩).2
  have hnormal : ∀ p ∈ V, h p = 0 → p ∉ φ.symm '' neckCore s →
      ∃ c : ℝ, (K 0 p).symm (neckField (K 0) φ p) = c • gradVec (K 0) h p := fun p hpV h0 hpN => by
    obtain ⟨i, v, -, rfl⟩ := hU p (hVU hpV)
    have h1 : neckCut (k i v) = 0 := by
      rw [← sign_eq_zero_iff, hk.sign_eq, hv0 i v h0, sign_zero]
    refine hφ.exists_neckField_eq hFφ hh hreg (mem_of_superset
      ((hk.isOpenMap i).image_mem_nhds univ_mem) ?_) h1 ?_
    · rintro _ ⟨w, -, rfl⟩
      exact hk.mem_box i w
    · by_contra h2
      exact hpN (mem_image_of_mem _ ⟨(neck_le_neckCut _).trans h1.le, by rw [h1]; linarith,
        not_lt.1 h2⟩)
  obtain ⟨δ', L, hδ', hL, hL0, hLp, hLN, hLV, hLin⟩ := hpath (φ.symm '' neckCore s)
    (hφ.isCompact_image (isClosed_neckCore s) (neckCore_subset s)).isClosed hNV hnormal
  have hGc : ∀ t, IsChartFrame φ (neckCore s) (L t) := fun t q hq v => by
    rw [hLN t _ (mem_image_of_mem φ.symm hq)]
    exact hFφ q (neckCore_subset s hq) v
  have hf : IsChartFan o h γ (fun q => χ (!₂[0, -1 / 2, 0] + q)) Θ (fun i => φ.symm ∘ k i) x r V
      (φ.symm '' neckCore s) (K 1) (L 1) :=
    { isFraming := (hp 1).1
      isFraming' := (hLp 1).1
      isFan := hΘ
      chart := hκ
      pos := hr
      plane := fun i => (hx i).1
      apply_eq := fun i v hv hv2 => (hx i).2 v hv (by linarith)
      base := fun i v j _ hj => hbγ j 1 (hj ▸ hbox i v)
      subset := ⟨ρ, hρ, hVU.trans (iUnion_mono fun i => image_mono ball_subset_closedBall)⟩
      eq_out := fun p h0 hpV => hLV p (by linarith) hpV
      lt_in := fun i v hv hv2 hpV hpN => by
        obtain ⟨c, hc, he⟩ := hcol i v hv.le
        have h0 : h (φ.symm (k i v)) ≤ 0 := by
          have h1 := (hκ i).2.2.2 v
          rwa [← sign_nonpos_iff, ← h1, sign_nonpos_iff] at hv2
        obtain ⟨h1, h2⟩ := hLin (φ.symm (k i v)) hpV (by linarith) hpN
        rw [he, PiLp.smul_apply, smul_eq_mul, mul_left_comm, norm_smul, Real.norm_of_nonneg hc.le]
        refine ⟨mul_lt_mul_of_pos_left h1 hc, fun hv0 => ?_⟩
        obtain ⟨c', hc'⟩ := h2 (apply_eq_zero_of_mem (hκ i) hv0)
        exact ⟨c * c', (congrArg (c • ·) hc').trans (mul_smul ..).symm⟩ }
  have hkn : RunsInNeck φ Θ k x r s :=
    { pos := hr
      plane := hf.plane
      smooth := hk.smooth
      det_pos := hk.det_pos
      sign_eq := hk.sign_eq
      side := hk.side
      mem_box := hk.mem_box
      line := hk.line
      apply_eq := hf.apply_eq
      cover := fun q hq hq0 => by
        obtain ⟨i, v, hv, he⟩ := hU _ (hVU (hsV ⟨hq, hq0⟩).2)
        exact ⟨i, v, mem_ball_zero_iff.2 hv, φ.symm.injOn (hφ.subset_target (hk.mem_box i v))
          (hφ.subset_target (neckCore_subset s hq)) he⟩ }
  have hcγ : ∀ j z, γ j z ∉ φ.symm '' neckCore s := fun j z hz =>
    hbγ j z (image_mono (neckCore_subset s) hz)
  obtain ⟨J, hJ⟩ := exists_isNeckSqueeze hs
  refine ⟨L 1, neckPush φ J ∘ Θ, ⟨min δ' π, lt_min hδ' Real.pi_pos, L, hL, hL0, rfl, fun t =>
    ⟨(hLp t).1, (hLp t).2.attach hφ hs (hGc t) hh hreg hh' hreg' (fun j => hcγ j 1)
      (fun j => eq_zero_of_isFan (by norm_num) hΘ j 1) hd⟩⟩, ?_⟩
  refine hkn.isFan hφ hJ hs hh.continuous (hLp 1).1 (hGc 1) hΘ hcγ (fun v hv hv2 hN => ?_)
    (fun v hv hN => hf.lt_norm_fanVelocity hv hN)
    (fun y hy hN hne => hf.arrivesAt hh hreg hy hN hne) hf.isFanNear hd
  have h1 := hΘ.2.2.2.2.2.1 v (by linarith) hv2
  exact disjoint_left.1 hdisj (image_mono (neckCore_subset s) hN) ⟨_, mem_closedBall_zero_iff.2
    (norm_le_one_of_mem_startBall (.inr rfl) (add_fanInversion_mem_startBall hv2)), h1.symm⟩

end FurtherProofs.KuperbergFramed

end
