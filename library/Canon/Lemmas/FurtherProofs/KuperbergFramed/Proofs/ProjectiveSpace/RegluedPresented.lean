/-
The framing of the glued manifold is presented by its two meridians.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedInclusion
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantRotation
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ChartInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanInclusion

/-!
# The glued manifold and its diagram

The fans of the two solid tori of the product of the 2-sphere and the circle are carried to the
manifold which is glued from them by the twist. So its Heegaard diagram presents its framing.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsRegluing.isPresented`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Kuperberg Kuperberg.SphereCircle
open Kuperberg.IsPresentedFraming
open Kuperberg.Integrals.IsFramedValue (IsPresented)
open FurtherProofs.KuperbergHennings

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The chart about the singularity of index two is away from the fibre over `(0, -1, 0)`. -/
theorem indexChart_mem (v : EuclideanSpace ℝ (Fin 3)) : indexChart v ∈ farPart := by
  have hne := isBox_indexLin.ne_zero v
  have h1 : ‖squash v‖ ^ 2 ≤ 3 := norm_squash_sq_le v
  have h2 : |squash v 0| ≤ ‖squash v‖ := PiLp.norm_apply_le (squash v) 0
  have h3 : 0 < (!₂[0, fanH, 0] + indexLin (squash v) : EuclideanSpace ℝ (Fin 3)) 1 := by
    have h4 : -2 ≤ squash v 0 := by nlinarith [abs_le.1 h2, norm_nonneg (squash v)]
    simp [indexLin_apply]
    norm_num [fanH, fanQ]
    linarith
  have h4 : ((indexChart v).1 : EuclideanSpace ℝ (Fin 3)) = _ := coe_direction hne
  show -(19 / 20) < ((indexChart v).1 : EuclideanSpace ℝ (Fin 3)) 1
  rw [h4]
  exact lt_trans (by norm_num) (mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) h3)

/-- The base points of the circles are away from the fibre over `(0, -1, 0)`. -/
theorem circleAt_one_mem {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ^ 2 = 1) : circleAt R ρ 1 ∈ farPart := by
  show -(19 / 20) < ((circleAt R ρ 1).1 : EuclideanSpace ℝ (Fin 3)) 1
  rw [← Circle.exp_zero, circleAt_fst hR hρ]
  simp [circleDir]

/-- A fan depends only on the half of its chart on its own side. -/
theorem isFan_congr {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {B S : Set M} {g : ℕ}
    {γ : Fin g → Circle → M} {σ : ℝ} {e e' Θ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFan F B S γ σ e Θ) (he : ∀ v, 0 ≤ σ * v 2 → e v = e' v) : IsFan F B S γ σ e' Θ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun v hv hv' => (h6 v hv hv').trans (he _ ?_), h7⟩
  have h8 : fanInversion v 2 = (‖v‖ ^ 2)⁻¹ * v 2 := by simp [fanInversion]
  rw [h8, mul_left_comm]
  exact mul_nonneg (by positivity) hv

variable {G f : ℝ → ℝ} {N : BordismB.ClosedOrientedManifold 3}
  {j₁ j₂ : Space → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

theorem height_lowerCircle (i : Fin 1) (z : Circle) : height (lowerCircle i z) = 0 :=
  le_antisymm (isHeegaardDiagram.lower_subset i (mem_range_self z)).1
    (isHeegaardDiagram.lower_subset i (mem_range_self z)).2

theorem height_upperCircle (i : Fin 1) (z : Circle) : height (upperCircle i z) = 0 :=
  le_antisymm (isHeegaardDiagram.upper_subset i (mem_range_self z)).1
    (isHeegaardDiagram.upper_subset i (mem_range_self z)).2

/-- **The framing of the glued manifold is presented by its two meridians.** -/
theorem IsRegluing.isPresented (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G)
    (hf : Continuous f) :
    IsPresented N.orientation F {q | k q ≤ 0} {q | 0 ≤ k q} (fun i => j₁ ∘ lowerCircle i)
      fun i => j₂ ∘ upperCircle i := by
  obtain ⟨J, hJ, hinj, ho, hF, hk, hJ₁, hJ₂⟩ := H.exists_inclusion h
  have hχ := isSurfaceChart_boxChart isBox_indexLin
  have hχ' : IsSurfaceChart orientation height indexChart := hχ
  have hs := isSurfaceChart_comp hJ hinj ho hk indexChart_mem hχ'
  have hlev : ∀ v, (height (indexChart v) ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ height (indexChart v) ↔ 0 ≤ v 2) :=
    fun v => by
    rw [← sign_nonpos_iff, hχ'.2.2.2 v, sign_nonpos_iff, ← sign_nonneg_iff, hχ'.2.2.2 v,
      sign_nonneg_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hc := contMDiff_height.continuous
  refine ⟨fun v => J (indexChart v), hs.1, hs.2.1, hs.2.2.1, fun v => ?_, fun v hv i z => ⟨?_, ?_⟩,
    fun v hv => ?_, ?_, ?_⟩
  · simp only [mem_ofPred_eq, hk _ (indexChart_mem v)]
    exact hlev v
  · intro he
    change J (indexChart v) = j₁ (lowerCircle i z) at he
    have h1 : height (indexChart v) = 0 := by
      rw [← hk _ (indexChart_mem v), he, H.apply_fst _ (by rw [height_lowerCircle]; norm_num),
        height_lowerCircle]
    rw [hJ₁ _ (indexChart_mem v) h1.le] at he
    exact (indexChart_ne_circle hv i z).1 (H.injOn_fst (by simp [h1]) (by simp [height_lowerCircle])
      he)
  · intro he
    change J (indexChart v) = j₂ (upperCircle i z) at he
    have h1 : height (indexChart v) = 0 := by
      rw [← hk _ (indexChart_mem v), he, H.apply_snd _ (by rw [height_upperCircle]; norm_num),
        height_upperCircle]
    rw [hJ₂ _ (indexChart_mem v) h1.ge] at he
    exact (indexChart_ne_circle hv i z).2 (H.injOn_snd (by simp [h1]) (by simp [height_upperCircle])
      he)
  · obtain ⟨c, hc0, hc⟩ := frame_indexChart hv
    refine ⟨c, hc0, (hF _ (indexChart_mem v) _).trans ?_⟩
    have h1 := mfderiv_comp v ((hJ _ (indexChart_mem v)).mdifferentiableAt (by simp))
      (hχ'.1.mdifferentiableAt (by simp))
    refine (congrArg (mfderiv model (𝓡 3) J (indexChart v)) hc).trans ((map_smul _ _ _).trans ?_)
    exact congrArg (c • ·) (DFunLike.congr_fun h1 (modelCombing v)).symm
  · have hΘ := isFan_direct hf (.inl rfl) ⟨by norm_num, le_rfl⟩
      (fun p hp => le_antisymm hp.2 hp.1) (fun i => ?_) isFan_upper
    · refine ⟨j₂ ∘ fan 1 (1 / 8), isFan_congr (hΘ.map_injOn (G := F) (isOpen_lt continuous_const hc)
        H.isLocalDiffeomorphAt_snd H.injOn_snd H.frame_snd (fun y hy => ?_) ?_ (fun y hy => ?_)
        one_ne_zero) fun v hv => ?_⟩
      · exact lt_of_lt_of_le (by norm_num) (show 0 ≤ height y from hy)
      · refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := H.exists_snd q (by linarith [show 0 ≤ k q from hq])
          exact ⟨y, (H.apply_snd y hy).le.trans' hq, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact (H.apply_snd y (by linarith [show 0 ≤ height y from hy])).ge.trans' hy
      · exact iff_of_eq (congrArg (· ≤ 0) (H.apply_snd y hy))
      · refine (hJ₂ _ (indexChart_mem _) ((hlev _).2.2 ?_)).symm
        simpa using hv
    · exact circleAt_one_mem (by norm_num) (by norm_num)
  · have hΘ := isFan_direct (f := fun t => f t + deriv G t)
      (hf.add (h.contDiff.continuous_deriv (by simp))) (.inr rfl) ⟨le_rfl, by norm_num⟩
      (fun p hp => le_antisymm hp.1 hp.2) (fun i => ?_) isFan_lower
    · refine ⟨j₁ ∘ fan (-1) (7 / 64), isFan_congr (hΘ.map_injOn (G := F)
        (isOpen_lt hc continuous_const) H.isLocalDiffeomorphAt_fst H.injOn_fst H.frame_fst
        (fun y hy => ?_) ?_ (fun y hy => ?_) (by norm_num)) fun v hv => ?_⟩
      · exact lt_of_le_of_lt (show height y ≤ 0 from hy) (by norm_num)
      · refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := H.exists_fst q (by linarith [show k q ≤ 0 from hq])
          exact ⟨y, (H.apply_fst y hy).symm.trans_le hq, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact (H.apply_fst y (by linarith [show height y ≤ 0 from hy])).trans_le hy
      · exact iff_of_eq (congrArg (0 ≤ ·) (H.apply_fst y hy))
      · refine (hJ₁ _ (indexChart_mem _) ((hlev _).1.2 ?_)).symm
        simpa using hv
    · exact circleAt_one_mem (by norm_num) (by norm_num)

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
