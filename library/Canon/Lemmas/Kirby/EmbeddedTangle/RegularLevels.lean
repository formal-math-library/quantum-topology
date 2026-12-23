/-
Flat disks are moved to regular levels of a tangle.
-/
import Canon.Lemmas.Hyperbolic.NearBijection
import Canon.Lemmas.Kirby.EmbeddedTangle.Carried
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatDisks
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.Tangle.LevelWords
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Disks at regular levels

Near a flat horizontal disk that it crosses transversally, a tangle consists of strands that rise or
fall.  So the disk may be pushed up or down to a regular level of the tangle.

## Main results

* `Kirby.exists_regularHeights`: intervals contain different regular heights.
* `Kirby.exists_carries_regularLevels`: flat disks are pushed to different regular levels.
-/

open Set Function Filter Metric Topology TangleB StatementNotions Manifold MeasureTheory
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c m : ℕ}

/-- Given intervals contain different heights that are not critical for a tangle. -/
theorem exists_regularHeights (T : TangleB a c) {u v : Fin m → ℝ} (h : ∀ i, u i < v i) :
    ∃ H : Fin m → ℝ, Injective H ∧
      ∀ i, H i ∈ Ioo (u i) (v i) ∧ ∀ j ∈ T.jets, j.1.2.2 = H i → j.2.2.2 ≠ 0 := by
  let g : Fin a ⊕ Fin c → ℝ → ℝ := fun κ t => (T.comp κ t).2.2
  let N : Set ℝ := ⋃ κ, g κ '' {t | deriv (g κ) t = 0}
  have hN : volume N = 0 := measure_iUnion_null fun κ => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ (g κ))
      (fun t _ => ((T.contDiff_comp_height κ).differentiable (by simp) t).hasFDerivAt
        |>.hasFDerivWithinAt) fun t ht => ?_
    have e : fderiv ℝ (g κ) t = 0 := ContinuousLinearMap.ext_ring (by simpa using ht)
    rw [e]
    simp [ContinuousLinearMap.det]
  have hinf : ∀ i, (Ioo (u i) (v i) \ N).Infinite := fun i hfin => by
    have h0 : volume (Ioo (u i) (v i)) = 0 := measure_mono_null
      (subset_sdiff_union _ N) (measure_union_null (hfin.measure_zero _) hN)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith [h i]
  obtain ⟨H, hH, hmem⟩ := Cardinal.exists_injective_forall_mem _ fun i =>
    Cardinal.lift_le.2 ((Cardinal.lt_aleph0_of_finite (Fin m)).le.trans
      (Cardinal.infinite_iff.1 (hinf i).to_subtype))
  refine ⟨H, hH, fun i => ⟨(hmem i).1, fun j hj hz h0 => (hmem i).2 ?_⟩⟩
  obtain ⟨κ, t, -, rfl⟩ := T.mem_jets_iff_comp.1 hj
  exact mem_iUnion.2 ⟨κ, t, (T.deriv_comp_height κ t).trans h0, hz⟩

/-- A supported family in other linear coordinates. -/
theorem isSupportedFamily_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {O : Set E} {Θ : ℝ → E → E}
    (h : IsSupportedFamily O Θ) : IsSupportedFamily (e '' O) fun t x => e (Θ t (e.symm x)) := by
  obtain ⟨h₁, h₂, ⟨Θ', h₃, h₄⟩, C, hC, hCO, h₅⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × F => (p.1, e.symm p.2) :=
    contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  refine ⟨e.contDiff.comp (h₁.comp hs), fun x => by simp [h₂], ⟨fun t x => e (Θ' t (e.symm x)),
    e.contDiff.comp (h₃.comp hs), fun t x => by simp [h₄]⟩, e '' C, hC.image e.continuous,
    image_mono hCO, fun t x hx => ?_⟩
  simp only
  rw [h₅ t _ fun h => hx ⟨_, h, e.apply_symm_apply x⟩, e.apply_symm_apply]

/-- The vertical part of the differential of a map that changes the heights, near a point, by a
function of the height. -/
theorem fderiv_height {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} {x : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hφ : DifferentiableAt ℝ φ x.2.2)
    (h : ∀ᶠ y in 𝓝 x, (f y).2.2 = φ y.2.2) (v : ℝ × ℝ × ℝ) :
    (fderiv ℝ f x v).2.2 = fderiv ℝ φ x.2.2 v.2.2 := by
  have h1 := hf.hasFDerivAt.snd.snd
  have h2 := hφ.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq h)) v

/-- **Disks at regular levels.**  Flat horizontal disks, which a tangle crosses transversally, are
pushed up or down to different regular levels of the tangle. -/
theorem exists_carries_regularLevels {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (hΔ : AreSpanningDisks T Δ) {p : Fin m → ℝ × ℂ} {ε : Fin m → ℝ} (hε : ∀ i, 0 < ε i)
    (hflat : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1,
      Δ i w = RibbonGraphB.discCoords ((p i).1, (p i).2 + ε i • w)) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T₁ : TangleB a c) (H : Fin m → ℝ), Carries Θ T T₁ ∧
      Injective H ∧ (∀ i, ∀ w ∈ closedBall (0 : ℂ) 1,
        Θ 1 (Δ i w) = RibbonGraphB.discCoords (H i, (p i).2 + ε i • w)) ∧
      ∀ i, ∀ j ∈ T₁.jets, j.1.2.2 = H i → j.2.2.2 ≠ 0 := by
  let e := RibbonGraphB.discCoords
  have hw0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨U, hU, hUd⟩ := exists_isOpen_disjoint (K := fun i => Δ i '' closedBall 0 1)
    (isOpen_openBox T.width T.height)
    (fun i => ((isCompact_closedBall (0 : ℂ) 1).image (hΔ.1 i).continuous).isClosed)
    (fun i => ⟨_, mem_image_of_mem _ hw0⟩)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
      exact hij (hΔ.2.1 i j w hw w' hw' h.symm).1))
    (fun i => image_subset_iff.2 fun w hw => (hΔ.2.2.1 i w hw).2)
  -- the points of the tangle that are kept away from the disk
  let B : Fin m → Set (ℝ × ℝ × ℝ) := fun i =>
    Prod.fst '' (T.jets ∩ {j | j.2.2.2 = 0 ∨ ε i ≤ dist (e.symm j.1).2 (p i).2})
  have hB : ∀ i, IsClosed (B i) := fun i => by
    refine (((isCompact_jets T).inter_right ?_).image continuous_fst).isClosed
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_le continuous_const ((continuous_snd.comp (e.symm.continuous.comp
        continuous_fst)).dist continuous_const))
  have hBΔ : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, Δ i w ∉ B i := by
    rintro i w hw ⟨j, ⟨hj, hj'⟩, hjw⟩
    obtain ⟨hw1, hv⟩ := hΔ.2.2.2 i w hw j.2 (by
      rw [← hjw]
      exact T.jets_subset_orientedCarrier hj)
    rcases hj' with h0 | h0
    · have hd : HasFDerivAt (Δ i) ((e : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ).comp
          ((0 : ℂ →L[ℝ] ℝ).prod (ε i • ContinuousLinearMap.id ℝ ℂ))) w :=
        (e.hasFDerivAt.comp w ((hasFDerivAt_const (p i).1 w).prodMk
          (((hasFDerivAt_id w).const_smul (ε i)).const_add (p i).2))).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw1)) fun w' hw' =>
            hflat i w' (ball_subset_closedBall hw'))
      refine hv ⟨(ε i)⁻¹ • (e.symm j.2).2, ?_⟩
      rw [hd.fderiv]
      exact (congrArg e (Prod.ext h0.symm (smul_inv_smul₀ (hε i).ne' (e.symm j.2).2))).trans
        (e.apply_symm_apply j.2)
    · rw [hjw, hflat i w hw, e.symm_apply_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hε i).le] at h0
      nlinarith [hε i]
  have htube : ∀ i, ∃ (r : ℝ) (u : Set ℂ), 0 < r ∧ IsOpen u ∧ closedBall (p i).2 (ε i) ⊆ u ∧
      ball (p i).1 r ×ˢ u ⊆ e ⁻¹' (U i \ B i) := fun i => by
    obtain ⟨v, u, hv, hu, hpv, hΔu, hvu⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (p i).1)) (isCompact_closedBall (p i).2 (ε i))
      (((hU i).1.sdiff (hB i)).preimage e.continuous) (by
        rintro ⟨z, q⟩ ⟨rfl, hq⟩
        have hw : (ε i)⁻¹ • (q - (p i).2) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_iff_norm] at hq
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hε i).le]
          exact (inv_mul_le_one₀ (hε i)).2 hq
        have h := hflat i _ hw
        rw [smul_inv_smul₀ (hε i).ne', add_sub_cancel] at h
        rw [mem_preimage, ← h]
        exact ⟨(hU i).2.1 (mem_image_of_mem _ hw), hBΔ i _ hw⟩)
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv _ (singleton_subset_iff.1 hpv)
    exact ⟨r, u, hr, hu, hΔu, (prod_mono hrv subset_rfl).trans hvu⟩
  choose r u hr hu hΔu hru using htube
  obtain ⟨H, hH, hHr⟩ := exists_regularHeights T (u := fun i => (p i).1 - r i)
    (v := fun i => (p i).1 + r i) fun i => by linarith [hr i]
  -- the pushes
  choose Φ hΦ hΦH using fun i => exists_isSupportedFamily_apply_eq (U := ball (p i).1 (r i))
    isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self (hr i))
    (by rw [Real.ball_eq_Ioo]; exact (hHr i).1)
  choose β hβ _ hβ1 C hC hCu hβ0 using fun i =>
    exists_contDiff_eq_one_near (isCompact_closedBall (p i).2 (ε i)) (hu i) (hΔu i)
  have hO := fun i => isSupportedFamily_conj e ((hΦ i).fibre_fst (hβ i) (hC i) (hCu i) (hβ0 i))
  have hOU : ∀ i, e '' (ball (p i).1 (r i) ×ˢ u i) ⊆ U i \ B i := fun i =>
    image_subset_iff.2 (hru i)
  obtain ⟨Θ, hΘ, hΘO⟩ := exists_supportedFamily_iUnion (fun i j hij =>
    (hUd hij).mono ((hOU i).trans sdiff_subset) ((hOU j).trans sdiff_subset)) hO
  obtain ⟨T₁, hT₁⟩ := exists_carries (T := T) (hΘ.mono (iUnion_subset fun i =>
    ((hOU i).trans sdiff_subset).trans (hU i).2.2))
  have hΘe : ∀ i, ∀ q ∈ ball (p i).1 (r i) ×ˢ u i, Θ 1 (e q) = e (Φ i (β i q.2) q.1, q.2) :=
    fun i q hq => by rw [hΘO i 1 _ (mem_image_of_mem e hq), e.symm_apply_apply, one_mul]
  refine ⟨Θ, T₁, H, hT₁, hH, fun i w hw => ?_, fun i j hj hz h0 => ?_⟩
  · have hw' : (p i).2 + ε i • w ∈ closedBall (p i).2 (ε i) := by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hε i).le]
      exact mul_le_of_le_one_right (hε i).le hw
    rw [hflat i w hw, hΘe i ((p i).1, (p i).2 + ε i • w) ⟨mem_ball_self (hr i), hΔu i hw'⟩,
      (hβ1 i).self_of_nhdsSet _ hw', hΦH]
  · obtain ⟨q, hq, rfl⟩ := hT₁.mem_jets_iff.1 hj
    have hdiff := (hΘ.contDiff 1).differentiable (by simp) q.1
    by_cases hk : ∃ k, q.1 ∈ e '' (ball (p k).1 (r k) ×ˢ u k)
    · obtain ⟨k, x, hx, hxq⟩ := hk
      have hqB : q.1 ∉ B k := hxq ▸ (hru k hx).2
      obtain rfl : x = e.symm q.1 := by rw [← hxq, e.symm_apply_apply]
      have hev : ∀ᶠ y in 𝓝 q.1, (Θ 1 y).2.2 = Φ k 1 y.2.2 := by
        have hball : (e.symm q.1).2 ∈ closedBall (p k).2 (ε k) := by
          by_contra hn
          exact hqB ⟨q, ⟨hq, Or.inr (not_le.1 hn).le⟩, rfl⟩
        filter_upwards [e.symm.continuous.continuousAt.eventually
            ((isOpen_ball.prod (hu k)).mem_nhds hx),
          (continuous_snd.comp e.symm.continuous).continuousAt.eventually
            ((hβ1 k).filter_mono (nhds_le_nhdsSet hball))] with y hy hy1
        have h := hΘe k _ hy
        rw [e.apply_symm_apply, show β k (e.symm y).2 = 1 from hy1] at h
        rw [h]
        rfl
      rw [fderiv_height hdiff (((hΦ k).contDiff 1).differentiable (by simp) _) hev] at h0
      exact hqB ⟨q, ⟨hq, Or.inl (((hΦ k).bijective_fderiv 1 _).1 (h0.trans (map_zero _).symm))⟩,
        rfl⟩
    · obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΘ
      have hqC : q.1 ∉ C := fun h => hk (mem_iUnion.1 (hCO h))
      have hev : ∀ᶠ y in 𝓝 q.1, Θ 1 y = y :=
        eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hqC) fun y hy => hid 1 y hy
      have hd : fderiv ℝ (Θ 1) q.1 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
        (EventuallyEq.fderiv_eq (f := fun y => y) hev).trans fderiv_fun_id
      rw [hev.self_of_nhds] at hz
      rw [hd] at h0
      exact (hHr i).2 q hq hz h0

end Kirby

end
