/-
When the map of the layer sheets is the sheet of a layer.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerFilled
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerMap

/-!
# Layer sheets from the map

For a tight pair the map of the layer sheets is a layer sheet if off the crossings its fibre is the
first sheet, away from the levels of the crossings, and if the components of the fibre are necks.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isLayerSheet_of`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v U : N → ℝ} {V : Set N} {w : ℝ} {c : ℝ → ℝ} {x : N}

/-- Where the first sheet is one and `c` is flat, the imaginary part of the map moves as that of the
sheet. -/
theorem exists_mfderiv_im_layerMap (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hc : ContDiff ℝ ∞ c) (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U)
    (hx : φ x = 1) (hcx : deriv c (U x) = 0) (h1 : layerMap w c φ U x = 1) :
    ∃ A > (0 : ℝ), ∀ u : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (layerMap w c φ U y).im) x u) =
        A * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x u) := by
  have h0 : |turn (φ x)| < w := by simpa [hx, Canon.turn] using hw
  refine ⟨_, deriv_riseWindow_pos hw hw4 h0, fun u => ?_⟩
  set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  have hd := ((hφ x).mdifferentiableAt (by simp)).hasMFDerivAt
  have ht : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x ((2 * π)⁻¹ • I) := by
    refine ((hx ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x hd).congr_mfderiv ?_
    rw [show I = _ from ((Complex.imCLM.hasFDerivAt (x := φ x)).hasMFDerivAt.comp x hd).mfderiv]
    rfl
  refine (mfderiv_im_layerMap hw hw4 hφ hc hU (by rw [hx, norm_one]) h0 h1 u).trans ?_
  rw [hcx, zero_mul, sub_zero, ht.mfderiv]
  show 2 * π * (deriv (riseWindow w) (turn (φ x)) * ((2 * π)⁻¹ * I u)) = _
  field_simp
  rfl

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ}
  {ζ η : ℝ} {φ₀ ψ₀ : N → ℂ}

/-- Outside the levels of the crossings the first sheet is off the filled bands. -/
theorem IsTightPair.notMem_filledBand (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hx : φ x = 1) (hv : v x < 0 ∨ k + l < v x) : x ∉ P.filledBand δ := by
  intro hxb
  have hb := h.isCountPair.left.isBanded
  have hδ := hb.pos
  obtain ⟨y, hy, t, ht, rfl⟩ := exists_of_mem_filledBand hb.chart hδ.le hxb
  have hys := P.filled_subset hy
  have hE := hb.chart.mem_edge hys ht
  have ho := h.isCountPair.isSideChoice.eq_zero_or_one hys.1 (by rw [hys.2, abs_zero]; exact hδ.le)
  have hoy : o (e (y, t)) = o y :=
    sideChoice_apply_band hδ.le hb.chart h.isCountPair.isSideChoice hys
      (mem_connectedComponentIn hys) ht
  have hζ := h.turn_mem
  have hη := h.shift_mem
  rw [h.isTurnedEdge.lift _ hE, hoy, hb.chart.sign y hys t ht] at hv
  have hc : bandClimb δ (o y) t = 0 ∨ bandClimb δ (o y) t = 1 := by
    refine hv.imp (fun hv => ?_) fun hv => ?_
    · exact bandClimb_eq_zero_of_edgeLift_neg hδ ⟨hζ.1.le, by linarith [hζ.2]⟩ hη.1.le
        h.isCountPair.right_pos ho hv
    · exact bandClimb_eq_one_of_lt_edgeLift hδ ⟨hζ.1.le, by linarith [hζ.2]⟩ hη.2.le
        h.isCountPair.right_pos ho hv
  rw [h.isTurnedEdge.left hE, h.isCountPair.band_left y hys t ht] at hx
  refine h.isCountPair.left.isSheet.ne_one_of_filled y hy ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, k * (bandClimb δ (o y) t - o y) = m := by
    rcases hc with hc | hc <;> rcases ho with ho | ho <;> rw [hc, ho]
    exacts [⟨0, by simp⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by simp⟩, ⟨0, by simp⟩]
  rwa [hm, Circle.exp_eq_one.2 ⟨m, by ring⟩, Circle.coe_one, mul_one] at hx

/-- **The sheet of a layer.**  The map is a layer sheet if off the crossings its fibre is the first
sheet, away from the levels of the crossings, and if the components are necks. -/
theorem IsTightPair.exists_isLayerSheet_of
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀, ∀ U W : N → ℝ, U = levelFun w v φ ψ →
      W = (fun x => levelClip (k + l) (U x)) →
      (∀ x, P.IsParallelToFilled (levelMap W) x → x ∈ P.filledBand δ) →
      ∀ (i : ℤ) (c : ℝ → ℝ), ContDiff ℝ ∞ c →
      (∀ x ∈ layer P W i, layerMap w c φ U x = 1 → x ∉ P.crossBox φ ψ w →
        φ x = 1 ∧ deriv c (U x) = 0 ∧ |W x - i| ≠ 1 / 2 ∧ (v x < 0 ∨ k + l < v x)) →
      (∀ x ∈ layer P W i, layerMap w c φ U x = 1 →
        let C := connectedComponentIn {y ∈ layer P W i | layerMap w c φ U y = 1} x
        (∃ y ∈ C, P.height y = 0 ∨ |W y - i| = 1 / 2) ∧
          (HasEulerChar C 0 ∧ Disjoint C (layerSutures P W i) ∨
            HasEulerChar C 1 ∧ (C ∩ layerSutures P W i).ncard = 2)) →
      ∃ (σ : N → ℂ) (θ : N → ℝ), ContinuousOn θ P.side ∧
        (∀ x ∈ P.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧ IsLayerSheet P W i σ := by
  obtain ⟨w₁, hw₁, hfill⟩ := h.exists_turn_of_filledBand
  obtain ⟨w₂, hw₂, hw₂4, hreg⟩ := h.exists_forall_transverse
  refine ⟨min w₁ w₂, lt_min hw₁ hw₂, (min_le_right _ _).trans hw₂4, ?_⟩
  rintro w ⟨hw, hlt⟩ U W hUeq hW hpar i c hc hout hneck
  simp only [lt_min_iff] at hlt
  have hw4 : w ≤ 1 / 4 := hlt.2.le.trans hw₂4
  have hE := contDiff_periodicTurn (periodic_stairOff w) ((contDiff_stair hw hw4).sub contDiff_id)
  have hφ := h.isLiftedPair.isSheet_left
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hUeq ▸ h.isLiftedPair.contMDiff_levelFun hw hw4
  have hσ := contMDiff_layerMap hw hw4 hφ.contMDiff hc hU
  have ht := hreg w ⟨hw, hlt.2⟩ c hc W _ (hUeq ▸ hW) rfl
  rw [← hUeq] at ht
  have hd {x : N} (hx : x ∈ layer P W i) (h1 : layerMap w c φ U x = 1)
      (hxb : x ∉ P.crossBox φ ψ w) := exists_mfderiv_im_layerMap hw hw4 hφ.contMDiff hc hU
        (hout x hx h1 hxb).1 (hout x hx h1 hxb).2.1 h1
  have hhd (x) := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hφd (x) := ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) x).mdifferentiableAt
    (n := ∞) (by simp)
  have hσd (x) := ((Complex.imCLM.contDiff.contMDiff.comp hσ) x).mdifferentiableAt
    (n := ∞) (by simp)
  refine ⟨layerMap w c φ U, fun x => 2 * π * (periodicTurn (stairOff w) (φ x) - c (U x)),
    (continuous_const.mul ((hE.continuous.comp hφ.contMDiff.continuous).sub
      (hc.continuous.comp hU.continuous))).continuousOn, fun x hx => rfl, hσ,
    fun x hx => by rw [norm_layerMap, hφ.norm_eq_one x hx], fun x hx h1 => ?_, fun x hx h1 h0 => ?_,
    fun x hx h1 h0 hs => ?_, fun x hx h1 hi => ?_, fun x hx h1 hi h0 => ?_, fun x hx h1 => ?_,
    hneck⟩ <;> by_cases hxb : x ∈ P.crossBox φ ψ w
  · exact (ht x hxb h1).1
  · obtain ⟨A, hA, hAd⟩ := hd hx h1 hxb
    refine fun h0 => hφ.regular x hx.1 (hout x hx h1 hxb).1 (ContinuousLinearMap.ext fun u => ?_)
    have h2 := hAd u
    rw [h0] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hA.ne'
  · exact ((ht x hxb h1).2.1 h0).2
  · obtain ⟨A, hA, hAd⟩ := hd hx h1 hxb
    rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := hφ.transverse x h0 (hout x hx h1 hxb).1 (a, b / A)
    have hu' := (mfderiv_pair_apply (hhd x) (hφd x) u).symm.trans hu
    have e1 := congrArg Prod.fst hu'
    have e2 := (hAd u).trans (congrArg (fun p : ℝ × ℝ => A * p.2) hu')
    exact ⟨u, (mfderiv_pair_apply (hhd x) (hσd x) u).trans
      (Prod.ext e1 (e2.trans (mul_div_cancel₀ b hA.ne')))⟩
  · exact absurd hs ((ht x hxb h1).2.1 h0).1
  · obtain ⟨A, hA, hAd⟩ := hd hx h1 hxb
    rintro ⟨a, s, b⟩
    obtain ⟨u, hu⟩ := hφ.transverse_sutures x h0 hs (hout x hx h1 hxb).1 (a, s, b / A)
    have hsd := (P.contMDiff_sign x).mdifferentiableAt (n := ∞) (by simp)
    have hu' := (mfderiv_pair_apply (hhd x) (hsd.prodMk_space (hφd x)) u).symm.trans hu
    have hu'' := (mfderiv_pair_apply hsd (hφd x) u).symm.trans (congrArg Prod.snd hu')
    have e1 := congrArg Prod.fst hu'
    have e2 := congrArg Prod.fst hu''
    have e3 := (hAd u).trans (congrArg (fun p : ℝ × ℝ => A * p.2) hu'')
    exact ⟨u, (mfderiv_pair_apply (hhd x) (hsd.prodMk_space (hσd x)) u).trans (Prod.ext e1
      ((mfderiv_pair_apply hsd (hσd x) u).trans
        (Prod.ext e2 (e3.trans (mul_div_cancel₀ b hA.ne')))))⟩
  · exact ((ht x hxb h1).2.2 i hi).1
  · exact absurd hi (hout x hx h1 hxb).2.2.1
  · exact ((ht x hxb h1).2.2 i hi).2 h0
  · exact absurd hi (hout x hx h1 hxb).2.2.1
  · exact ⟨fun hf => ((ht x hxb h1).2.1 (P.filled_subset hf).1).1 (P.filled_subset hf).2,
      fun hx' => hfill w ⟨hw, hlt.1⟩ x (hpar x hx') hxb.2.1 hxb.2.2⟩
  · obtain ⟨h2, -, -, h3⟩ := hout x hx h1 hxb
    exact ⟨fun hf => hφ.ne_one_of_filled x hf h2,
      fun hx' => h.notMem_filledBand h2 h3 (hpar x hx')⟩

end FurtherTheorems.ZeroSurgery

end
