/-
Functions of regular sides in the coordinates of a bend.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.SideSteps
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord

/-!
# Side functions in a chart

A regular side which is the negative side of the regular model of a bend in a chart is cut out by a
regular function equal to this model on a compact set of the chart.

## Main results

* `HandleCalculus.Trisect.exists_side_fun`: this function.
-/

noncomputable section

open Set Filter Metric Canon Canon.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {N : ClosedOrientedManifold 3} {U : Set N.carrier}

/-- A regular side given by the regular model in a chart has a regular function equal to the model
on a compact set of the chart. -/
theorem exists_side_fun (hU : IsRegularSide U) {ψ : OpenPartialHomeomorph N.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N.carrier)
    (hUψ : ∀ q ∈ ψ.source, q ∈ U ↔ flat 1 (-1) (ψ q) < 0) {K : Set Space} (hK : IsCompact K)
    (hKt : K ⊆ ψ.target) :
    ∃ k : N.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ q, k q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k q ≠ 0) ∧ {q | k q < 0} = U ∧
      ∀ y ∈ K, k (ψ.symm y) = flat 1 (-1) y := by
  obtain ⟨k₀, hk₀, hreg, rfl⟩ := hU
  set ρ := ψ.transHomeomorph (flatCoord 1 (-1))
  have hρ : ρ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hψ _ (contDiff_flatCoord 1 (-1))
      (contDiff_flatCoord_symm 1 (-1))
  have hρs : ρ.source = ψ.source := by simp [ρ]
  have hρ0 : ∀ q, ρ q 0 = flat 1 (-1) (ψ q) := fun q => flatCoord_apply_zero _
  have hflat : ∀ q ∈ ψ.source, k₀ q < 0 ↔ ρ q 0 < 0 := fun q hq => by rw [hρ0]; exact hUψ q hq
  set G : Space → ℝ := fun z => k₀ (ρ.symm z)
  have hGs : ∀ z ∈ ρ.target, ContDiffAt ℝ ∞ G z := fun z hz =>
    (hk₀.contMDiffAt.comp z ((contMDiffOn_symm_of_mem_maximalAtlas hρ).contMDiffAt
      (ρ.open_target.mem_nhds hz))).contDiffAt
  have hGsign : ∀ z ∈ ρ.target, G z < 0 ↔ z 0 < 0 := fun z hz => by
    have h := hflat _ (hρs ▸ ρ.map_target hz)
    rwa [ρ.right_inv hz] at h
  have hchain : ∀ q ∈ ψ.source, fderiv ℝ G (ρ q) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k₀ q = 0 :=
    fun q hq h0 => by
      have hev : k₀ =ᶠ[𝓝 q] G ∘ ρ := by
        filter_upwards [ρ.open_source.mem_nhds (hρs.symm ▸ hq)] with z hz
        simp [G, ρ.left_inv hz]
      rw [hev.mfderiv_eq, mfderiv_comp q ((hGs _ (ρ.map_source
        (hρs.symm ▸ hq))).differentiableAt (by simp)).mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas hρ (hρs.symm ▸ hq)).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, h0]
      exact ContinuousLinearMap.zero_comp _
  have hline : ∀ (z : Space) (i : Fin 3), HasDerivAt
      (fun t : ℝ => z + t • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) 0 :=
    fun z i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z
  -- on the chart both functions vanish together
  have hzero : ∀ z ∈ ρ.target, G z = 0 ↔ z 0 = 0 := fun z hz => by
    constructor
    · intro h0
      refine le_antisymm ?_ (not_lt.1 fun hl => ((hGsign z hz).2 hl).ne h0)
      by_contra! hpos
      refine hreg (ρ.symm z) h0 (hchain _ (hρs ▸ ρ.map_target hz) ?_)
      rw [ρ.right_inv hz]
      refine IsLocalMin.fderiv_eq_zero ?_
      filter_upwards [ρ.open_target.mem_nhds hz,
        ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.tendsto z).eventually
          (eventually_gt_nhds hpos)] with w hw hw0
      rw [h0]
      exact not_lt.1 fun hl => lt_asymm hw0 ((hGsign w hw).1 hl)
    · intro h0
      refine le_antisymm ?_ (not_lt.1 fun hl => ((hGsign z hz).1 hl).ne h0)
      have hc : Tendsto (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (𝓝[<] (0 : ℝ))
          (𝓝 z) := ((hline z 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            Filter.EventuallyEq.rfl |>.trans (by simp)
      refine le_of_tendsto (x := 𝓝[<] (0 : ℝ)) (((hGs z hz).continuousAt.tendsto).comp hc) ?_
      filter_upwards [hc.eventually (ρ.open_target.mem_nhds hz), self_mem_nhdsWithin]
        with t ht (htn : t < 0)
      exact ((hGsign _ ht).2 (by simp [h0, htn])).le
  have hpos : ∀ z ∈ ρ.target, z 0 = 0 → 0 < fderiv ℝ G z (EuclideanSpace.single 0 1) := by
    intro z hz h0
    have hd := ((hGs z hz).differentiableAt (by simp)).hasFDerivAt
    have hder : ∀ i, HasDerivAt (fun t : ℝ => G (z + t • EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ G z (EuclideanSpace.single i 1)) 0 := fun i =>
      hd.comp_hasDerivAt_of_eq (0 : ℝ) (hline z i) (by simp)
    have htarget : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ),
        z + t • EuclideanSpace.single i (1 : ℝ) ∈ ρ.target := fun i =>
      ((hline z i).continuousAt.preimage_mem_nhds (ρ.open_target.mem_nhds (by simpa using hz)))
    have hside : ∀ i : Fin 3, i ≠ 0 → fderiv ℝ G z (EuclideanSpace.single i 1) = 0 := fun i hi => by
      refine (hder i).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [htarget i] with t ht
      exact (hzero _ ht).2 (by simp [h0, hi.symm])
    refine lt_of_le_of_ne ?_ fun e => ?_
    · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hder 0)).mono_left
        (nhdsWithin_mono (s := Ioi (0 : ℝ)) _ fun t ht => (mem_Ioi.1 ht).ne')) ?_
      filter_upwards [(htarget 0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht (htp : 0 < t)
      have hge : 0 ≤ G (z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
        not_lt.1 fun hl => by
          have := (hGsign _ ht).1 hl
          simp [h0] at this
          linarith
      rw [slope_def_field]
      simp only [zero_smul, add_zero, (hzero z hz).2 h0, sub_zero]
      exact div_nonneg hge htp.le
    · refine hreg (ρ.symm z) ((hzero z hz).2 h0) (hchain _ (hρs ▸ ρ.map_target hz) ?_)
      rw [ρ.right_inv hz]
      ext v
      have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]
      rw [hv, map_sum, Fin.sum_univ_three]
      simp only [map_smul, ← e, hside 1 (by decide), hside 2 (by decide)]
      simp
  -- the patched function
  set K₀ : Set N.carrier := ψ.symm '' K
  have hK₀ : IsCompact K₀ := hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKt)
  have hK₀s : K₀ ⊆ ψ.source := by rintro _ ⟨y, hy, rfl⟩; exact ψ.map_target (hKt hy)
  obtain ⟨K₁, hK₁, hsub, hK₁s⟩ := exists_compact_between hK₀ ψ.open_source hK₀s
  obtain ⟨χ, hχ0, hχ1, hχm⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := K₁)).isClosed_compl hK₀.isClosed
    (disjoint_left.2 fun y hy hy' => hy (hsub hy'))
  set k : N.carrier → ℝ := fun q => k₀ q + χ q * (ρ q 0 - k₀ q) with hkdef
  have hout : ∀ q ∉ ψ.source, ∀ᶠ z in 𝓝 q, k z = k₀ z := fun q hq => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 q
      fun hq' => hq (hK₁s (interior_subset hq'))] with z hz
    simp [hkdef, hz]
  have hval : ∀ q ∈ ψ.source, k q < 0 ↔ k₀ q < 0 := fun q hq => by
    obtain ⟨hm0, hm1⟩ := hχm q
    have hz := hzero (ρ q) (ρ.map_source (hρs.symm ▸ hq))
    simp only [G, ρ.left_inv (hρs.symm ▸ hq)] at hz
    rcases lt_trichotomy (k₀ q) 0 with hn | hn | hn
    · have := (hflat q hq).1 hn
      refine iff_of_true ?_ hn
      simp only [hkdef]
      rcases eq_or_lt_of_le hm1 with h1 | h1
      · rw [h1, one_mul, add_sub_cancel]; exact this
      · nlinarith [mul_nonneg hm0 (neg_nonneg.2 this.le)]
    · simp [hkdef, hn, hz.1 hn]
    · have h2 : 0 < ρ q 0 := lt_of_le_of_ne (not_lt.1 fun h => hn.asymm ((hflat q hq).2 h))
        fun e => hn.ne' (hz.2 e.symm)
      refine iff_of_false (not_lt.2 ?_) hn.asymm
      simp only [hkdef]
      nlinarith [mul_nonneg hm0 h2.le]
  refine ⟨k, ?_, fun q hk0 => ?_, ?_, fun y hy => ?_⟩
  · intro q
    by_cases hq : q ∈ ψ.source
    · exact (hk₀ q).add ((χ.contMDiff q).mul (((EuclideanSpace.proj 0 :
        Space →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas hρ (hρs.symm ▸ hq))).sub (hk₀ q)))
    · exact (hk₀ q).congr_of_eventuallyEq (hout q hq)
  · by_cases hq : q ∈ ψ.source
    swap
    · rw [(show k =ᶠ[𝓝 q] k₀ from hout q hq).mfderiv_eq]
      exact hreg q (by rw [← (hout q hq).self_of_nhds]; exact hk0)
    intro he
    obtain ⟨hm0, hm1⟩ := hχm q
    set z := ρ q
    have hz : z ∈ ρ.target := ρ.map_source (hρs.symm ▸ hq)
    have hzq : ρ.symm z = q := ρ.left_inv (hρs.symm ▸ hq)
    have hk00 : k₀ q = 0 := by
      refine le_antisymm ?_ (not_lt.1 fun hl => ((hval q hq).2 hl).ne hk0)
      by_contra! hgt
      have h2 : 0 ≤ ρ q 0 := not_lt.1 fun h => hgt.asymm ((hflat q hq).2 h)
      simp only [hkdef] at hk0
      rcases eq_or_lt_of_le hm1 with h1 | h1
      · rw [h1, one_mul, add_sub_cancel] at hk0
        exact hgt.ne' (by simpa [G, hzq] using (hzero z hz).2 hk0)
      · nlinarith [mul_nonneg hm0 h2]
    have hz0 : z 0 = 0 := (hzero z hz).1 (by simp [G, hzq, hk00])
    set c : Space → ℝ := fun w => χ (ρ.symm w)
    have hcs : ContDiffAt ℝ ∞ c z :=
      (χ.contMDiff.contMDiffAt.comp z ((contMDiffOn_symm_of_mem_maximalAtlas hρ).contMDiffAt
        (ρ.open_target.mem_nhds hz))).contDiffAt
    have hG := ((hGs z hz).differentiableAt (by simp)).hasFDerivAt
    have hH := hG.add ((hcs.differentiableAt (by simp)).hasFDerivAt.mul
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.sub hG))
    have hev : (fun w => k (ρ.symm w)) =ᶠ[𝓝 z]
        (G + c * (⇑(EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) - G)) := by
      filter_upwards [ρ.open_target.mem_nhds hz] with w hw
      simp [hkdef, G, c, ρ.right_inv hw]
    have hks : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (ρ.symm z) := by
      rw [hzq]
      exact ((hk₀ q).add ((χ.contMDiff q).mul (((EuclideanSpace.proj 0 :
        Space →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas hρ (hρs.symm ▸ hq))).sub (hk₀ q)))).mdifferentiableAt
          (by simp)
    have h1 := mfderiv_comp (g := k) z hks
      (((contMDiffOn_symm_of_mem_maximalAtlas hρ).contMDiffAt
        (ρ.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [hzq, he] at h1
    have h2 := DFunLike.congr_fun (h1.trans (ContinuousLinearMap.zero_comp _))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [mfderiv_eq_fderiv] at h2
    have h3 : fderiv ℝ (fun w => k (ρ.symm w)) z (EuclideanSpace.single 0 1) = 0 := h2
    rw [(hH.congr_of_eventuallyEq hev).fderiv] at h3
    simp [c, hzq, G, hk00, hz0] at h3
    rcases eq_or_lt_of_le hm1 with hh | hh
    · rw [hh] at h3
      simp at h3
    · nlinarith [hpos z hz hz0]
  · ext q
    by_cases hq : q ∈ ψ.source
    · exact hval q hq
    · show k q < 0 ↔ k₀ q < 0
      rw [(hout q hq).self_of_nhds]
  · have h1 := (eventually_nhdsSet_iff_forall.1 hχ1 _ (mem_image_of_mem ψ.symm hy)).self_of_nhds
    show k₀ _ + χ _ * (_ - k₀ _) = _
    rw [h1, one_mul, add_sub_cancel, hρ0, ψ.right_inv (hKt hy)]

end HandleCalculus.Trisect

end
