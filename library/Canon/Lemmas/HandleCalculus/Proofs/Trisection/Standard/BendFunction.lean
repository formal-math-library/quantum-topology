/-
A bend of the half space in a ball is the negative side of a function linear outside it.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.HandleCalculus.Trisection.CornerForms
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# The function of a bend

A bend of the half space `x₂ < 0` whose chart has its ball inside the unit ball is the negative side
of a function with regular zero level which is the last coordinate outside the unit ball.

## Main results

* `HandleCalculus.exists_bendFunction`.
-/

open Set Function Filter Topology Metric Canon Canon.BirthModel
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A blend lies between its ends. -/
theorem blend_mem {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t * (b - a) ∈ Icc (min a b) (max a b) := by
  obtain ⟨h0, h1⟩ := ht
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-- **The function of a bend.** -/
theorem exists_bendFunction {V : Set E3} {χ : OpenPartialHomeomorph E3 E3}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hball : closedBall 0 128 ⊆ χ.target)
    (hsmall : χ.symm '' closedBall 0 128 ⊆ ball 0 1)
    (hin : ∀ p ∈ χ.source, (p ∈ {q : E3 | q 2 < 0} ↔ flat 1 (-1) (χ p) < 0) ∧
      (p ∈ V ↔ height 1 (-1) 0 (χ p) < 0))
    (hout : ∀ p ∉ χ.source, p ∈ V ↔ p ∈ {q : E3 | q 2 < 0}) :
    ∃ G : E3 → ℝ, ContDiff ℝ ∞ G ∧ (∀ q, 1 ≤ ‖q‖ → G q = q 2) ∧
      (∀ q, G q = 0 → fderiv ℝ G q ≠ 0) ∧ {q | G q < 0} = V := by
  set K : Set E3 := χ.symm '' closedBall 0 128
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 128).image_of_continuousOn (χ.continuousOn_symm.mono hball)
  have hKO : K ⊆ χ.source ∩ ball 0 1 :=
    fun p hp => ⟨by obtain ⟨y, hy, rfl⟩ := hp; exact χ.map_target (hball hy), hsmall hp⟩
  obtain ⟨η, hη, hηI, hηK, hηF⟩ := exists_contDiff_cutoff hKc
    (χ.open_source.inter isOpen_ball).isClosed_compl (disjoint_compl_right_iff_subset.2 hKO)
  have hηs : tsupport η ⊆ χ.source ∩ ball 0 1 := fun p hp => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 hηF p h) hp
  set F : E3 → ℝ := fun p => height 1 (-1) 0 (χ p)
  have hFs : ∀ L : E3 → ℝ, ContDiff ℝ ∞ L → ∀ p ∈ χ.source, ContDiffAt ℝ ∞ (fun z => L (χ z)) p :=
    fun L hL p hp => hL.contDiffAt.comp p (contMDiffAt_iff_contDiffAt.1
      ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds hp)))
  set G : E3 → ℝ := fun p => p 2 + η p * (F p - p 2)
  have hp2 : ContDiff ℝ ∞ fun p : E3 => p 2 := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff
  have hη0 : ∀ p, p ∉ tsupport η → η p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport η
    · exact hp2.contDiffAt.add (hη.contDiffAt.mul
        ((hFs _ (contDiff_height 1 (-1) 0) p (hηs hp).1).sub hp2.contDiffAt))
    · refine hp2.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hp] with z hz
      simp [G, hη0 z hz]
  -- off the core the model with a birth is the one without
  have hflat : ∀ p ∈ χ.source, p ∉ χ.symm '' closedBall 0 100 →
      height 1 (-1) 0 (χ p) = flat 1 (-1) (χ p) := fun p hp hpK => by
    refine height_zero_eq_flat _ _ ?_
    by_contra! h
    exact hpK ⟨χ p, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (χ p)]), χ.left_inv hp⟩
  have hK₀ : χ.symm '' closedBall 0 100 ⊆ K :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have hflat0 : ∀ p ∈ χ.source, (flat 1 (-1) (χ p) = 0 ↔ p 2 = 0) := fun p hp => by
    rw [← Bridge.Stable.mem_frontier_iff_flat hχ (fun z hz => (hin z hz).1) hp]
    have he : frontier {q : E3 | q 2 < 0} = {q : E3 | q 2 = 0} := by
      have := ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).isOpenMap fun t =>
        ⟨t • EuclideanSpace.single 2 1, by simp⟩).preimage_frontier_eq_frontier_preimage
        (ContinuousLinearMap.continuous _) (Iio 0)
      rw [frontier_Iio] at this
      exact this.symm
    rw [he]
    rfl
  refine ⟨G, hGs, fun q hq => ?_, fun q hq => ?_, Set.ext fun q => ?_⟩
  · have : q ∉ tsupport η := fun h => not_lt.2 hq (mem_ball_zero_iff.1 (hηs h).2)
    simp [G, hη0 q this]
  · by_cases hqK : q ∈ K
    · have hev : G =ᶠ[𝓝 q] fun z => height 1 (-1) 0 (χ z) := by
        filter_upwards [eventually_nhdsSet_iff_forall.1 hηK q hqK] with z hz
        simp only [G, F, hz]
        ring
      rw [hev.fderiv_eq]
      have hh0 : height 1 (-1) 0 (χ q) = 0 := hev.self_of_nhds.symm.trans hq
      have hχd : DifferentiableAt ℝ χ q :=
        (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_source.mem_nhds (hKO hqK).1))).differentiableAt (by simp)
      have hχi : DifferentiableAt ℝ χ.symm (χ q) :=
        (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source (hKO hqK).1)))).differentiableAt (by simp)
      intro h0
      refine Bridge.Stable.fderiv_height_ne_zero hh0 (ContinuousLinearMap.ext fun v => ?_)
      have hhd := ((contDiff_height 1 (-1) 0).differentiable (by simp) (χ q)).hasFDerivAt
      have h1 := (hhd.comp q hχd.hasFDerivAt).fderiv
      rw [show (height 1 (-1) 0) ∘ ⇑χ = fun z => height 1 (-1) 0 (χ z) from rfl, h0] at h1
      have hid : (fderiv ℝ χ q).comp (fderiv ℝ χ.symm (χ q)) = ContinuousLinearMap.id ℝ E3 := by
        refine HasFDerivAt.unique (f := χ ∘ χ.symm) (x := χ q) ?_
          ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
        · exact HasFDerivAt.comp (χ q) (by rw [χ.left_inv (hKO hqK).1]; exact hχd.hasFDerivAt)
            hχi.hasFDerivAt
        · filter_upwards [χ.open_target.mem_nhds (χ.map_source (hKO hqK).1)] with z hz
          exact χ.right_inv hz
      have h2 := congrArg (fun A : E3 →L[ℝ] ℝ => A.comp (fderiv ℝ χ.symm (χ q))) h1
      simp only [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_id] at h2
      exact DFunLike.congr_fun h2.symm v
    -- off the core both functions rise across the plane
    have hq2 : q 2 = 0 := by
      by_cases hs : q ∈ χ.source
      · have hF : F q = flat 1 (-1) (χ q) := hflat q hs fun h => hqK (hK₀ h)
        have hneg : flat 1 (-1) (χ q) < 0 ↔ q 2 < 0 := (hin q hs).1.symm
        simp only [G, hF] at hq
        obtain ⟨h1, h2⟩ := blend_mem (a := q 2) (b := flat 1 (-1) (χ q)) (hηI q)
        rcases lt_trichotomy (q 2) 0 with h | h | h
        · linarith [max_lt h (hneg.2 h)]
        · exact h
        · have h3 : 0 < flat 1 (-1) (χ q) :=
            (not_lt.1 fun hh => h.not_gt (hneg.1 hh)).lt_of_ne fun e =>
              h.ne' ((hflat0 q hs).1 e.symm)
          linarith [lt_min h h3]
      · have : q ∉ tsupport η := fun h => hs (hηs h).1
        simpa [G, hη0 q this] using hq
    intro h0
    by_cases hqs : q ∈ tsupport η
    swap
    · have hev : G =ᶠ[𝓝 q] fun z => z 2 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hqs] with z hz
        simp [G, hη0 z hz]
      rw [hev.fderiv_eq] at h0
      have := DFunLike.congr_fun h0 (EuclideanSpace.single 2 1)
      rw [show (fun z : E3 => z 2) = (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv] at this
      simp at this
    have hs := (hηs hqs).1
    set L : E3 → ℝ := fun z => flat 1 (-1) (χ z)
    have hev : G =ᶠ[𝓝 q] fun z => z 2 + η z * (L z - z 2) := by
      filter_upwards [χ.open_source.mem_nhds hs,
        (hKc.isClosed.isOpen_compl).mem_nhds hqK] with z hz hzK
      simp only [G, F, L, hflat z hz fun h => hzK (hK₀ h)]
    have hL0 : L q = 0 := (hflat0 q hs).2 hq2
    have hLd : DifferentiableAt ℝ L q :=
      (hFs _ (contDiff_flat 1 (-1)) q hs).differentiableAt (by simp)
    set e₂ : E3 := EuclideanSpace.single 2 1
    have hLpos : 0 ≤ fderiv ℝ L q e₂ := by
      refine nonneg_of_eventually_nonneg_line hLd hL0 ?_
      filter_upwards [nhdsWithin_le_nhds (((show Continuous fun t : ℝ => q + t • e₂ by
        fun_prop).tendsto' 0 q (by simp)).eventually (χ.open_source.mem_nhds hs)),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      refine not_lt.1 fun hneg => ?_
      have := (hin (q + t • e₂) ht).1.2 hneg
      simp [e₂, hq2] at this
      linarith
    have hd : HasFDerivAt (fun z : E3 => z 2 + η z * (L z - z 2))
        ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) + (η q • (fderiv ℝ L q - EuclideanSpace.proj 2) +
          (L q - q 2) • fderiv ℝ η q)) q :=
      (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt.add
        (((hη.differentiable (by simp) q).hasFDerivAt).fun_mul
          (hLd.hasFDerivAt.sub (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt))
    rw [hev.fderiv_eq, hd.fderiv] at h0
    have hv := DFunLike.congr_fun h0 e₂
    simp [hL0, hq2, e₂] at hv
    rcases hLpos.eq_or_lt with he | hpos
    swap
    · obtain ⟨h1, h2⟩ := hηI q
      rcases h1.eq_or_lt with e | e
      · rw [← e] at hv
        simp at hv
      · nlinarith [mul_pos e hpos]
    -- the derivative of `L` is not zero
    have hL : fderiv ℝ L q = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hw : ∀ w : E3, w 2 = 0 → fderiv ℝ L q w = 0 := fun w hw => by
        refine (hLd.hasFDerivAt.hasLineDerivAt w).unique ((hasDerivAt_const (0 : ℝ)
          (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [((show Continuous fun t : ℝ => q + t • w by fun_prop).tendsto' 0 q
          (by simp)).eventually (χ.open_source.mem_nhds hs)] with t ht
        exact (hflat0 (q + t • w) ht).2 (by simp [hq2, hw])
      have e : v = (v - v 2 • e₂) + v 2 • e₂ := (sub_add_cancel _ _).symm
      rw [e, map_add, hw _ (by simp [e₂]), map_smul, ← he]
      simp
    have hreg : fderiv ℝ (flat 1 (-1)) (χ q) = 0 := by
      have hχi : DifferentiableAt ℝ χ.symm (χ q) :=
        (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source hs)))).differentiableAt (by simp)
      have hev' : flat 1 (-1) =ᶠ[𝓝 (χ q)] L ∘ χ.symm := by
        filter_upwards [χ.open_target.mem_nhds (χ.map_source hs)] with z hz
        simp [L, χ.right_inv hz]
      rw [hev'.fderiv_eq, fderiv_comp (χ q) (by rw [χ.left_inv hs]; exact hLd) hχi,
        χ.left_inv hs, hL, ContinuousLinearMap.zero_comp]
    exact Bridge.Stable.fderiv_flat_ne_zero (χ q) hreg
  · show G q < 0 ↔ q ∈ V
    by_cases hs : q ∈ χ.source
    swap
    · have : q ∉ tsupport η := fun h => hs (hηs h).1
      simp [G, hη0 q this, hout q hs]
    rw [(hin q hs).2]
    by_cases hqK : q ∈ K
    · have := (eventually_nhdsSet_iff_forall.1 hηK q hqK).self_of_nhds
      simp [G, F, this]
    have hF : F q = flat 1 (-1) (χ q) := hflat q hs fun h => hqK (hK₀ h)
    have hsign : flat 1 (-1) (χ q) < 0 ↔ q 2 < 0 := (hin q hs).1.symm
    simp only [G, F] at hF ⊢
    rw [hF]
    obtain ⟨h1, h2⟩ := blend_mem (a := q 2) (b := flat 1 (-1) (χ q)) (hηI q)
    by_cases h : q 2 < 0
    · exact iff_of_true (h2.trans_lt (max_lt h (hsign.2 h))) (hsign.2 h)
    · have h' : ¬flat 1 (-1) (χ q) < 0 := fun h' => h (hsign.1 h')
      exact iff_of_false (not_lt.2 ((le_min (not_lt.1 h) (not_lt.1 h')).trans h1)) h'

end HandleCalculus

end
