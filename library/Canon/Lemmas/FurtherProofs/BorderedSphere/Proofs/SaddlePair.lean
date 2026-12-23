/-
Heights on a bordism with at least one saddle.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Height
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.PairCap

/-!
# Heights with saddles

The genus of the Heegaard diagram that is read off from a height is the number of its saddles of
index two.  A height without saddles, as on a ball, is changed near its maximum to one with a pair
of saddles.

## Main results

* `FurtherProofs.BorderedSphere.exists_isTopHeight_saddle`: the new height.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Canon BorderedFloer HandleCalculus

noncomputable section

namespace FurtherProofs.BorderedSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {P N : BordismB.ClosedOrientedManifold 2} {W : BordismB P N} {f : W.carrier → ℝ}
  {v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high : ℝ} {top : W.carrier}

/-- **A pair of saddles.**  A height with one maximum and no other critical point can be changed
near the maximum to one with two saddles. -/
theorem exists_isTopHeight_saddle (h : IsTopHeight W f v δ low high top) :
    ∃ f' v' low' high', IsTopHeight W f' v' δ low' high' top ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f' p ∧ p ≠ top := by
  by_cases hno : ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ p ≠ top
  · exact ⟨f, v, low, high, h, hno⟩
  push Not at hno
  -- the chart at the top
  obtain ⟨-, hδt, i, hi, φ, htφ, hφt, hφ, hφ', hread⟩ := h.critical top h.critical_top
  obtain rfl : i = 3 := by
    rcases hi with ⟨hi, -⟩ | ⟨-, hi⟩ | ⟨-, -, hi⟩
    exacts [hi, by linarith [h.low_lt, h.high_lt], absurd rfl hi]
  have hft : ∀ q ∈ φ.source, f q = f top - ‖φ q‖ ^ 2 := fun q hq => by
    rw [(hread q hq).1, EuclideanSpace.norm_sq_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [morseSign]
  have hvt : ∀ q ∈ φ.source, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) φ q (v q)) = -φ q := fun q hq =>
    PiLp.ext fun l => by
      refine ((hread q hq).2 l).trans ?_
      simp [morseSign]
  have hld : ∀ q ∈ φ.source, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ φ q := fun q hq =>
    ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, hφ, hφ'⟩, hq, fun _ _ => rfl⟩
  obtain ⟨r, hr, hrt, hrδ⟩ : ∃ r > 0, closedBall (0 : E3) r ⊆ φ.target ∧ r ^ 2 < f top - δ := by
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 φ.open_target 0 (hφt ▸ φ.map_source htφ)
    have h1 : 0 < √((f top - δ) / 2) := Real.sqrt_pos.2 (by linarith)
    refine ⟨min (ε / 2) (√((f top - δ) / 2)), lt_min (half_pos hε) h1,
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hεt, ?_⟩
    have h2 := pow_le_pow_left₀ (le_min (half_pos hε).le h1.le)
      (min_le_right (ε / 2) (√((f top - δ) / 2))) 2
    rw [Real.sq_sqrt (by linarith)] at h2
    linarith
  obtain ⟨F, V, l₁, l₂, hF⟩ := exists_isPairCap hr (f top)
  have hFs := hF.isMorse.1
  -- the set where something changes
  set K := φ.symm '' closedBall (0 : E3) (3 * r / 4)
  have hKt : closedBall (0 : E3) (3 * r / 4) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hrt
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
  have hKs : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hKt hy)
  have hKn : ∀ q ∈ φ.source, q ∉ K → 3 * r / 4 ≤ ‖φ q‖ := fun q hq hqK => by
    by_contra! hlt
    exact hqK ⟨φ q, mem_closedBall_zero_iff.2 hlt.le, φ.left_inv hq⟩
  classical
  -- the function and the field
  set f' : W.carrier → ℝ := fun q => if q ∈ φ.source then F (φ q) else f q
  set v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q := fun q =>
    if q ∈ φ.source then
      VectorField.mpullback (𝓡∂ 3) (𝓡 3) φ (fun z => (V z : TangentSpace (𝓡 3) z)) q
    else v q
  have hf'in : ∀ q ∈ φ.source, f' =ᶠ[𝓝 q] F ∘ φ := fun q hq => by
    filter_upwards [φ.open_source.mem_nhds hq] with y hy using if_pos hy
  have hf'out : ∀ q ∉ K, f' q = f q := fun q hq => by
    by_cases hqs : q ∈ φ.source
    · simp only [f', if_pos hqs, hft q hqs, (hF.eq_of_le _ (hKn q hqs hq)).1]
    · exact if_neg hqs
  have hdv : ∀ q ∈ φ.source, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) φ q (v' q)) = V (φ q) :=
    fun q hq => by
    have hl := hld q hq
    set L := hl.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [show v' q = _ from if_pos hq]
    show mfderiv (𝓡∂ 3) (𝓡 3) φ q ((mfderiv (𝓡∂ 3) (𝓡 3) φ q).inverse (V (φ q))) = _
    rw [← show (L : _ →L[ℝ] _) = mfderiv (𝓡∂ 3) (𝓡 3) φ q from
      hl.mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  have hv'out : ∀ q ∉ K, v' q = v q := fun q hq => by
    by_cases hqs : q ∈ φ.source
    · have hl := hld q hqs
      refine (hl.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).injective ?_
      have e := hl.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      refine (DFunLike.congr_fun e (v' q)).trans (Eq.trans ?_ (DFunLike.congr_fun e (v q)).symm)
      exact (hdv q hqs).trans (((hF.eq_of_le _ (hKn q hqs hq)).2).trans (hvt q hqs).symm)
    · exact if_neg hqs
  have hevf : ∀ q ∉ φ.source, f' =ᶠ[𝓝 q] f := fun q hq =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hq (hKs h)) hf'out
  have hcollar : ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 < δ → W.inCollar q ∉ K :=
    fun q hq => by
    rintro ⟨y, hy, hyq⟩
    have h1 := hft _ (φ.map_target (hKt hy))
    rw [hyq, h.inCollar q hq, ← hyq, φ.right_inv (hKt hy)] at h1
    nlinarith [mem_closedBall_zero_iff.1 hy, norm_nonneg y]
  have hlow : ∀ q ∈ K, δ < f' q := fun q hq => by
    rw [show f' q = _ from if_pos (hKs hq)]
    obtain ⟨y, hy, rfl⟩ := hq
    rw [φ.right_inv (hKt hy)]
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hF.zero]
      linarith [sq_nonneg r]
    · have := (hF.mem_Ioo y hy0 (by linarith [mem_closedBall_zero_iff.1 hy])).1
      linarith
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f' := fun q => by
    by_cases hq : q ∈ φ.source
    · exact (hFs.contMDiffAt.comp q (hφ.contMDiffAt (φ.open_source.mem_nhds hq)))
        |>.congr_of_eventuallyEq (hf'in q hq)
    · exact h.contMDiff.contMDiffAt.congr_of_eventuallyEq (hevf q hq)
  have hcr : ∀ q ∈ φ.source, (Canon.IsCriticalPoint (𝓡∂ 3) f' q ↔ IsCriticalPoint (𝓡 3) F (φ q)) :=
    fun q hq => (Manifold.isCriticalPoint_congr_of_eventuallyEq (hf'in q hq)).trans
      (MorseTransfer.isCriticalPoint_comp_iff (hld q hq) (hFs.mdifferentiable (by simp) _))
  have htop : f' top = f top := by
    rw [show f' top = _ from if_pos htφ, hφt, hF.zero]
  have hlt : ∀ q, q ≠ top → f' q < f' top := fun q hq => by
    rw [htop]
    by_cases hqs : q ∈ φ.source
    · rw [show f' q = _ from if_pos hqs]
      have h0 : φ q ≠ 0 := fun e => hq (φ.injOn hqs htφ (e.trans hφt.symm))
      rcases lt_or_ge ‖φ q‖ r with hqr | hqr
      · exact (hF.mem_Ioo _ h0 hqr).2
      · rw [(hF.eq_of_le _ (by linarith)).1]
        have := norm_pos_iff.2 h0
        nlinarith
    · rw [(hevf q hqs).eq_of_nhds]
      exact h.lt_top q hq
  have hint : ∀ q ∈ φ.source, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    ((hld q hq).isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
  refine ⟨f', v', l₁, l₂, ⟨h.pos, hsmooth, fun q => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, ?_, hF.values.2.1, ?_, ?_, hlt, ?_, fun q hq => ?_,
    fun q hq => ?_⟩, ?_⟩
  · by_cases hq : q ∈ φ.source
    · have hl := hld q hq
      have := ContMDiffAt.mpullback_vectorField_preimage (hF.isGradientLike.1 (φ q)) hl.contMDiffAt
        ⟨hl.mfderivToContinuousLinearEquiv (by simp),
          hl.mfderivToContinuousLinearEquiv_coe (by simp)⟩ le_rfl
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hq] with y hy
      simp only [v', if_pos hy]
    · refine (h.contMDiff_field q).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hq (hKs h)] with y hy
      rw [hv'out y hy]
  · rw [hf'out _ (hcollar q hq), h.inCollar q hq]
  · rw [hv'out _ (hcollar q hq), h.field_inCollar q hq]
  · by_cases hqK : q ∈ K
    · exact (hlow q hqK).le
    · rw [hf'out q hqK]
      exact h.le_of_notMem q hq
  · linarith [hF.values.1]
  · rw [htop]
    exact hF.values.2.2
  · rw [htop]
    exact h.top_lt_one
  · exact isCriticalPoint_of_isLocalExtr hsmooth (hint top htφ)
      (.inr (Eventually.of_forall fun q => by
        rcases eq_or_ne q top with rfl | hq
        exacts [le_rfl, (hlt q hq).le]))
  · by_cases hqs : q ∈ φ.source
    · have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (φ q)).comp
          (mfderiv (𝓡∂ 3) (𝓡 3) φ q) :=
        (hf'in q hqs).mfderiv_eq.trans (mfderiv_comp q (hFs.mdifferentiable (by simp) _)
          ((hld q hqs).mdifferentiableAt (by simp)))
      refine lt_of_lt_of_eq (hF.isGradientLike.2.1 (φ q) fun hc => hq ((hcr q hqs).2 hc)) ?_
      refine Eq.trans ?_ (DFunLike.congr_fun h1 (v' q)).symm
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (φ q)) (hdv q hqs).symm
    · have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q :=
        (hevf q hqs).mfderiv_eq
      have h2 := h.mfderiv_pos q fun hc =>
        hq ((Manifold.isCriticalPoint_congr_of_eventuallyEq (hevf q hqs)).2 hc)
      rw [hv'out q fun h => hqs (hKs h)]
      exact lt_of_lt_of_eq h2 (DFunLike.congr_fun h1 (v q)).symm
  · have hqs : q ∈ φ.source := by
      by_contra hqs
      refine hqs ?_
      rwa [hno q ((Manifold.isCriticalPoint_congr_of_eventuallyEq (hevf q hqs)).1 hq)]
    have hc := (hcr q hqs).1 hq
    have hfq : f' q = F (φ q) := if_pos hqs
    obtain ⟨i, χ, ⟨hχ, hχq, hχ0, hχF⟩, hlin⟩ := hF.isGradientLike.2.2 _ hc
    have hi : HasMorseIndex 3 F (φ q) (min i 3) :=
      ⟨min_le_right _ _, χ, hχ, hχq, hχ0, fun w hw => by
        simpa only [morseSign_min] using hχF w hw⟩
    have hchart : ∀ j, HasMorseIndex 3 F (φ q) j → ∃ θ : OpenPartialHomeomorph W.carrier E3,
        q ∈ θ.source ∧ θ q = 0 ∧ ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ θ θ.source ∧
          ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ θ.symm θ.target ∧
          ∀ y ∈ θ.source, f' y = f' q + ∑ l, morseSign j l * θ y l ^ 2 ∧
            ∀ l, differential (𝓡∂ 3) (𝓡 3) θ y (v' y) l = morseSign j l * θ y l := fun j hj => by
      obtain rfl := hj.unique hi
      simp only [morseSign_min]
      refine ⟨φ.trans χ, ⟨hqs, hχq⟩, hχ0, ?_, ?_, fun y hy => ⟨?_, fun l => ?_⟩⟩
      · exact (contMDiffOn_of_mem_maximalAtlas hχ).comp (hφ.mono fun y hy => hy.1) fun y hy => hy.2
      · exact hφ'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun y hy => hy.1)
          fun y hy => hy.2
      · rw [hfq, show f' y = _ from if_pos hy.1]
        exact hχF _ hy.2
      · have h1 : mfderiv (𝓡∂ 3) (𝓡 3) (χ ∘ φ) y = (mfderiv (𝓡 3) (𝓡 3) χ (φ y)).comp
            (mfderiv (𝓡∂ 3) (𝓡 3) φ y) :=
          mfderiv_comp y ((contMDiffAt_of_mem_maximalAtlas hχ hy.2).mdifferentiableAt (by simp))
            ((hld y hy.1).mdifferentiableAt (by simp))
        have h2 := (DFunLike.congr_fun h1 (v' y)).trans
          (congrArg (mfderiv (𝓡 3) (𝓡 3) χ (φ y)) (hdv y hy.1))
        exact (congrArg (fun w : E3 => w l) h2).trans (hlin _ hy.2 l)
    have hvals := hF.values
    rcases hF.critical _ hc with ⟨h0, hj⟩ | ⟨h0, hj⟩ | ⟨h0, hj⟩
    · exact ⟨hint q hqs, by rw [hfq, h0, hF.zero]; exact hδt, 3,
        .inl ⟨rfl, φ.injOn hqs htφ (h0.trans hφt.symm)⟩, hchart 3 hj⟩
    · exact ⟨hint q hqs, by rw [hfq, h0]; linarith, 1, .inr (.inl ⟨rfl, hfq.trans h0⟩),
        hchart 1 hj⟩
    · refine ⟨hint q hqs, by rw [hfq, h0]; linarith, 2, .inr (.inr ⟨rfl, hfq.trans h0, ?_⟩),
        hchart 2 hj⟩
      rintro rfl
      rw [hφt, hF.zero] at h0
      linarith
  · obtain ⟨y, hy, hyc, hyF⟩ := hF.exists_saddle
    have hyt : y ∈ φ.target := hrt (mem_closedBall_zero_iff.2 hy.le)
    refine ⟨φ.symm y, (hcr _ (φ.map_target hyt)).2 (by rwa [φ.right_inv hyt]), fun e => ?_⟩
    have h0 : y = 0 := by rw [← φ.right_inv hyt, e, hφt]
    rw [h0, hF.zero] at hyF
    linarith [hF.values.2.1, hF.values.2.2]

end FurtherProofs.BorderedSphere
