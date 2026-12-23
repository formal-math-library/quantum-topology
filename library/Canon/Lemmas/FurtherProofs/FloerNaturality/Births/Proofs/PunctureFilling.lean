/-
Two closed surfaces that agree off a disc are diffeomorphic.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Filling a puncture

A diffeomorphism of a punctured closed surface onto the complement of a part of an embedded plane of
another closed surface becomes, after a change near the puncture, a diffeomorphism of the surfaces.

## Main results

* `FurtherProofs.FloerNaturality.exists_diffeomorph_of_puncture`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

/-- A bounded nonempty open set off a Jordan curve with frontier in the curve is the inside of the
curve. -/
theorem inside_eq_of_frontier_subset {J U : Set ℂ} (hJ : Jordan.IsJordanCurve J) (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hfr : frontier U ⊆ J) (hdisj : Disjoint U J) :
    Jordan.inside J = U := by
  have key : ∀ a ∈ U, connectedComponentIn Jᶜ a ⊆ U ∧ a ∈ Jordan.inside J := fun a ha => by
    have haJ : a ∉ J := fun h => hdisj.le_bot ⟨ha, h⟩
    have hCU : connectedComponentIn Jᶜ a ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hU
        ⟨a, mem_connectedComponentIn haJ, ha⟩ ?_
      rintro z ⟨hz, hzC⟩
      by_contra hzU
      have hzfr : z ∈ frontier U := ⟨hz, by rwa [hU.interior_eq]⟩
      exact connectedComponentIn_subset _ _ hzC (hfr hzfr)
    exact ⟨hCU, haJ, hb.subset hCU⟩
  obtain ⟨a, ha⟩ := hne
  exact Subset.antisymm ((hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn
    (key a ha).2 Jordan.inside_subset_compl).trans (key a ha).1) fun x hx => (key x hx).2

section Filling

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ChartedSpace H' Y]

/-- The disc of the puncture is filled, when the map preserves the orientations of the planes. -/
theorem exists_diffeomorph_of_det_pos (f : OpenPartialHomeomorph X Y)
    (hf : ∀ x ∈ f.source, IsLocalDiffeomorphAt I J ∞ f x) {δ : ℂ → X}
    (hδ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ δ) (hδi : Injective δ) (hsrc : f.source = {δ 0}ᶜ)
    {T : ℂ → Y} (hT : IsLocalDiffeomorph 𝓘(ℝ, ℂ) J ∞ T) (hTi : Injective T)
    (htgt : f.targetᶜ ⊆ range T) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 2 \ {0}))
    (hTg : ∀ z ∈ ball (0 : ℂ) 2 \ {0}, T (g z) = f (δ z))
    (hdet : ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ g z).det) :
    ∃ β : X ≃ₘ^∞⟮I, J⟯ Y, ∀ x ∉ range δ, β x = f x := by
  classical
  have hTe : IsOpenEmbedding T := hT.isLocalHomeomorph.isOpenEmbedding_of_injective hTi
  have hδe : IsOpenEmbedding δ := hδ.isLocalHomeomorph.isOpenEmbedding_of_injective hδi
  have hδc : Continuous δ := hδe.continuous
  have h12 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hsV : sphere (0 : ℂ) 1 ⊆ ball 0 2 \ {0} := fun z hz =>
    ⟨h12 (sphere_subset_closedBall hz), fun h0 => by simp [mem_singleton_iff.1 h0] at hz⟩
  have hsr : ∀ {x}, x ∉ δ '' ball 0 1 → x ∈ f.source := fun {x} hx => by
    rw [hsrc]
    rintro rfl
    exact hx (mem_image_of_mem δ (mem_ball_self one_pos))
  have hVs : ∀ {z : ℂ}, z ≠ 0 → δ z ∈ f.source := fun {z} hz => by
    rw [hsrc]
    exact fun h => hz (hδi h)
  -- what the map omits, with the image of the disc
  set A : Set Y := (f '' (δ '' ball 0 1)ᶜ)ᶜ with hAdef
  have hA : IsOpen A :=
    ((hδe.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
      (f.continuousOn.mono fun x hx => hsr hx)).isClosed.isOpen_compl
  have hfA : ∀ {x}, x ∉ δ '' ball 0 1 → f x ∉ A := fun hx h => h (mem_image_of_mem f hx)
  have hfA' : ∀ {z : ℂ}, ‖z‖ < 1 → z ≠ 0 → f (δ z) ∈ A := by
    rintro z hz hz0 ⟨x, hx, he⟩
    exact hx (f.injOn (hsr hx) (hVs hz0) he ▸ mem_image_of_mem δ (mem_ball_zero_iff.2 hz))
  set C : Set Y := (f '' (δ '' closedBall 0 1)ᶜ)ᶜ with hCdef
  have hC : IsClosed C := (f.isOpen_image_of_subset_source
    ((isCompact_closedBall _ _).image hδc).isClosed.isOpen_compl
    fun x hx => hsr fun h => hx (image_mono ball_subset_closedBall h)).isClosed_compl
  have hAC : A ⊆ C := compl_subset_compl.2 (image_mono (compl_subset_compl.2
    (image_mono ball_subset_closedBall)))
  have hCT : C ⊆ range T := by
    intro y hy
    by_cases hyt : y ∈ f.target
    · by_cases hx : f.symm y ∈ δ '' closedBall 0 1
      · obtain ⟨z, hz, he⟩ := hx
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact (hsrc ▸ f.map_target hyt : f.symm y ∈ ({δ 0}ᶜ : Set X)) he.symm
        exact ⟨g z, by rw [hTg z ⟨h12 hz, hz0⟩, he, f.right_inv hyt]⟩
      · exact absurd ⟨f.symm y, hx, f.right_inv hyt⟩ hy
    · exact htgt hyt
  have hcomp : IsCompact (T ⁻¹' C) :=
    (hTe.isInducing.isCompact_preimage_iff hCT).2 hC.isCompact
  have hginj : InjOn g (ball 0 2 \ {0}) := fun z hz w hw h =>
    hδi (f.injOn (hVs hz.2) (hVs hw.2) (by rw [← hTg z hz, h, hTg w hw]))
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, δ z ∉ δ '' ball 0 1 := by
    rintro z hz ⟨w, hw, he⟩
    rw [hδi he, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hw
    exact lt_irrefl _ hw
  -- it is the inside of the image of the circle
  have hJ : Jordan.IsJordanCurve (g '' sphere 0 1) := by
    refine ⟨fun z : Circle => g z, ?_, fun z w h => Subtype.ext (hginj (hsV z.2) (hsV w.2) h), ?_⟩
    · exact (hg.continuousOn.mono hsV).comp_continuous continuous_subtype_val fun z => z.2
    · ext w
      exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨z, hz, hw⟩ => ⟨⟨z, hz⟩, hw⟩⟩
  have hin : Jordan.inside (g '' sphere 0 1) = T ⁻¹' A := by
    refine inside_eq_of_frontier_subset hJ (hA.preimage hTe.continuous) ⟨g (1 / 2), ?_⟩
      (hcomp.isBounded.subset (preimage_mono hAC)) ?_ ?_
    · show T (g (1 / 2)) ∈ A
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hTg _ ⟨mem_ball_zero_iff.2 (by rw [h2]; norm_num), by simp⟩]
      exact hfA' (by rw [h2]; norm_num) (by simp)
    · rintro w ⟨hw, hw'⟩
      rw [(hA.preimage hTe.continuous).interior_eq] at hw'
      obtain ⟨x, hx, hxw⟩ : T w ∈ f '' (δ '' ball 0 1)ᶜ := not_not.1 hw'
      have hwC : T w ∈ C := closure_minimal (preimage_mono hAC) (hC.preimage hTe.continuous) hw
      obtain ⟨z, hz, rfl⟩ : x ∈ δ '' closedBall 0 1 := by_contra fun h => hwC ⟨x, h, hxw⟩
      have hzs : z ∈ sphere (0 : ℂ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) ?_)
        exact not_lt.1 fun h => hx (mem_image_of_mem δ (mem_ball_zero_iff.2 h))
      exact ⟨z, hzs, hTi (by rw [hTg z (hsV hzs), hxw])⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ hw ⟨z, hz, rfl⟩
      exact hfA (hsph z hz) (hTg z (hsV hz) ▸ hw)
  obtain ⟨Q, -, hQg, hQin⟩ := Standardisation.exists_diffeomorph_near_loop
    FloerAnalysis.isLoop_circleMap (isOpen_ball.sdiff isClosed_singleton)
    (by rw [Standardisation.range_circleMap_two_pi]; exact hsV) hg
    (by rw [Standardisation.range_circleMap_two_pi]; exact hginj.mono hsV)
    (by rwa [Standardisation.range_circleMap_two_pi])
    (by
      rw [Standardisation.range_circleMap_two_pi, hin]
      rintro z ⟨hzV, hzo⟩ (hz : T (g z) ∈ A)
      rw [hTg z hzV] at hz
      refine hfA ?_ hz
      rintro ⟨w, hw, he⟩
      obtain rfl := hδi he
      refine Set.disjoint_left.1 (Jordan.disjoint_inside_outside _) ?_ hzo
      rw [Jordan.inside_sphere one_pos]
      exact hw)
  rw [Standardisation.range_circleMap_two_pi] at hQg hQin
  rw [Jordan.inside_sphere one_pos, hin] at hQin
  -- the map, changed inside the disc
  obtain ⟨β, hβ⟩ : ∃ β : X → Y,
    β = fun x => if x ∈ δ '' ball 0 1 then T (Q (invFun δ x)) else f x := ⟨_, rfl⟩
  have hβin : ∀ z ∈ ball (0 : ℂ) 1, β (δ z) = T (Q z) := fun z hz => by
    rw [hβ]
    simp only [if_pos (mem_image_of_mem δ hz), leftInverse_invFun hδi z]
  have hβout : ∀ x ∉ δ '' ball 0 1, β x = f x := fun x hx => by
    rw [hβ]
    exact if_neg hx
  have hloc : IsLocalDiffeomorph I J ∞ β := by
    intro x
    by_cases hx : x ∈ δ '' ball 0 1
    · obtain ⟨z, hz, rfl⟩ := hx
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hδ z)
        ((Q.isLocalDiffeomorph z).comp J Y (hT (Q z)))
        (eventually_of_mem (isOpen_ball.mem_nhds hz) hβin)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hf x (hsr hx)) ?_
      by_cases hx' : x ∈ δ '' closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := hx'
        have hzs : z ∈ sphere (0 : ℂ) 1 := by
          refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) ?_)
          exact not_lt.1 fun h => hx (mem_image_of_mem δ (mem_ball_zero_iff.2 h))
        rw [← hδe.map_nhds_eq]
        show ∀ᶠ w in 𝓝 z, f (δ w) = β (δ w)
        filter_upwards [hQg z hzs, (isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsV hzs)]
          with w hw hwV
        by_cases hw1 : w ∈ ball (0 : ℂ) 1
        · rw [hβin w hw1, hw, hTg w hwV]
        · refine (hβout _ ?_).symm
          rintro ⟨w', hw', he⟩
          exact hw1 (hδi he ▸ hw')
      · exact eventually_of_mem
          (((isCompact_closedBall _ _).image hδc).isClosed.isOpen_compl.mem_nhds hx') fun y hy =>
            (hβout y fun h => hy (image_mono ball_subset_closedBall h)).symm
  have hQA : ∀ z ∈ ball (0 : ℂ) 1, T (Q z) ∈ A := fun z hz => hQin.le (mem_image_of_mem Q hz)
  have hbij : Bijective β := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ δ '' ball 0 1 <;> by_cases hy : y ∈ δ '' ball 0 1
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨w, hw, rfl⟩ := hy
        rw [hβin z hz, hβin w hw] at h
        rw [Q.injective (hTi h)]
      · obtain ⟨z, hz, rfl⟩ := hx
        rw [hβin z hz, hβout y hy] at h
        exact absurd (h ▸ hQA z hz) (hfA hy)
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [hβin w hw, hβout x hx] at h
        exact absurd (h ▸ hQA w hw) (hfA hx)
      · rw [hβout x hx, hβout y hy] at h
        exact f.injOn (hsr hx) (hsr hy) h
    · by_cases hy : y ∈ A
      · obtain ⟨w, rfl⟩ := hCT (hAC hy)
        obtain ⟨z, hz, rfl⟩ := hQin.ge hy
        exact ⟨δ z, hβin z hz⟩
      · obtain ⟨x, hx, rfl⟩ := not_not.1 hy
        exact ⟨x, hβout x hx⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun x hx =>
    hβout x fun h => hx (image_subset_range _ _ h)⟩

/-- **A puncture is filled.** An embedding of a punctured surface that misses at most a part of an
embedded plane becomes, after a change in a given plane about the puncture, a diffeomorphism of the
closed surfaces. -/
theorem exists_diffeomorph_of_puncture {f : X → Y} {δ : ℂ → X}
    (hδ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ δ) (hδi : Injective δ)
    (hf : ∀ x ≠ δ 0, IsLocalDiffeomorphAt I J ∞ f x) (hfi : InjOn f {δ 0}ᶜ) {T : ℂ → Y}
    (hT : IsLocalDiffeomorph 𝓘(ℝ, ℂ) J ∞ T) (hTi : Injective T)
    (htgt : (f '' {δ 0}ᶜ)ᶜ ⊆ range T) :
    ∃ β : X ≃ₘ^∞⟮I, J⟯ Y, ∀ x ∉ range δ, β x = f x := by
  have : Nonempty X := ⟨δ 0⟩
  obtain ⟨f, hsrc, hft, rfl, -, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    isClosed_singleton.isOpen_compl hfi hf
  rw [← hft] at htgt
  replace hf : ∀ x ∈ f.source, IsLocalDiffeomorphAt I J ∞ f x := fun x hx =>
    hf x fun h => (hsrc ▸ hx : x ∈ ({δ 0}ᶜ : Set X)) h
  have hTe : IsOpenEmbedding T := hT.isLocalHomeomorph.isOpenEmbedding_of_injective hTi
  -- the values near the puncture are in the plane
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f (δ z) ∈ range T := by
    have h := eventually_nhdsWithin_iff.1
      (FloerAnalysis.Stab.eventually_mem_of_compl_target f hsrc hTe.isOpen_range htgt)
    filter_upwards [hδ.contMDiff.continuous.continuousAt.eventually h] with z hz hz0
    exact hz fun h0 => hz0 (hδi h0)
  obtain ⟨r, hr, hrT⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hr2 : (r / 2 : ℝ) ≠ 0 := by positivity
  set L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (r / 2) hr2)
  have hL : ∀ z, L z = (r / 2) • z := fun z => rfl
  set δ' : ℂ → X := δ ∘ L
  have hδ' : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ δ' := fun z =>
    (L.toDiffeomorph.isLocalDiffeomorph z).comp I X (hδ _)
  have hδ'i : Injective δ' := hδi.comp L.injective
  have hδ'0 : δ' 0 = δ 0 := congrArg δ (map_zero L)
  set V : Set ℂ := ball 0 2 \ {0}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  set g : ℂ → ℂ := fun z => invFun T (f (δ' z))
  have hTg : ∀ z ∈ V, T (g z) = f (δ' z) := fun z hz => by
    refine invFun_eq (hrT (L z) ?_ fun h => hz.2 (L.map_eq_zero_iff.1 h))
    have h2 := mem_ball_zero_iff.1 hz.1
    rw [mem_ball_zero_iff, hL, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hcomp : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J ∞ (T ∘ g) z := fun z hz =>
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hδ' z).comp J Y (hf _ (by
      rw [hsrc, ← hδ'0]
      exact fun h => hz.2 (hδ'i h))))
        (eventually_of_mem (hV.mem_nhds hz) fun w hw => (hTg w hw).symm)
  have hgl : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := fun z hz =>
    .of_comp_left (hTe.isInducing.continuousAt_iff.2 (hcomp z hz).contMDiffAt.continuousAt)
      (hT _) (hcomp z hz)
  have hg : ContDiffOn ℝ ∞ g V := fun z hz =>
    (hgl z hz).contMDiffAt.contDiffAt.contDiffWithinAt
  have hdet : ∀ z ∈ V, (fderiv ℝ g z).det ≠ 0 := fun z hz => by
    have h := ((hgl z hz).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.isUnit_det'
    rw [← mfderiv_eq_fderiv]
    exact h.ne_zero
  have hS : sphere (0 : ℂ) 1 ⊆ V := fun z hz =>
    ⟨closedBall_subset_ball one_lt_two (sphere_subset_closedBall hz),
      fun h0 => by simp [mem_singleton_iff.1 h0] at hz⟩
  have hsub : range δ' ⊆ range δ := range_comp_subset_range L δ
  by_cases hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ g z).det
  · obtain ⟨β, hβ⟩ := exists_diffeomorph_of_det_pos f hf hδ' hδ'i (hδ'0 ▸ hsrc) hT hTi htgt hg hTg
      hpos
    exact ⟨β, fun x hx => hβ x fun h => hx (hsub h)⟩
  · have hneg : ∀ z ∈ sphere (0 : ℂ) 1, (fderiv ℝ g z).det < 0 := by
      push Not at hpos
      obtain ⟨w, hw, hwd⟩ := hpos
      intro z hz
      by_contra hzd
      obtain ⟨y, hy, hyd⟩ := (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ)
        1).intermediate_value hw hz (ContinuousLinearMap.continuous_det.comp_continuousOn
          ((hg.continuousOn_fderiv_of_isOpen hV (by simp)).mono hS)) ⟨hwd, not_lt.1 hzd⟩
      exact hdet y (hS hy) hyd
    obtain ⟨β, hβ⟩ := exists_diffeomorph_of_det_pos f hf hδ' hδ'i (hδ'0 ▸ hsrc)
      (T := T ∘ Complex.conjCLE) (g := Complex.conjCLE ∘ g)
      (fun z => (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp J Y (hT _))
      (hTi.comp Complex.conjCLE.injective)
      (by rwa [Complex.conjCLE.surjective.range_comp])
      (Complex.conjCLE.contDiff.comp_contDiffOn hg)
      (fun z hz => by simpa using hTg z hz) (fun z hz => by
        rw [fderiv_comp z Complex.conjCLE.differentiableAt
          ((hg.contDiffAt (hV.mem_nhds (hS hz))).differentiableAt (by simp)),
          Complex.conjCLE.fderiv, Canon.det_clm_comp]
        exact mul_pos_of_neg_of_neg (lt_of_eq_of_lt Complex.det_conjAe (by norm_num)) (hneg z hz))
    exact ⟨β, fun x hx => hβ x fun h => hx (hsub h)⟩

end Filling

end FurtherProofs.FloerNaturality
