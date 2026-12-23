/-
A side can be cut along a meridian disc by a function that is the model near the disc.
-/
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Glue

/-!
# Exact cuts

A side of a three-manifold is cut along a slab about a meridian disc by a function which, near the
slab and in the coordinates of its chart, is the model of the cut.

## Main results

* `FurtherProofs.ContactClass.exists_exact_cut`: the function.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

open Canon Canon.Chartwise FurtherTheory.FloerNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M} {τ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The model of a cut, read in the chart, has no critical zeros. -/
theorem mfderiv_handleModel_symm_ne_zero (he : IsMeridianChart h e) (hτ : 0 < τ) {x : M}
    (hx : x ∈ e.target) (h0 : handleModel τ (e.symm x) = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => handleModel τ (e.symm y)) x ≠ 0 := fun hd => by
  have hp := e.map_target hx
  have h1 := (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => handleModel τ (e.symm y)) (e (e.symm x)) := by
    rw [e.right_inv hx]
    exact ((contDiff_handleModel τ).contMDiff.contMDiffAt.comp x (he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds hx))).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (handleModel τ) (0 : (ℂ × ℝ) →L[ℝ] ℝ) (e.symm x) := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 ((h2.hasMFDerivAt.comp _ h1.hasMFDerivAt).congr_mfderiv
      ?_)).congr_of_eventuallyEq (eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => by
        simp [e.left_inv hq])
    have hd' : ∀ y, y = x →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => handleModel τ (e.symm y)) y = 0 := fun y hy => by
      subst hy
      exact hd
    rw [hd' _ (e.right_inv hx)]
    exact ContinuousLinearMap.zero_comp _
  exact fderiv_handleModel_ne_zero hτ h0 h3.fderiv

/-- A side can be cut along a slab by a function which is the model near the slab. -/
theorem exists_exact_cut [T2Space M] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (he : IsMeridianChart h e) (hτ : 0 < τ)
    (hsub : slab τ ⊆ e.source) :
    ∃ h₁, IsHandleCut h e τ h₁ ∧ ∀ᶠ p in 𝓝ˢ (slab τ), h₁ (e p) = handleModel τ p := by
  classical
  obtain ⟨u, hu⟩ := he.exists_isHandleCut hh hreg hτ hsub
  obtain ⟨K, hK, hsK, hKe⟩ := exists_compact_between (isCompact_slab τ) e.open_source hsub
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ × ℝ)
    (n := (⊤ : ℕ∞)) (isCompact_slab τ).isClosed hsK
  let m : M → ℝ := fun x => handleModel τ (e.symm x)
  let c : M → ℝ := fun x => if x ∈ e.target then χ (e.symm x) else 0
  have hc01 (x) : c x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ e.target
    · simpa [c, hx] using hχ (e.symm x)
    · simp [c, hx]
  have hKc : IsClosed (e '' K) := (hK.image_of_continuousOn (e.continuousOn.mono hKe)).isClosed
  have hc0 (x) (hx : x ∉ e '' K) : c x = 0 := by
    by_cases hxe : x ∈ e.target
    · simp only [c, if_pos hxe]
      exact hχ0 _ fun h' => hx ⟨_, h', e.right_inv hxe⟩
    · exact if_neg hxe
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c := fun x => by
    by_cases hxe : x ∈ e.target
    · exact (χ.contMDiff.contMDiffAt.comp x (he.contMDiffOn_symm.contMDiffAt
        (e.open_target.mem_nhds hxe))).congr_of_eventuallyEq
          (eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy => if_pos hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (hKc.isOpen_compl.mem_nhds
        fun ⟨p, hp, hpx⟩ => hxe (hpx ▸ e.map_source (hKe hp))) hc0)
  have hms {x} (hx : x ∈ e.target) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ m x :=
    (contDiff_handleModel τ).contMDiff.contMDiffAt.comp x
      (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx))
  -- the two functions have the same signs in the chart
  have hsame {x} (hx : x ∈ e.target) : (0 < u x ↔ 0 < m x) ∧ (u x = 0 ↔ m x = 0) := by
    have h1 := hu.pos_iff_chart _ (e.map_target hx)
    have h2 := hu.eq_zero_iff_chart _ (e.map_target hx)
    rw [e.right_inv hx] at h1 h2
    exact ⟨h1, h2⟩
  let h₁ : M → ℝ := fun x => u x + c x * (m x - u x)
  have hout (x) (hx : x ∉ e '' K) : h₁ x = u x := by simp [h₁, hc0 x hx]
  have hin {x} (hx : x ∉ e.target) : h₁ =ᶠ[𝓝 x] u := eventually_of_mem (hKc.isOpen_compl.mem_nhds
    fun ⟨p, hp, hpx⟩ => hx (hpx ▸ e.map_source (hKe hp))) hout
  have hsign (x) : (0 < h₁ x ↔ 0 < u x) ∧ (h₁ x = 0 ↔ u x = 0) := by
    by_cases hx : x ∈ e.target
    · obtain ⟨h1, h2⟩ := hsame hx
      obtain ⟨h3, h4⟩ := hc01 x
      have h5 : h₁ x = (1 - c x) * u x + c x * m x := by ring
      rw [h5]
      rcases lt_trichotomy (u x) 0 with hu0 | hu0 | hu0
      · have hm0 : m x < 0 :=
          (not_lt.1 fun h' => hu0.not_gt (h1.2 h')).lt_of_ne fun h' => hu0.ne (h2.2 h')
        have : (1 - c x) * u x + c x * m x < 0 := by
          rcases h4.lt_or_eq with h6 | h6
          · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h6) hu0]
          · simp [h6, hm0]
        exact ⟨iff_of_false this.not_gt hu0.not_gt, iff_of_false this.ne hu0.ne⟩
      · simp [hu0, h2.1 hu0]
      · have hm0 := h1.1 hu0
        have : 0 < (1 - c x) * u x + c x * m x := by
          rcases h4.lt_or_eq with h6 | h6
          · nlinarith [mul_pos (sub_pos.2 h6) hu0]
          · simp [h6, hm0]
        exact ⟨iff_of_true this hu0, iff_of_false this.ne' hu0.ne'⟩
    · rw [(hin hx).eq_of_nhds]
      simp
  refine ⟨h₁, ⟨hτ, hsub, fun x => ?_, fun x hx0 => ?_, fun p hp => ?_, fun p hp => ?_,
    fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · by_cases hx : x ∈ e.target
    · exact hu.contMDiff.contMDiffAt.add
        (hcs.contMDiffAt.mul ((hms hx).sub hu.contMDiff.contMDiffAt))
    · exact hu.contMDiff.contMDiffAt.congr_of_eventuallyEq (hin hx)
  · have hux : u x = 0 := (hsign x).2.1 hx0
    have hud := hu.regular x hux
    by_cases hx : x ∈ e.target
    · have hmx : m x = 0 := (hsame hx).2.1 hux
      have du := hu.contMDiff.contMDiffAt.mdifferentiableAt (x := x) (by simp)
      have dm := (hms hx).mdifferentiableAt (by simp)
      have dc := hcs.contMDiffAt.mdifferentiableAt (x := x) (by simp)
      -- in a direction in which one function rises the other one rises as well
      obtain ⟨w, hw⟩ : ∃ w, differential (𝓡 3) 𝓘(ℝ, ℝ) m x w ≠ 0 := by
        by_contra! hall
        exact mfderiv_handleModel_symm_ne_zero he hτ hx hmx (ContinuousLinearMap.ext hall)
      obtain ⟨v, hv⟩ : ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x v := by
        obtain ⟨v, hv⟩ : ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) u x v ≠ 0 := by
          by_contra! hall
          exact hud (ContinuousLinearMap.ext hall)
        rcases hv.lt_or_gt with hneg | hpos
        · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 hneg⟩
        · exact ⟨v, hpos⟩
      have hmv := differential_pos_of_neg du dm hux hmx (eventually_of_mem
        (e.open_target.mem_nhds hx) fun y hy hy0 => not_lt.1 fun h' =>
          hy0.not_gt ((hsame hy).1.2 h')) hw hv
      have hsum : differential (𝓡 3) 𝓘(ℝ, ℝ) h₁ x v = (1 - c x) * differential (𝓡 3) 𝓘(ℝ, ℝ) u x v +
          c x * differential (𝓡 3) 𝓘(ℝ, ℝ) m x v := by
        refine (DFunLike.congr_fun (du.hasMFDerivAt.add (dc.hasMFDerivAt.mul
          (dm.hasMFDerivAt.sub du.hasMFDerivAt))).mfderiv v).trans ?_
        change differential (𝓡 3) 𝓘(ℝ, ℝ) u x v + (c x * (differential (𝓡 3) 𝓘(ℝ, ℝ) m x v -
          differential (𝓡 3) 𝓘(ℝ, ℝ) u x v) + (m x - u x) * differential (𝓡 3) 𝓘(ℝ, ℝ) c x v) = _
        rw [hux, hmx]
        ring
      intro hd
      have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) h₁ x v = 0 := DFunLike.congr_fun hd v
      rw [hsum] at h0
      obtain ⟨h3, h4⟩ := hc01 x
      rcases h3.lt_or_eq with h6 | h6
      · nlinarith [mul_pos h6 hmv, mul_nonneg (sub_nonneg.2 h4) hv.le]
      · rw [← h6] at h0
        linarith
    · exact fun hd => hud (((hin hx).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).symm.trans hd)
  · exact (hsign _).1.trans (hu.pos_iff_chart p hp)
  · exact (hsign _).2.trans (hu.eq_zero_iff_chart p hp)
  · exact (hsign _).1.trans (hu.pos_iff x hx)
  · exact (hsign _).2.trans (hu.eq_zero_iff x hx)
  · filter_upwards [hχ1, e.open_source.mem_nhdsSet.2 hsub] with p hp hps
    simp [h₁, c, m, hps, hp]

end FurtherProofs.ContactClass

end
