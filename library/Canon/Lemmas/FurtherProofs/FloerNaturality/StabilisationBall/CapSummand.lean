/-
The cap of a surface whose part in a ball is a closed surface without an open disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.RadialExtension
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Capping a surface with a hole

If the part in the unit ball of a surface of space, which is a plane outside the ball, is a closed
surface without an open disc, then the cap of the surface is this closed surface.

## Main results

* `FurtherProofs.StabilisationBall.nonempty_homeomorph_cap_of_disc`.
-/

noncomputable section

open Set Metric Filter Function Topology

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {T : Type*} [TopologicalSpace T] [T2Space T] {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}

/-- A closed disc without its centre is an end of the surface without the centre. -/
theorem exists_isEnd_disc (hw : closedBall 0 1 ⊆ w.target) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ p : ℂ → {t : T // t ≠ w.symm 0}, IsEnd {y : {t : T // t ≠ w.symm 0} | y.1 ∉ w.symm '' ball 0 ε}
      {y | y.1 ∈ w.symm '' closedBall 0 ε} (fun y => ε / w y.1) p := by
  classical
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hsub : closedBall (0 : ℂ) ε ⊆ w.target := (closedBall_subset_closedBall h1.le).trans hw
  have h0t : (0 : ℂ) ∈ w.target := hw (by simp)
  have hne : ∀ v ∈ closedBall (0 : ℂ) ε, v ≠ 0 → w.symm v ≠ w.symm 0 := fun v hv hv0 h =>
    hv0 (w.symm.injOn (hsub hv) h0t h)
  have hn : ∀ z : ℂ, ‖(ε : ℂ) / z‖ = ε / ‖z‖ := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hdiv : ∀ z : ℂ, 1 ≤ ‖z‖ → (ε : ℂ) / z ∈ closedBall (0 : ℂ) ε ∧ (ε : ℂ) / z ≠ 0 := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 (by rw [hn]; exact div_le_self h0.le hz),
      div_ne_zero hε0 (norm_pos_iff.1 (one_pos.trans_le hz))⟩
  have hεb : (ε : ℂ) ∈ closedBall (0 : ℂ) ε := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]
  -- the points of the punctured disc
  have hB : ∀ y : {t : T // t ≠ w.symm 0}, y.1 ∈ w.symm '' closedBall 0 ε →
      w y.1 ≠ 0 ∧ ‖w y.1‖ ≤ ε ∧ y.1 ∈ w.source := by
    rintro ⟨_, hy⟩ ⟨v, hv, rfl⟩
    simp only at hy ⊢
    rw [w.right_inv (hsub hv)]
    exact ⟨fun h => hy (by rw [h]), mem_closedBall_zero_iff.1 hv, w.map_target (hsub hv)⟩
  have hinv : ∀ z : ℂ, z ≠ 0 → (ε : ℂ) / (ε / z) = z := fun z hz => div_div_cancel₀ hε0
  refine ⟨fun z => if h : ‖z‖ = 1 then ⟨w.symm (ε / z), hne _ (hdiv z h.ge).1 (hdiv z h.ge).2⟩
    else ⟨w.symm ε, hne _ hεb hε0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsOpen (w.symm '' ball 0 ε) :=
      w.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub)
    exact this.isClosed_compl.preimage continuous_subtype_val
  · have : IsClosed (w.symm '' closedBall 0 ε) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (w.continuousOn_symm.mono hsub)).isClosed
    exact this.preimage continuous_subtype_val
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y.1 ∈ w.symm '' ball 0 ε
    · exact .inr (image_mono ball_subset_closedBall hy)
    · exact .inl hy
  · refine continuousOn_const.div ?_ fun y hy => (hB y hy).1
    exact w.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => (hB y hy).2.2
  · intro y hy y' hy' h
    have h2 : w y.1 = w y'.1 := by
      rw [← div_div_cancel₀ (b := w y.1) hε0, show (ε : ℂ) / w y.1 = ε / w y'.1 from h,
        div_div_cancel₀ hε0]
    exact Subtype.ext (w.injOn (hB y hy).2.2 (hB y' hy').2.2 h2)
  · intro z hz
    refine ⟨⟨w.symm (ε / z), hne _ (hdiv z hz).1 (hdiv z hz).2⟩, ⟨_, (hdiv z hz).1, rfl⟩, ?_⟩
    simp only
    rw [w.right_inv (hsub (hdiv z hz).1), hinv z (norm_pos_iff.1 (one_pos.trans_le hz))]
  · intro y hy
    rw [hn, one_le_div (norm_pos_iff.2 (hB y hy).1)]
    exact (hB y hy).2.1
  · intro y hy
    rw [hn, div_eq_one_iff_eq (norm_pos_iff.2 (hB y hy).1).ne', mem_ofPred_eq]
    refine ⟨fun h => le_antisymm (not_lt.1 fun hlt => h ?_) (hB y hy).2.1, ?_⟩
    · exact ⟨w y.1, mem_ball_zero_iff.2 hlt, w.left_inv (hB y hy).2.2⟩
    · rintro h ⟨v, hv, hvy⟩
      rw [← hvy, w.right_inv (hsub (ball_subset_closedBall hv))] at h
      exact (mem_ball_zero_iff.1 hv).ne' h
  · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have h2 : Continuous fun z : sphere (0 : ℂ) 1 => w.symm (ε / z.1) := by
      refine w.continuousOn_symm.comp_continuous (continuous_const.div continuous_subtype_val
        fun z => ?_) fun z => hsub (hdiv z ?_).1
      · exact norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_pos)
      · exact (mem_sphere_zero_iff_norm.1 z.2).ge
    refine h2.congr fun z => ?_
    simp [mem_sphere_zero_iff_norm.1 z.2]
  · intro z hz
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rw [dif_pos hz1]
    refine ⟨⟨_, (hdiv z hz1.ge).1, rfl⟩, ?_⟩
    simp only
    rw [w.right_inv (hsub (hdiv z hz1.ge).1), hinv z (norm_pos_iff.1 (hz1 ▸ one_pos))]

/-- The cap of a surface, a plane outside the unit ball and in the ball the closed surface `T` without
an open disc, is `T`; a homeomorphism of space may be applied before capping. -/
theorem nonempty_homeomorph_cap_of_disc [CompactSpace T] (hw : closedBall 0 1 ⊆ w.target)
    (h0 : 0 < ε) (h1 : ε < 1) {κ : Space → ℝ} {e : T → Space}
    (he : ContinuousOn e (w.symm '' ball 0 ε)ᶜ) (hinj : InjOn e (w.symm '' ball 0 ε)ᶜ)
    (him : e '' (w.symm '' ball 0 ε)ᶜ = {x | κ x = 0} ∩ closedBall 0 1)
    (hnorm : ∀ t ∉ w.symm '' ball 0 ε, ‖e t‖ = 1 ↔ t ∈ w.symm '' closedBall 0 ε)
    (hκ : ∀ x : Space, 1 ≤ ‖x‖ → (κ x = 0 ↔ x 2 = 0)) (G : Space ≃ₜ Space) :
    Nonempty (T ≃ₜ {y : S3 // cap (fun x => κ (G x)) y = 0}) := by
  classical
  obtain ⟨p, hp⟩ := exists_isEnd_disc hw h0 h1
  have hsub : closedBall (0 : ℂ) ε ⊆ w.target := (closedBall_subset_closedBall h1.le).trans hw
  have h0A : ∀ t ∉ w.symm '' ball 0 ε, t ≠ w.symm 0 := fun t ht h' =>
    ht ⟨0, mem_ball_self h0, h'.symm⟩
  obtain ⟨E, hE, hEinj, hEr, hEe, hEn⟩ := exists_radial_extension hp (e := fun y => e y.1)
    (Z := {x | κ x = 0}) (he.comp continuous_subtype_val.continuousOn fun y hy => hy)
    (fun y hy y' hy' h => Subtype.ext (hinj hy hy' h)) (by
      rw [← him]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, hy, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, h0A t ht⟩, ht, rfl⟩) (fun y hy => hnorm y.1 hy) hκ
  let j : T → Space := fun t => if h : t ≠ w.symm 0 then G.symm (E ⟨t, h⟩) else 0
  have hj : ∀ t (h : t ≠ w.symm 0), j t = G.symm (E ⟨t, h⟩) := fun t h => dif_pos h
  refine nonempty_homeomorph_cap (j := j) (t₀ := w.symm 0) ?_ ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (G.symm.continuous.comp hE).congr fun t => (hj t.1 t.2).symm
  · intro t ht t' ht' h
    rw [hj t ht, hj t' ht'] at h
    exact congrArg Subtype.val (hEinj (G.symm.injective h))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hj t ht, mem_ofPred_eq, G.apply_symm_apply]
      exact (hEr ▸ mem_range_self _ : E ⟨t, ht⟩ ∈ {x | κ x = 0})
    · intro hx
      obtain ⟨y, hy⟩ : G x ∈ range E := hEr ▸ hx
      exact ⟨y.1, y.2, by rw [hj y.1 y.2, Subtype.coe_eta, hy, G.symm_apply_apply]⟩
  · have h2 : Tendsto (fun t => G (j t)) (𝓝[≠] w.symm 0) (cocompact Space) := by
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h0t : (0 : ℂ) ∈ w.target := hw (by simp)
      have hts := w.map_target h0t
      have h3 : Tendsto (fun t => ‖w t‖) (𝓝[≠] w.symm 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h4 := (w.continuousAt hts).norm.tendsto
          rw [w.right_inv h0t, norm_zero] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (w.open_source.mem_nhds hts)] with t ht hts
          refine norm_pos_iff.2 fun h => ht ?_
          rw [mem_singleton_iff, ← h, w.left_inv hts]
      refine (h3.inv_tendsto_nhdsGT_zero.const_mul_atTop h0).congr' ?_
      have hnb : w.symm '' ball 0 ε ∈ 𝓝 (w.symm 0) :=
        (w.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub)).mem_nhds
          ⟨0, mem_ball_self h0, rfl⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnb] with t ht htb
      rw [hj t ht, G.apply_symm_apply, hEn ⟨t, ht⟩ (image_mono ball_subset_closedBall htb), norm_div,
        Complex.norm_real, Real.norm_of_nonneg h0.le, div_eq_mul_inv, Pi.inv_apply]
    refine (G.symm.isClosedEmbedding.tendsto_cocompact.comp h2).congr fun t => ?_
    simp

end FurtherProofs.StabilisationBall

end
