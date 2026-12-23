/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Heights
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Heights of one embedded box in another

## Main results

* `FurtherTheorems.GraphHQFT.exists_isHeight`: if the vertical lines of an embedded box run upwards on
  those of another one, then the heights in this one depend smoothly on the points.
* `FurtherTheorems.GraphHQFT.exists_isHeight_of_lines`: heights in a box as heights in a shorter one.
-/

open Set Function RibbonGraphB FurtherTheory.GraphHQFT Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- An embedded box is a local diffeomorphism near its points off the ends on the boundary. -/
theorem exists_isLocalDiffeomorphAt {W : HQFT.Cobordism.{0} 2} {F : Set Bool}
    {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f) : ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧
      (∀ p ∈ box, (∀ e ∈ F, p.2.1 ≠ level e) → p ∈ V) ∧ InjOn f V ∧
      ∀ p ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p := by
  obtain ⟨η, hη, -, hr⟩ := exists_isRegularAt hf
  obtain ⟨U, hU, hbU, -, hi, -⟩ := hf
  set D : Set (ℝ × ℝ × ℝ) := {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p}
  have hD : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro p ⟨Φ, hp, hΦ⟩
    exact mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩
  have hs : (U ∩ interior (within F)) ∩ D ⊆ U ∩ within F := fun p hp =>
    ⟨hp.1.1, interior_subset hp.1.2⟩
  refine ⟨_, (hU.inter isOpen_interior).inter hD, fun p hp he =>
    ⟨⟨hbU hp, ?_⟩, (hr p ⟨?_, ?_, ?_, ?_⟩).1⟩, hi.mono hs, fun p hp => hp.2⟩
  · exact mem_interior_within ⟨fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩ he
  · exact ⟨hp.1, trivial, hp.2.2⟩
  · exact ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  · exact fun h => hp.2.1.1.lt_of_ne' (he false h)
  · exact fun h => hp.2.1.2.lt_of_ne (he true h)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Heights of one box in another.**  If the vertical lines of `G` near the box run upwards on
those of `A`, then their heights there are those of a smooth function that increases upwards. -/
theorem exists_isHeight {A G : ℝ × ℝ × ℝ → M} {V O : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hi : InjOn A V) (hA : ∀ p ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ A p) (hO : IsOpen O)
    (hbO : box ⊆ O) (hG : ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ G p) {δ : ℝ}
    (hδ : 0 < δ) {u : ℝ × ℝ × ℝ → ℝ} (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-δ) (1 + δ),
      ∀ z ∈ Icc (-1 : ℝ) 1, (s, u (s, t, z), z) ∈ V ∧ G (s, t, z) = A (s, u (s, t, z), z))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      MonotoneOn (fun t => u (s, t, z)) (Ioo (-δ) (1 + δ))) :
    ∃ (h : ℝ × ℝ × ℝ → ℝ) (η : ℝ), 0 < η ∧ IsHeight h η ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ioo (-η) (1 + η), ∀ z ∈ Icc (-1 : ℝ) 1, h (s, t, z) = u (s, t, z) := by
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := invFunOn A V ∘ G
  set N : Set (ℝ × ℝ × ℝ) := O ∩ G ⁻¹' (A '' V)
  have hN : IsOpen N := ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hG y hy).contMDiffAt.continuousAt.continuousWithinAt) hO
      (Manifold.isOpen_image_of_isLocalDiffeomorphAt hV hA)
  have hQ : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Q p := by
    rintro p ⟨hp, q, hq, hqp⟩
    exact IsLocalDiffeomorphAt.comp (hf := hG p hp)
      (hg := hqp ▸ Manifold.isLocalDiffeomorphAt_invFunOn hV hi hq (hA q hq))
  have hQc : ∀ p ∈ N, ContDiffAt ℝ ∞ Q p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 (hQ p hp).contMDiffAt
  have hQu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-δ) (1 + δ), ∀ z ∈ Icc (-1 : ℝ) 1,
      Q (s, t, z) = (s, u (s, t, z), z) := fun s hs t ht z hz => by
    obtain ⟨h₁, h₂⟩ := hu s hs t ht z hz
    exact (congrArg _ h₂).trans (hi.leftInvOn_invFunOn h₁)
  have hb : ∀ p ∈ box, p.2.1 ∈ Ioo (-δ) (1 + δ) := fun p hp =>
    ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  have hbN : box ⊆ N := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hu p.1 hp.1 p.2.1 (hb p hp) p.2.2 hp.2.2
    exact ⟨hbO hp, _, h₁, h₂.symm⟩
  set h : ℝ × ℝ × ℝ → ℝ := fun p => (Q p).2.1
  have hc : ∀ p ∈ N, ContDiffAt ℝ ∞ h p := fun p hp =>
    (contDiff_fst.comp contDiff_snd).contDiffAt.comp p (hQc p hp)
  have hpos : ∀ p ∈ box, 0 < fderiv ℝ h p (0, 1, 0) := fun p hp => by
    have hd : HasFDerivAt Q (fderiv ℝ Q p) p :=
      ((hQc p (hbN hp)).differentiableAt (by simp)).hasFDerivAt
    have hγ : HasDerivAt (fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk
        (hasDerivAt_const p.2.1 p.2.2))
    have h₁ := (HasFDerivAt.comp_hasDerivAt (p.2.1 : ℝ) (f := fun t => (p.1, t, p.2.2)) hd hγ)
    have h₂ : (Q ∘ fun t => (p.1, t, p.2.2)) =ᶠ[𝓝 p.2.1] fun t => (p.1, u (p.1, t, p.2.2), p.2.2) :=
      mem_of_superset (isOpen_Ioo.mem_nhds (hb p hp)) fun t ht => hQu _ hp.1 _ ht _ hp.2.2
    have h₃ := h₁.congr_of_eventuallyEq h₂.symm
    have e (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) : HasDerivAt (fun t => L (p.1, u (p.1, t, p.2.2), p.2.2))
        (L (fderiv ℝ Q p (0, 1, 0))) p.2.1 := L.hasFDerivAt.comp_hasDerivAt p.2.1 h₃
    have e₁ : (fderiv ℝ Q p (0, 1, 0)).1 = 0 :=
      (e (.fst ℝ ℝ (ℝ × ℝ))).unique (hasDerivAt_const _ _)
    have e₂ : (fderiv ℝ Q p (0, 1, 0)).2.2 = 0 :=
      (e ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).unique (hasDerivAt_const _ _)
    have e₃ : HasDerivAt (fun t => u (p.1, t, p.2.2)) (fderiv ℝ Q p (0, 1, 0)).2.1 p.2.1 :=
      e ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))
    have e₄ : fderiv ℝ h p (0, 1, 0) = (fderiv ℝ Q p (0, 1, 0)).2.1 :=
      congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L (0, 1, 0))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp p hd).fderiv
    have h₀ : 0 ≤ (fderiv ℝ Q p (0, 1, 0)).2.1 := by
      rw [← e₃.deriv, ← derivWithin_of_isOpen isOpen_Ioo (hb p hp)]
      exact (hm _ hp.1 _ hp.2.2).derivWithin_nonneg
    rw [e₄]
    refine h₀.lt_of_ne' fun h₅ => ?_
    have hi : Injective (fderiv ℝ Q p) := by
      rw [← mfderiv_eq_fderiv]
      exact ((hQ p (hbN hp)).mfderivToContinuousLinearEquiv (by simp)).injective
    have := hi ((Prod.ext e₁ (Prod.ext h₅ e₂) : fderiv ℝ Q p (0, 1, 0) = 0).trans
      (map_zero (fderiv ℝ Q p)).symm)
    simp at this
  have hf : ContinuousOn (fun p => fderiv ℝ h p (0, 1, 0)) N := fun p hp =>
    (((hc p hp).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨η, hη, H⟩ := exists_wideBox_subset (hf.isOpen_inter_preimage hN isOpen_Ioi)
    fun p hp => ⟨hbN hp, hpos p hp⟩
  refine ⟨h, min η δ, lt_min hη hδ, IsHeight.mono ⟨fun p hp => (hc p (H hp).1).contDiffWithinAt,
    fun p hp => (H hp).2⟩ (min_le_left _ _), fun s hs t ht z hz => ?_⟩
  have := min_le_right η δ
  exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (hQu s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz)

/-- If the vertical lines of `A` run on those of an embedded box, then the heights in this box are
continuous. -/
theorem continuousOn_height {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A G : ℝ × ℝ × ℝ → Y}
    (hG : ContinuousOn G box) (hi : InjOn G box) (hA : ContinuousOn A box) {θ : ℝ × ℝ × ℝ → ℝ}
    (hθ : ∀ p ∈ box, θ p ∈ Icc (0 : ℝ) 1) (h : ∀ p ∈ box, A p = G (p.1, θ p, p.2.2)) :
    ContinuousOn θ box := by
  obtain ⟨Θ, hΘ⟩ := exists_continuous_height (K := box) (s := fun k => k.1.1)
    (z := fun k => k.1.2.2) (u := fun k => A k) hG hi (fun k => k.2.1) (fun k => k.2.2.2)
    (continuousOn_iff_continuous_domRestrict.1 hA) fun k => ⟨_, hθ k k.2, h k k.2⟩
  refine continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp Θ.continuous).congr fun k => ?_)
  exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (hi (show (k.1.1, (Θ k : ℝ), k.1.2.2) ∈ box from ⟨k.2.1, (Θ k).2, k.2.2.2⟩)
      (show (k.1.1, θ k, k.1.2.2) ∈ box from ⟨k.2.1, hθ k k.2, k.2.2.2⟩)
        ((hΘ k).symm.trans (h k k.2)))

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool}

/-- The part of an embedded box at given heights is an embedded box in the interior. -/
theorem isThick_heights {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f) {h : ℝ × ℝ × ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hh : IsHeight h η) (hm : ∀ p ∈ box, h p ∈ Ioo (0 : ℝ) 1) :
    IsThick W ∅ (f ∘ withHeight h) := by
  obtain ⟨δ, hδ, H⟩ := exists_wideBox_subset
    (hh.contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_wideBox η) isOpen_Ioo)
    fun p hp => ⟨box_subset_wideBox hη hp, hm p hp⟩
  refine isThick_withHeight hf hδ ⟨hh.contDiffOn.mono fun p hp => (H hp).1,
    fun p hp => hh.pos p (H hp).1⟩ fun i => .inl ⟨notMem_empty i, fun p hp => ?_⟩
  cases i
  exacts [(H hp).2.1, sub_pos.2 (H hp).2.2]

/-- **Heights in a shorter box.**  The vertical lines of the embedded box `A` run on those of `G`.
Heights in `G` that `A` reaches on all lines are heights in `A`. -/
theorem exists_isHeight_of_lines {A G : ℝ × ℝ × ℝ → W.W} (hA : IsThick W F A)
    {θ : ℝ × ℝ × ℝ → ℝ} (hθ : ContinuousOn θ box) (hAG : ∀ p ∈ box, A p = G (p.1, θ p, p.2.2))
    {a b : ℝ} (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, θ (s, 0, z) ≤ a)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, b ≤ θ (s, 1, z)) {h : ℝ × ℝ × ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hh : IsHeight h η) (hm : ∀ p ∈ box, h p ∈ Ioo a b)
    (hG : IsThick W ∅ (G ∘ withHeight h)) :
    ∃ (h' : ℝ × ℝ × ℝ → ℝ) (η' : ℝ), 0 < η' ∧ IsHeight h' η' ∧ (∀ p ∈ box, h' p ∈ Ioo (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-η') (1 + η'), ∀ z ∈ Icc (-1 : ℝ) 1,
        G (s, h (s, t, z), z) = A (s, h' (s, t, z), z) := by
  have hab : a < b := nonempty_Ioo.1 ⟨_, hm (0, 0, 0) (by norm_num [box])⟩
  have hθm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      StrictMonoOn (fun t => θ (s, t, z)) (Icc 0 1) := fun s hs z hz => by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
      ((ha s hs z hz).trans (hab.le.trans (hb s hs z hz)))
      (hθ.comp (by fun_prop) fun t ht => ⟨hs, ht, hz⟩) fun t ht t' ht' e => ?_
    have h₀ := hAG (s, t, z) ⟨hs, ht, hz⟩
    have e : θ (s, t, z) = θ (s, t', z) := e
    rw [e] at h₀
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hA.injOn_box ⟨hs, ht, hz⟩ ⟨hs, ht', hz⟩
      (h₀.trans (hAG (s, t', z) ⟨hs, ht', hz⟩).symm))
  have key : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2.2 ∈ Icc (-1 : ℝ) 1 → h p ∈ Ioo a b →
      ∃ u ∈ Ioo (0 : ℝ) 1, θ (p.1, u, p.2.2) = h p := fun p hs hz hp =>
    intermediate_value_Ioo (f := fun t => θ (p.1, t, p.2.2)) zero_le_one
      (hθ.comp (by fun_prop) fun t ht => ⟨hs, ht, hz⟩)
      ⟨(ha _ hs _ hz).trans_lt hp.1, hp.2.trans_le (hb _ hs _ hz)⟩
  choose! u hu hθu using key
  obtain ⟨δ, hδ, H⟩ := exists_wideBox_subset
    (hh.contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_wideBox η) isOpen_Ioo)
    fun p hp => ⟨box_subset_wideBox hη hp, hm p hp⟩
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-δ) (1 + δ), ∀ z ∈ Icc (-1 : ℝ) 1,
      (s, t, z) ∈ wideBox δ := fun s hs t ht z hz =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ht, by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨N, hN, hbN, hi, hl⟩ := exists_isLocalDiffeomorphAt hA
  obtain ⟨O, hO, hbO, -, hl'⟩ := exists_isLocalDiffeomorphAt hG
  have huN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-δ) (1 + δ), ∀ z ∈ Icc (-1 : ℝ) 1,
      (s, u (s, t, z), z) ∈ N ∧ G (s, h (s, t, z), z) = A (s, u (s, t, z), z) :=
    fun s hs t ht z hz => by
      have hp := (H (hw s hs t ht z hz)).2
      have hu := hu _ hs hz hp
      have hq : (s, u (s, t, z), z) ∈ box := ⟨hs, Ioo_subset_Icc_self hu, hz⟩
      refine ⟨hbN _ hq fun e _ he => ?_, ?_⟩
      · cases e
        exacts [hu.1.ne' he, hu.2.ne he]
      · rw [hAG _ hq, show θ (s, u (s, t, z), z) = h (s, t, z) from hθu _ hs hz hp]
  have hum : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      MonotoneOn (fun t => u (s, t, z)) (Ioo (-δ) (1 + δ)) := fun s hs z hz t ht t' ht' htt => by
    have hp := H (hw s hs t ht z hz)
    have hp' := H (hw s hs t' ht' z hz)
    refine ((hθm s hs z hz).le_iff_le (Ioo_subset_Icc_self (hu _ hs hz hp.2))
      (Ioo_subset_Icc_self (hu _ hs hz hp'.2))).1 ?_
    refine (hθu _ hs hz hp.2).trans_le (le_trans ?_ (hθu _ hs hz hp'.2).ge)
    exact (hh.strictMonoOn hp.1.1 hp.1.2.2).monotoneOn hp.1.2.1 hp'.1.2.1 htt
  obtain ⟨h', η', hη', hh', e⟩ := exists_isHeight hN hi hl hO (fun p hp => hbO p hp (by simp)) hl'
    hδ huN hum
  have h₂ := min_le_left η' δ
  have h₃ := min_le_right η' δ
  refine ⟨h', min η' δ, lt_min hη' hδ, hh'.mono h₂, fun p hp => ?_, fun s hs t ht z hz => ?_⟩
  · have hp' : p.2.1 ∈ Ioo (-η') (1 + η') := ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
    exact (e p.1 hp.1 p.2.1 hp' p.2.2 hp.2.2).symm ▸ hu p hp.1 hp.2.2 (hm p hp)
  · rw [e s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz]
    exact (huN s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz).2

end FurtherTheorems.GraphHQFT

end
