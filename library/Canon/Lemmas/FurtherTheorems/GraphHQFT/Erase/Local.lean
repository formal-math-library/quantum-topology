/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Join
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# Thick boxes near their points

An injective map of the box embeds it as a thickened stratum if it embeds a neighbourhood of each
point of the box.  At points off the boundary this means that it is a local diffeomorphism there
and has the orientation of thickened strata.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsThickOn`: the map embeds a part of space.
* `FurtherTheorems.GraphHQFT.IsRegularAt`: the map is a local diffeomorphism at a point, with the
  orientation of thickened strata.

## Main results

* `FurtherTheorems.GraphHQFT.isThick_of_nhds`: the local criterion.
* `FurtherTheorems.GraphHQFT.IsThickOn.comp`: embeddings in other coordinates.
* `FurtherTheorems.GraphHQFT.exists_isRegularAt`: thick boxes are regular off the boundary.
* `FurtherTheorems.GraphHQFT.exists_join_isRegularAt`: joining keeps regularity.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within couponOrientation mem_interior_within
  uniqueMDiffOn_within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f g : ℝ × ℝ × ℝ → W.W}

/-- The map `f` embeds the part of `U` not beyond the levels in `F` as a thick box. -/
def IsThickOn (W : HQFT.Cobordism.{0} 2) (F : Set Bool) (f : ℝ × ℝ × ℝ → W.W)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (U ∩ within F) ∧ InjOn f (U ∩ within F) ∧
    ∀ p ∈ U ∩ within F,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p) ∧
      (f p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ e ∈ F, p.2.1 = level e) ∧
      (f p ∈ (𝓡∂ (2 + 1)).interior W.W →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
          (-W.orientation.toOrientation) f p)

theorem isClosed_within (F : Set Bool) : IsClosed (within F) := by
  have h : within F = (⋂ _ : false ∈ F, {p | 0 ≤ p.2.1}) ∩ ⋂ _ : true ∈ F, {p | p.2.1 ≤ 1} := by
    ext p
    simp [within]
  rw [h]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))

/-- A map that is injective on a compact set and embeds the space near each of its points embeds it
near this set. -/
theorem exists_isThickOn_of_nhds {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKF : K ⊆ within F)
    (hi : InjOn f K) (h : ∀ p ∈ K, ∃ U ∈ 𝓝 p, IsThickOn W F f U) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ IsThickOn W F f O := by
  choose! U hU hf using h
  obtain ⟨t, ht, htb, hti⟩ := InjOn.exists_isOpen_superset (f := fun p : within F => f p)
    (s := Subtype.val ⁻¹' K) (fun p hp q hq e => Subtype.ext (hi hp hq e))
    ((isClosed_within F).isClosedEmbedding_subtypeVal.isCompact_preimage hK)
    (fun p hp => (continuousWithinAt_iff_continuousAt_domRestrict f p.2).1 <|
      (continuousWithinAt_inter (hU p hp)).1 <| inter_comm _ _ ▸
        (hf p hp).1.continuousOn p ⟨mem_of_mem_nhds (hU p hp), p.2⟩)
    fun p hp => ⟨Subtype.val ⁻¹' U p,
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hU p hp), fun q hq q' hq' e =>
          Subtype.ext ((hf p hp).2.1 ⟨hq, q.2⟩ ⟨hq', q'.2⟩ e)⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 ht
  refine ⟨O ∩ ⋃ p ∈ K, interior (U p), hO.inter (isOpen_biUnion fun _ _ => isOpen_interior),
    fun p hp => ⟨htb (a := ⟨p, hKF hp⟩) hp,
      mem_biUnion hp (mem_interior_iff_mem_nhds.2 (hU p hp))⟩, ?_, ?_, ?_⟩
  · rintro q ⟨⟨-, hq⟩, hqF⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
    refine ((hf p hp).1 q ⟨interior_subset hqp, hqF⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hqp))
      (mem_of_superset self_mem_nhdsWithin inter_subset_right)
  · rintro q ⟨⟨hq, -⟩, hqF⟩ q' ⟨⟨hq', -⟩, hqF'⟩ e
    exact congrArg Subtype.val (@hti ⟨q, hqF⟩ hq ⟨q', hqF'⟩ hq' e)
  · rintro q ⟨⟨-, hq⟩, hqF⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
    exact (hf p hp).2.2 q ⟨interior_subset hqp, hqF⟩

/-- An injective map that embeds the box near each of its points embeds it. -/
theorem isThick_of_nhds (hi : InjOn f box) (h : ∀ p ∈ box, ∃ U ∈ 𝓝 p, IsThickOn W F f U) :
    IsThick W F f :=
  exists_isThickOn_of_nhds isCompact_box (box_subset_within F) hi h

/-- **Other coordinates**: a map `A` of space that preserves the orientation makes an embedding of
another one, if the levels in `F'` go to those in `F`. -/
theorem IsThickOn.comp {N V : Set (ℝ × ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsThickOn W F f N) (hN : IsOpen N) (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
    (hAi : InjOn A V) (hAd : ∀ p ∈ V, 0 < (fderiv ℝ A p).det)
    (hw : ∀ p ∈ V ∩ within F', A p ∈ within F ∧
      ((∃ e ∈ F, (A p).2.1 = level e) ↔ ∃ e ∈ F', p.2.1 = level e)) :
    IsThickOn W F' (f ∘ A) (V ∩ A ⁻¹' N) := by
  obtain ⟨hs, hi, H⟩ := h
  have hO : IsOpen (V ∩ A ⁻¹' N) := hA.continuousOn.isOpen_inter_preimage hV hN
  have hm : MapsTo A (V ∩ A ⁻¹' N ∩ within F') (N ∩ within F) :=
    fun p hp => ⟨hp.1.2, (hw p ⟨hp.1.1, hp.2⟩).1⟩
  have hAm : ∀ p ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) A p := fun p hp =>
    ((hA.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt
  refine ⟨hs.comp (hA.contMDiffOn.mono fun p hp => hp.1.1) hm,
    hi.comp (hAi.mono fun p hp => hp.1.1) hm, fun p hp => ?_⟩
  obtain ⟨hi', hb', ho'⟩ := H _ (hm hp)
  have hnN : N ∈ 𝓝 (A p) := hN.mem_nhds hp.1.2
  refine ⟨?_, hb'.trans (hw p ⟨hp.1.1, hp.2⟩).2, fun hpi => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (V ∩ A ⁻¹' N ∩ within F') p := by
      rw [inter_comm]
      exact (uniqueMDiffOn_within F').inter hO p ⟨hp.2, hp.1⟩
    have h₁ := mfderivWithin_comp p ((hs _ (hm hp)).mdifferentiableWithinAt (by simp))
      (hAm p hp.1.1).mdifferentiableWithinAt hm hu
    rw [inter_comm, mfderivWithin_inter (hO.mem_nhds hp.1), inter_comm N,
      mfderivWithin_inter hnN] at h₁
    rw [h₁]
    refine hi'.comp ?_
    rw [inter_comm, mfderivWithin_eq_mfderiv hu (hAm p hp.1.1), mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (hAd p hp.1.1).ne').injective
  · have hq : A p ∈ interior (within F) :=
      mem_interior_within (hm hp).2 fun e he h => by
        rw [← ModelWithCorners.compl_boundary] at hpi
        exact hpi (hb'.2 ⟨e, he, h⟩)
    refine (ho' hpi).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hAd p hp.1.1)) ?_
      (hAm p hp.1.1)
    exact ((hs _ (hm hp)).contMDiffAt
      (Filter.inter_mem hnN (mem_interior_iff_mem_nhds.1 hq))).mdifferentiableAt (by simp)

/-- A map that agrees near a point with another one that embeds a neighbourhood of it, where both
have the same levels on the boundary, embeds a neighbourhood of this point. -/
theorem exists_isThickOn_congr {p : ℝ × ℝ × ℝ} (hg : ∃ U ∈ 𝓝 p, IsThickOn W F' g U)
    (hp : p.2.1 ∈ Icc (0 : ℝ) 1) (hfg : f =ᶠ[𝓝 p] g)
    (hF : ∀ e, p.2.1 = level e → (e ∈ F ↔ e ∈ F')) : ∃ U ∈ 𝓝 p, IsThickOn W F f U := by
  obtain ⟨U, hU, hs, hi, H⟩ := hg
  set V : Set (ℝ × ℝ × ℝ) :=
    {q | (p.2.1 ≠ 0 → 0 < q.2.1) ∧ (p.2.1 ≠ 1 → q.2.1 < 1)}
  have hV : V ∈ 𝓝 p := by
    have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    refine inter_mem (f := 𝓝 p) (s := {q | p.2.1 ≠ 0 → 0 < q.2.1})
      (t := {q | p.2.1 ≠ 1 → q.2.1 < 1}) ?_ ?_
    · by_cases h : p.2.1 = 0
      · exact mem_of_superset univ_mem fun q _ h' => (h' h).elim
      · exact mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds (hp.1.lt_of_ne' h))
          fun q hq _ => hq
    · by_cases h : p.2.1 = 1
      · exact mem_of_superset univ_mem fun q _ h' => (h' h).elim
      · exact mem_of_superset ((isOpen_Iio.preimage hc).mem_nhds (hp.2.lt_of_ne h))
          fun q hq _ => hq
  have hw : ∀ q ∈ V, q ∈ within F ↔ q ∈ within F' := by
    rintro q ⟨h₀, h₁⟩
    refine and_congr ?_ ?_
    · by_cases h : p.2.1 = 0
      · rw [hF false h]
      · exact iff_of_true (fun _ => (h₀ h).le) fun _ => (h₀ h).le
    · by_cases h : p.2.1 = 1
      · rw [hF true h]
      · exact iff_of_true (fun _ => (h₁ h).le) fun _ => (h₁ h).le
  have hl : ∀ q ∈ V, (∃ e ∈ F, q.2.1 = level e) ↔ ∃ e ∈ F', q.2.1 = level e := by
    rintro q ⟨h₀, h₁⟩
    refine exists_congr fun e => and_congr_left fun hq => ?_
    by_cases h : p.2.1 = level e
    · exact hF e h
    · cases e
      exacts [((h₀ h).ne' hq).elim, ((h₁ h).ne hq).elim]
  refine ⟨U ∩ (interior V ∩ {q | f =ᶠ[𝓝 q] g}), inter_mem hU
    (inter_mem (interior_mem_nhds.2 hV) hfg.eventually_nhds), ?_, ?_, ?_⟩
  · exact (hs.mono fun q hq => ⟨hq.1.1, (hw q (interior_subset hq.1.2.1)).1 hq.2⟩).congr
      fun q hq => hq.1.2.2.self_of_nhds
  · rintro q ⟨⟨hqU, hqV, hq⟩, hqF⟩ q' ⟨⟨hqU', hqV', hq'⟩, hqF'⟩ e
    exact hi ⟨hqU, (hw q (interior_subset hqV)).1 hqF⟩
      ⟨hqU', (hw q' (interior_subset hqV')).1 hqF'⟩
      (hq.self_of_nhds.symm.trans (e.trans hq'.self_of_nhds))
  · rintro q ⟨⟨hqU, hqV, hq⟩, hqF⟩
    have hqV' := interior_subset hqV
    obtain ⟨h₁, h₂, h₃⟩ := H q ⟨hqU, (hw q hqV').1 hqF⟩
    have e : f q = g q := hq.self_of_nhds
    refine ⟨?_, by rw [e, h₂, hl q hqV'], fun hb => ?_⟩
    · have hd := ((hq.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (I' := 𝓡∂ (2 + 1)) (s := within F) e).trans (mfderivWithin_congr_set
          (eventuallyEq_set.2 (mem_of_superset (isOpen_interior.mem_nhds hqV) fun r hr =>
            hw r (interior_subset hr))))
      exact (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
        Function.Injective L) hd).mpr h₁
    · exact (h₃ (e ▸ hb)).congr_of_eventuallyEq hq.symm

/-- A map that agrees with a thick box near one of its points, at which both have the same levels on
the boundary, embeds a neighbourhood of this point. -/
theorem exists_nhds_of_isThick (hg : IsThick W F' g) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hfg : f =ᶠ[𝓝 p] g) (hF : ∀ e, p.2.1 = level e → (e ∈ F ↔ e ∈ F')) :
    ∃ U ∈ 𝓝 p, IsThickOn W F f U := by
  obtain ⟨U, hU, hbU, h⟩ := hg
  exact exists_isThickOn_congr ⟨U, hU.mem_nhds (hbU hp), h⟩ hp.2.1 hfg hF

/-- The map `f` is a local diffeomorphism at `p` with the orientation of thickened strata. -/
def IsRegularAt (f : ℝ × ℝ × ℝ → W.W) (p : ℝ × ℝ × ℝ) : Prop :=
  IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
      (-W.orientation.toOrientation) f p

theorem IsRegularAt.congr {p : ℝ × ℝ × ℝ} (h : IsRegularAt f p) (e : g =ᶠ[𝓝 p] f) :
    IsRegularAt g p :=
  ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.1 e.symm,
    h.2.congr_of_eventuallyEq e.symm⟩

/-- The composite of a regular map with an orientation preserving map of space. -/
theorem IsRegularAt.comp {p : ℝ × ℝ × ℝ} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsRegularAt f (A p))
    (hA : ContDiff ℝ ∞ A) (hd : 0 < (fderiv ℝ A p).det) : IsRegularAt (f ∘ A) p := by
  have ho := Manifold.Orientation.preservesAt_ofModel_of_det_pos couponOrientation hd
  exact ⟨IsLocalDiffeomorphAt.comp (hf := ho.isLocalDiffeomorphAt
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hA.contMDiff.contMDiffAt))
      (hg := h.1), h.2.comp ho (h.1.contMDiffAt.mdifferentiableAt (by simp))
        (hA.contMDiff.mdifferentiableAt (by simp))⟩

/-- A map that is regular at a point off the levels in `F` embeds a neighbourhood of it. -/
theorem IsRegularAt.exists_nhds_of_ne {p : ℝ × ℝ × ℝ} (hf : IsRegularAt f p)
    (hp : ∀ e ∈ F, p.2.1 ≠ level e) : ∃ U ∈ 𝓝 p, IsThickOn W F f U := by
  obtain ⟨hf, ho⟩ := hf
  have hl : ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q := by
    obtain ⟨Φ, hp, hΦ⟩ := hf
    exact mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩
  have ht : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ e ∈ F, q.2.1 ≠ level e :=
    eventually_all.2 fun e => eventually_imp_distrib_left.2 fun he =>
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).continuousAt.eventually_ne (hp e he)
  have ho := ho.eventually (hf.contMDiffAt.of_le (by simp))
  obtain ⟨Φ, hp, hΦ⟩ := hf
  refine ⟨Φ.source ∩ {q | (IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q ∧
    ∀ e ∈ F, q.2.1 ≠ level e) ∧ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      couponOrientation).PreservesAt (-W.orientation.toOrientation) f q},
        inter_mem (Φ.open_source.mem_nhds hp) ((hl.and ht).and ho), ?_, ?_, ?_⟩
  · exact fun q hq => hq.1.2.1.1.contMDiffAt.contMDiffWithinAt
  · rintro q ⟨⟨hq, -⟩, -⟩ q' ⟨⟨hq', -⟩, -⟩ e
    exact Φ.injOn hq hq' (by rwa [← hΦ hq, ← hΦ hq'])
  · rintro q ⟨⟨-, ⟨hq, hlevel⟩, hqo⟩, hqF⟩
    have hb := (hq.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hi : f q ∈ (𝓡∂ (2 + 1)).interior W.W :=
      hq.contMDiffAt.mdifferentiableAt (by simp) |>.isInteriorPoint_of_surjective_mfderiv hb.2
        BoundarylessManifold.isInteriorPoint
    refine ⟨?_, iff_of_false ?_ fun ⟨e, he, h⟩ => hlevel e he h, fun _ => hqo⟩
    · rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
        (mem_interior_within hqF hlevel))]
      exact hb.1
    · rw [← ModelWithCorners.compl_interior]
      exact fun h => h hi

/-- A map that is regular at a point between the levels embeds a neighbourhood of it. -/
theorem IsRegularAt.exists_nhds {p : ℝ × ℝ × ℝ} (hf : IsRegularAt f p) (hp : p.2.1 ∈ Ioo 0 1) :
    ∃ U ∈ 𝓝 p, IsThickOn W F f U :=
  hf.exists_nhds_of_ne fun
    | false, _ => hp.1.ne'
    | true, _ => hp.2.ne

/-- A thick box is regular and injective a little beyond those of its levels that are not on the
boundary. -/
theorem exists_isRegularAt (hf : IsThick W F f) : ∃ η > 0,
    let S := {p ∈ column | (p.2.1 ∈ Ioo (-η) (1 + η)) ∧ (false ∈ F → 0 < p.2.1) ∧
      (true ∈ F → p.2.1 < 1)}
    InjOn f S ∧ ∀ p ∈ S, IsRegularAt f p := by
  obtain ⟨U, hU, hbU, hs, hi, H⟩ := hf
  obtain ⟨η, hη, hηU⟩ := isCompact_box.exists_thickening_subset_open hU hbU
  have hS : ∀ p ∈ column, p.2.1 ∈ Ioo (-η) (1 + η) → p ∈ U := fun p hp ht => by
    refine hηU (Metric.mem_thickening_iff.2 ⟨(p.1, max 0 (min p.2.1 1), p.2.2),
      ⟨hp.1, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, hp.2.2⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    refine max_lt hη (max_lt (abs_lt.2 ?_) hη)
    rcases le_total p.2.1 0 with h | h
    · rw [min_eq_left (h.trans zero_le_one), max_eq_left h]
      constructor <;> linarith [ht.1]
    rcases le_total p.2.1 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      constructor <;> linarith
    · rw [min_eq_right h', max_eq_right zero_le_one]
      constructor <;> linarith [ht.2]
  have hw : ∀ {p : ℝ × ℝ × ℝ}, (false ∈ F → 0 < p.2.1) → (true ∈ F → p.2.1 < 1) →
      p ∈ interior (within F) := fun h₀ h₁ =>
    mem_interior_within ⟨fun h => (h₀ h).le, fun h => (h₁ h).le⟩ fun
      | false, h => (h₀ h).ne'
      | true, h => (h₁ h).ne
  refine ⟨η, hη, fun p hp q hq => hi ⟨hS p hp.1 hp.2.1, interior_subset (hw hp.2.2.1 hp.2.2.2)⟩
    ⟨hS q hq.1 hq.2.1, interior_subset (hw hq.2.2.1 hq.2.2.2)⟩, fun p hp => ?_⟩
  have hp : p ∈ U ∩ interior (within F) := ⟨hS p hp.1 hp.2.1, hw hp.2.2.1 hp.2.2.2⟩
  have hc : ∀ q ∈ U ∩ interior (within F), ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f q :=
    fun q hq => (hs q ⟨hq.1, interior_subset hq.2⟩).contMDiffAt
      (inter_mem (hU.mem_nhds hq.1) (mem_interior_iff_mem_nhds.1 hq.2))
  obtain ⟨h₁, -, h₃⟩ := H p ⟨hp.1, interior_subset hp.2⟩
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hp.2)] at h₁
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
  have hb : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p) :=
    ⟨h₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
        (by rw [finrank_space]; simp)).1 h₁⟩
  exact ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (mem_of_superset ((hU.inter isOpen_interior).mem_nhds hp) hc) hb,
    h₃ (((hc p hp).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv hb.2
      BoundarylessManifold.isInteriorPoint)⟩

/-- Two maps that are regular on a slab and agree there are joined along it to a map that is regular
on it. -/
theorem exists_join_isRegularAt {a b : ℝ} (hab : a < b) (hf : ∀ p ∈ slab a b, IsRegularAt f p)
    (hg : ∀ p ∈ slab a b, IsRegularAt g p) (hfg : EqOn f g (slab a b)) (hi : InjOn g (slab a b)) :
    ∃ h : ℝ × ℝ × ℝ → W.W, EqOn h f (slab a b) ∧ (∀ p ∈ slab a b, IsRegularAt h p) ∧
      (∀ p ∈ column, b ≤ p.2.1 → h =ᶠ[𝓝 p] f) ∧ ∀ p ∈ column, p.2.1 ≤ a → h =ᶠ[𝓝 p] g := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_join hab (fun p hp => (hf p hp).1) (fun p hp => (hg p hp).1)
    hfg hi
  refine ⟨h, h₁, fun p hp => ⟨h₂ p hp, ?_⟩, h₃, h₄⟩
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (h₂ p hp) (closure_mono (fun q hq => ?_) (slab_subset_closure_interior hab hp))
  exact (hf q (interior_subset hq)).2.congr_of_eventuallyEq
    (mem_of_superset (isOpen_interior.mem_nhds hq) fun q' hq' => (h₁ (interior_subset hq')).symm)

end FurtherTheorems.GraphHQFT

end
