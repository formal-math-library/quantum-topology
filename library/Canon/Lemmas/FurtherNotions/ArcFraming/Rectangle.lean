/-
A rectangle about an arc which ends in two given framed points.
-/
import Canon.Lemmas.FurtherNotions.ArcFraming.Ends
import Canon.Lemmas.FurtherNotions.ArcFraming.Immersed
import Canon.Lemmas.FurtherNotions.ArcFraming.Middle
import Canon.Lemmas.Skein.Relative.EndNormal.Germ
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.Skein.Wall.StripSlice

/-!
# A rectangle about an arc with given ends

An arc of a three-manifold runs in the interior and ends in the centres of two framed points, where
it leaves the boundary strictly inwards. There is a smooth map of the rectangle `[0, 1] × [-1, 1]`
whose centre line is the arc and whose end lines are the framed points, and it is immersed along
these three lines. So it is the germ of a band about the arc, before it is narrowed.

At the two ends the map is the one of `FurtherNotions.ArcFraming.exists_endMap`, and between them it is
that of `FurtherNotions.ArcFraming.exists_immersed_along_arc`.

## Main results

* `FurtherNotions.ArcFraming.exists_rectangle`: the rectangle.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ArcFraming

open Skein Manifold FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A rectangle which ends in a regular arc, run through in either direction, has a nonzero
derivative along this end. -/
theorem mfderivWithin_end_ne_zero {a : ℝ × ℝ → W} {ζ : ℝ → W} {e : Bool}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a e (0, t) = ζ t) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I a bandRect (endFlip e (0, t)))
    (hζ : mfderivWithin 𝓘(ℝ, ℝ) I ζ (Icc (-1) 1) t ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a bandRect (endFlip e (0, t)) (0, 1) ≠ 0 := by
  intro h0
  refine hζ ?_
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ t : ℝ, endFlip e (0, t) = ((endFlip e (0, 0)).1, c * t) := by
    cases e
    · exact ⟨-1, fun t => by simp [endFlip]⟩
    · exact ⟨1, fun t => by simp [endFlip]⟩
  have hline : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => endFlip e (0, t))
      (Icc (-1) 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, c) : ℝ × ℝ)) := by
    have h1 : HasDerivAt (fun t : ℝ => (((endFlip e (0, 0)).1, c * t) : ℝ × ℝ)) (0, c) t := by
      have h2 : HasDerivAt (fun t : ℝ => c * t) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact (hasDerivAt_const t _).prodMk h2
    rw [funext hc]
    exact h1.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h1 := ha.hasMFDerivWithinAt.comp t hline fun t' ht' =>
    endFlip_mem ⟨left_mem_Icc.2 zero_le_one, ht'⟩
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) I ζ (Icc (-1) 1) t =
      mfderivWithin 𝓘(ℝ, ℝ) I (a ∘ fun t : ℝ => endFlip e (0, t)) (Icc (-1) 1) t :=
    mfderivWithin_congr (fun t' ht' => by rw [← h t' ht', endGerm_apply, Function.comp_apply])
      (by rw [← h t ht, endGerm_apply, Function.comp_apply])
  rw [h2, h1.mfderivWithin (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt]
  refine ContinuousLinearMap.ext_ring ?_
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] E,
      D = mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a bandRect (endFlip e (0, t)) := ⟨_, rfl⟩
  rw [← hD] at h0 ⊢
  show D ((1 : ℝ) • ((0, c) : ℝ × ℝ)) = 0
  rw [one_smul, show ((0, c) : ℝ × ℝ) = c • (0, 1) by simp, map_smul]
  exact smul_eq_zero.2 (Or.inr h0)

/-- A parameter on the centre line or on the end lines of a rectangle is an inner point of the
centre line or a point of one of the two end lines. -/
theorem eq_or_exists_endFlip_of_mem_rectNear {q : ℝ × ℝ} (hq : q ∈ rectNear 0 0) :
    q.1 ∈ Ioo (0 : ℝ) 1 ∧ q = (q.1, 0) ∨ ∃ e, ∃ t ∈ Icc (-1 : ℝ) 1, q = endFlip e (0, t) := by
  by_cases h : ∃ e, (endFlip e q).1 = 0
  · obtain ⟨e, he⟩ := h
    exact Or.inr ⟨e, (endFlip e q).2, (endFlip_mem hq.1).2, by
      rw [← he, Prod.mk.eta, endFlip_endFlip]⟩
  · push Not at h
    have h1 : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1.1.lt_of_ne (h false).symm,
      hq.1.1.2.lt_of_ne fun h' => h true (sub_eq_zero.2 h'.symm)⟩
    refine Or.inl ⟨h1, Prod.ext rfl (abs_nonpos_iff.1 (hq.2.resolve_right ?_))⟩
    rw [sub_zero, not_or, not_le, not_le]
    exact h1

variable [IsManifold I ∞ W] [T2Space W]

/-- **A rectangle about an arc with given ends.** Let `g` be an arc of a three-manifold which runs
in the interior with nonzero velocity and leaves the boundary strictly inwards at its two ends, the
centres of the regular intervals `ζ false` and `ζ true` of the boundary. There is a smooth map `a`
of the rectangle `[0, 1] × [-1, 1]` whose centre line is `g` and whose end lines are these
intervals, the first of them run through backwards. It is immersed along the centre line and the end
lines, leaves the boundary strictly inwards, and near the ends it maps the points off the end lines
to the interior. -/
theorem exists_rectangle (hE : Module.finrank ℝ E = 3) {g : ℝ → W}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I g s ≠ 0)
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (g s)) {ζ : Bool → ℝ → W}
    (hζ : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (ζ e) (Icc (-1) 1))
    (hζr : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (ζ e) (Icc (-1) 1) t ≠ 0)
    (hζb : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, ζ e t ∈ I.boundary W)
    (h0 : ∀ e, ζ e 0 = g (endFlip e (0, 0)).1)
    (hin : ∀ e f, IsSupportFunction I univ (ζ e 0) f →
      0 < derivWithin (fun s => f (g (endFlip e (s, 0)).1)) (Icc 0 1) 0) :
    ∃ a : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect ∧
      (∀ s ∈ Icc (0 : ℝ) 1, a (s, 0) = g s) ∧
      (∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a e (0, t) = ζ e t) ∧
      (∀ q ∈ rectNear 0 0, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a bandRect q)) ∧
      LeavesInwards I univ (fun _ : Fin 1 => a) ∧
      ∃ η > 0, ∀ q ∈ bandRect, q.1 ∈ Ioo (0 : ℝ) 1 → q.1 < η ∨ 1 - η < q.1 →
        I.IsInteriorPoint (a q) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hflip : ∀ e, ContDiff ℝ ∞ fun s : ℝ => (endFlip e (s, 0)).1 := fun e => by
    cases e
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hflip01 : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (endFlip e (s, 0)).1 ∈ Icc (0 : ℝ) 1 := fun e s hs => by
    cases e
    · exact hs
    · exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hflip01' : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (endFlip e (s, 0)).1 ∈ Ioo (0 : ℝ) 1 := fun e s hs => by
    cases e
    · exact hs
    · exact ⟨sub_pos.2 hs.2, sub_lt_self _ hs.1⟩
  choose A hAs hA0 hAg hA3 hAi hAin using fun e => exists_endMap (ζ := ζ e)
    (g := fun s => g (endFlip e (s, 0)).1) (hζ e)
    (hg.comp (hflip e).contMDiff.contMDiffOn (hflip01 e)) (h0 e)
    (fun s hs => hint _ (hflip01' e s hs)) (fun f hf => hin e f (h0 e ▸ hf))
  -- the rectangle at both ends, with the arc in the middle
  set a₀ : ℝ × ℝ → W := fun q => if q.1 < 1 / 2 then A false (endFlip false q) else
    A true (endFlip true q) with ha₀
  have ha₀A : ∀ e q, (endFlip e q).1 < 2 / 3 → a₀ q = A e (endFlip e q) := by
    intro e q hq
    have h1 : 1 / 3 ≤ q.1 → A false (endFlip false q) = g q.1 := hA3 false (endFlip false q)
    have h2 : q.1 ≤ 2 / 3 → A true (endFlip true q) = g q.1 := fun h => by
      rw [hA3 true (endFlip true q) (show 1 / 3 ≤ 1 - q.1 by linarith)]
      show g (1 - (1 - q.1)) = g q.1
      rw [sub_sub_cancel]
    simp only [ha₀]
    cases e
    · have hq' : q.1 < 2 / 3 := hq
      split_ifs with h
      · rfl
      · rw [h1 (by linarith), h2 hq'.le]
    · have hq' : 1 - q.1 < 2 / 3 := hq
      split_ifs with h
      · rw [h1 (by linarith), h2 (by linarith)]
      · rfl
  have hex : ∀ q : ℝ × ℝ, ∃ e, (endFlip e q).1 < 2 / 3 := fun q => by
    by_cases h : q.1 < 2 / 3
    · exact ⟨false, h⟩
    · exact ⟨true, show 1 - q.1 < 2 / 3 by linarith⟩
  have ha₀s : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a₀ bandRect := by
    intro q hq
    obtain ⟨e, he⟩ := hex q
    have hfs : ContDiff ℝ ∞ (endFlip e) := contDiff_endFlip e
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => A e (endFlip e q)) bandRect :=
      (hAs e).comp hfs.contMDiff.contMDiffOn fun q hq => endFlip_mem hq
    have h2 : {p | (endFlip e p).1 < 2 / 3} ∈ 𝓝 q :=
      (isOpen_lt (continuous_fst.comp hfs.continuous) continuous_const).mem_nhds he
    refine (h1 q hq).congr_of_eventuallyEq ?_ (ha₀A e q he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with p hp
    exact ha₀A e p hp
  -- the properties of the ends
  have key : ∀ a : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect →
      ∀ δ > 0, (∀ e, ∀ q : ℝ × ℝ, q.1 < δ → endGerm a e q = A e q) →
      (∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a e (0, t) = ζ e t) ∧
      LeavesInwards I univ (fun _ : Fin 1 => a) ∧ ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a bandRect (endFlip e (0, t))) := by
    intro a ha δ hδ haA
    have h1 : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a e (0, t) = ζ e t := fun e t ht => by
      rw [haA e (0, t) hδ, hA0 e t ht]
    have h2 : LeavesInwards I univ (fun _ : Fin 1 => a) := by
      intro _ e t ht f hf
      rw [h1 e t ht] at hf
      refine (hAin e t ht f hf).trans_eq (Filter.EventuallyEq.derivWithin_eq ?_ ?_).symm
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s hs
        rw [haA e (s, t) hs]
      · rw [haA e (0, t) hδ]
    refine ⟨h1, h2, fun e t ht => ?_⟩
    have hq : endFlip e (0, t) ∈ bandRect := endFlip_mem ⟨left_mem_Icc.2 zero_le_one, ht⟩
    refine h2.injective_mfderivWithin (fun _ => ha) (j := 0) hq ?_ (fun t' ht' => ?_)
      (mfderivWithin_end_ne_zero (h1 e) ht ((ha _ hq).mdifferentiableWithinAt (by simp))
        (hζr e t ht))
    · cases e
      · exact Or.inl rfl
      · exact Or.inr (sub_zero 1)
    · cases e
      · have h3 := h1 false (-t') ⟨neg_le_neg ht'.2, neg_le.1 ht'.1⟩
        rw [endGerm_false, neg_neg] at h3
        show a (0, t') ∈ _
        rw [h3]
        exact hζb false _ ⟨neg_le_neg ht'.2, neg_le.1 ht'.1⟩
      · show endGerm a true (0, t') ∈ _
        rw [h1 true t' ht']
        exact hζb true t' ht'
  have ha₀E : ∀ e, ∀ q : ℝ × ℝ, q.1 < 2 / 3 → endGerm a₀ e q = A e q := fun e q hq => by
    rw [endGerm_apply, ha₀A e _ (by rwa [endFlip_endFlip]), endFlip_endFlip]
  obtain ⟨-, -, hinj₀⟩ := key a₀ ha₀s (2 / 3) (by norm_num) ha₀E
  have hD : UniqueDiffOn ℝ bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnhds : ∀ s ∈ Ioo (0 : ℝ) 1, bandRect ∈ 𝓝 ((s, 0) : ℝ × ℝ) := fun s hs =>
    prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  have hzero : ∀ e s, endFlip e (s, 0) = ((endFlip e (s, 0)).1, 0) := fun e s => by
    cases e
    · exact Prod.ext rfl neg_zero
    · rfl
  -- the rectangle is immersed along the arc near the ends
  obtain ⟨η, hη, himm⟩ : ∃ η > 0, ∀ s ∈ Ioo (0 : ℝ) 1, s < η ∨ 1 - η < s →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a₀ (s, 0)) := by
    obtain ⟨η, hη, h1⟩ := KRel.exists_pos_forall_injective_mfderivWithin_slice_prod (P := ℝ) hD
      (Φ := fun x => a₀ x.2) (ha₀s.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
      (K₀ := {0} ×ˢ range fun e => endFlip e (0, 0))
      (isCompact_singleton.prod (Set.finite_range _).isCompact)
      (fun x ⟨_, e, he⟩ => ⟨mem_univ _, he ▸ endFlip_mem ⟨left_mem_Icc.2 zero_le_one, h00⟩⟩)
      fun x ⟨_, e, he⟩ => he ▸ hinj₀ e 0 h00
    refine ⟨η, hη, fun s hs hsη => ?_⟩
    rw [← mfderivWithin_of_mem_nhds (hnhds s hs)]
    refine h1 (0, (s, 0)) ⟨Metric.mem_thickening_iff.2 ?_, mem_univ _, mem_of_mem_nhds (hnhds s hs)⟩
    have hd : ∀ u : ℝ, dist ((0 : ℝ), (s, (0 : ℝ))) (0, (u, 0)) = |s - u| := fun u => by
      simp [Prod.dist_eq, Real.dist_eq]
    rcases hsη with h | h
    · refine ⟨(0, endFlip false (0, 0)), ⟨rfl, false, rfl⟩, ?_⟩
      rw [hzero, hd]
      show |s - 0| < η
      rwa [sub_zero, abs_of_pos hs.1]
    · refine ⟨(0, endFlip true (0, 0)), ⟨rfl, true, rfl⟩, ?_⟩
      rw [hzero, hd]
      show |s - (1 - 0)| < η
      rw [sub_zero, abs_sub_comm, abs_of_pos (sub_pos.2 hs.2)]
      linarith
  have ha₀g : ∀ s ∈ Icc (0 : ℝ) 1, a₀ (s, 0) = g s := fun s hs => by
    obtain ⟨e, he⟩ := hex (s, 0)
    have h1 : ((endFlip e ((endFlip e (s, 0)).1, 0)).1) = s := by
      rw [← hzero, endFlip_endFlip]
    rw [ha₀A e _ he, hzero, hAg e _ (hflip01 e s hs), h1]
  obtain ⟨a, ha, hag, haimm, δ, hδ, haa₀⟩ := exists_immersed_along_arc hE hg hreg hint ha₀s ha₀g hη
    himm
  have haA : ∀ e, ∀ q : ℝ × ℝ, q.1 < min δ (2 / 3) → endGerm a e q = A e q := fun e q hq => by
    rw [← ha₀E e q (hq.trans_le (min_le_right _ _)), endGerm_apply, endGerm_apply]
    refine haa₀ _ ?_
    have h1 : q.1 < δ := hq.trans_le (min_le_left _ _)
    cases e
    · exact Or.inl h1
    · exact Or.inr (sub_lt_sub_left h1 1)
  obtain ⟨hζ', hleave, hinj⟩ := key a ha (min δ (2 / 3)) (lt_min hδ (by norm_num)) haA
  refine ⟨a, ha, hag, hζ', fun q hq => ?_, hleave, min δ (2 / 3), lt_min hδ (by norm_num),
    fun q hq hq01 hqδ => ?_⟩
  · rcases eq_or_exists_endFlip_of_mem_rectNear hq with ⟨h1, h2⟩ | ⟨e, t, ht, rfl⟩
    · rw [h2, mfderivWithin_of_mem_nhds (hnhds _ h1)]
      exact haimm _ h1
    · exact hinj e t ht
  · obtain ⟨e, he⟩ : ∃ e, (endFlip e q).1 < min δ (2 / 3) := by
      rcases hqδ with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, show 1 - q.1 < _ by linarith⟩
    have h1 := haA e _ he
    rw [endGerm_apply, endFlip_endFlip] at h1
    rw [h1]
    refine hAi e _ (endFlip_mem hq) ?_
    cases e
    · exact hq01
    · exact ⟨sub_pos.2 hq01.2, sub_lt_self _ hq01.1⟩

end FurtherNotions.ArcFraming
