/-
Framed curves along the presentations of a tangle of bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CoreBands
import Canon.Lemmas.Skein.RibbonSurgery.RectEndGerm
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.ArcMatching
import Canon.Lemmas.Skein.Wall.ArcReparam

/-!
# Framed curves along the presentations of a tangle of bands

A tangle of bands is a set of points, which is presented by many systems of bands.  The stated
tangles of the proofs run along the core lines of some of these systems.  Here every presentation of
such a tangle is changed next to the ends of its arcs until it has a stated tangle along it: there
the core lines are moved in the bands to points where the bands enter the surface transversally.

## Main results

* `Published2.Links.StatedTangle.bandVel_ne_zero_of_eq`: whether a band enters the surface
  transversally at a point does not depend on the presentation.
* `Published2.Links.StatedTangle.exists_isBandsOf_core`: the stated tangle along a presentation.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-- The map which moves the middle of the segment `{t} × [-1, 1]` to the height `u t` is a change
of parameters of the rectangle. -/
theorem isRectReparam_shift {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |u t| < 1) :
    IsRectReparam fun p : ℝ × ℝ => (p.1, (p.2 + u p.1) / (1 + u p.1 * p.2)) := by
  have hden : ∀ p ∈ bandRect, 0 < 1 + u p.1 * p.2 := fun p hp => by
    have h1 := abs_lt.1 (h p.1 hp.1)
    have h2 := hp.2
    rcases le_total p.2 0 with h3 | h3
    · nlinarith [mul_nonneg (sub_pos.2 h1.2).le (neg_nonneg.2 h3), h2.1]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ u p.1 + 1) h3, h2.2]
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (p.2 + u p.1) / (1 + u p.1 * p.2)) with hFdef
  have hF : ContDiffOn ℝ ∞ F bandRect :=
    contDiff_fst.contDiffOn.prodMk (ContDiffOn.div (by fun_prop) (by fun_prop)
      fun p hp => (hden p hp).ne')
  have hd : ∀ p ∈ bandRect, HasFDerivWithinAt F (fderivWithin ℝ F bandRect p) bandRect p :=
    fun p hp => (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hfst : ∀ p ∈ bandRect, ∀ v, (fderivWithin ℝ F bandRect p v).1 = v.1 := fun p hp v =>
    DFunLike.congr_fun ((Skein.uniqueDiffOn_bandRect p hp).eq
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt p (hd p hp))
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt) v
  refine RibbonSurgery.isRectReparam_of_sides hF hd
    (fun p hp => RibbonSurgery.injective_of_det_ne_zero ?_)
    (fun p hp => by rw [hfst p hp]; exact one_pos) (fun _ _ => rfl) (fun _ _ => rfl) fun t ht => ?_
  · rw [hfst p hp, hfst p hp, one_mul, zero_mul, sub_zero]
    have h1 := abs_lt.1 (h p.1 hp.1)
    have h2 : HasDerivWithinAt (fun x : ℝ => ((p.1, x) : ℝ × ℝ)) (0, 1) (Icc (-1) 1) p.2 :=
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
    have hm : MapsTo (fun x : ℝ => ((p.1, x) : ℝ × ℝ)) (Icc (-1) 1) bandRect :=
      fun x hx => ⟨hp.1, hx⟩
    have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt p.2
      ((hd p hp).comp_hasDerivWithinAt p.2 h2 hm)
    have h4 := (((hasDerivAt_id p.2).add_const (u p.1)).div
      (((hasDerivAt_id p.2).const_mul (u p.1)).const_add 1) (hden p hp).ne').hasDerivWithinAt
      (s := Icc (-1) 1)
    have h5 := (uniqueDiffOn_Icc (by norm_num) p.2 hp.2).eq_deriv _ h3 h4
    intro h0
    have h6 := (div_eq_zero_iff.1 (h5.symm.trans h0)).resolve_right
      (pow_pos (hden p hp) 2).ne'
    simp only [id] at h6
    nlinarith [mul_pos (sub_pos.2 h1.2) (by linarith : 0 < u p.1 + 1)]
  · have h1 := abs_lt.1 (h t ht)
    constructor
    · show (-1 + u t) / (1 + u t * -1) = -1
      rw [div_eq_iff (by linarith)]
      ring
    · show (1 + u t) / (1 + u t * 1) = 1
      rw [div_eq_iff (by linarith)]
      ring

/-- A smooth function of the unit interval with given values at its ends, zero away from them. -/
theorem exists_shift {δ : ℝ} (hδ : 0 < δ) {s : Bool → ℝ} (hs : ∀ b, s b ∈ Ioo (-1 : ℝ) 1) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t ∈ Icc (0 : ℝ) 1, |u t| < 1) ∧
      (∀ t ∈ Icc δ (1 - δ), u t = 0) ∧ ∀ b, u (endTime b) = s b := by
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  set w : ℝ → ℝ := fun t => Real.smoothTransition (1 - t / min δ (1 / 2)) with hw
  have hz : ∀ t, min δ (1 / 2) ≤ t → w t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div hδ').2 ht))
  have h0 : w 0 = 1 := by simp [hw]
  have hlt : ∀ b t, |s b * w t| < 1 := fun b t => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
      (abs_lt.2 (hs b))
  have hwc : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun t => s false * w t + s true * w (1 - t), by fun_prop, fun t ht => ?_, fun t ht => ?_,
    fun b => ?_⟩
  · rcases le_total t (1 / 2) with h | h
    · simpa only [hz (1 - t) ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero] using
        hlt false t
    · simpa only [hz t ((min_le_right _ _).trans h), mul_zero, zero_add] using hlt true (1 - t)
  · simp only [hz t ((min_le_left _ _).trans ht.1),
      hz (1 - t) ((min_le_left _ _).trans (by linarith [ht.2])), mul_zero, add_zero]
  · have h1 := hz 1 ((min_le_right _ _).trans (by norm_num))
    cases b <;> simp [endTime, h0, h1]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- Whether a band enters the surface transversally at a point of its end depends only on the set of
points of the tangle. -/
theorem bandVel_ne_zero_of_eq (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') {j : Fin m} {b : Bool} {j' : Fin m'}
    {b' : Bool} (he : a j (endTime b, 0) = a' j' (endTime b', 0))
    (hv : (bandVel (a' j') (endTime b', 0)).1 0 ≠ 0) :
    (bandVel (a j) (endTime b, 0)).1 0 ≠ 0 := by
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem_Icc b, by norm_num, zero_le_one⟩
  have hp' : ((endTime b', 0) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem_Icc b', by norm_num, zero_le_one⟩
  obtain ⟨j₂, hj₂⟩ := h'.exists_arc_eq h hset.symm j'
  obtain ⟨q, hq, e⟩ : a j (endTime b, 0) ∈ a j₂ '' bandRect :=
    hj₂ ▸ he ▸ mem_image_of_mem _ hp'
  obtain ⟨rfl, -⟩ := h.1.2.2.2.1 j₂ j q hq _ hp e
  obtain ⟨ψ, hψ, hψm, hψe⟩ := exists_contDiffOn_rect_transition (h'.1.2.1 j') (h.1.2.1 j₂)
    (fun x hx y hy e => (h.1.2.2.2.1 j₂ j₂ x hx y hy e).2) (h.1.2.2.1 j₂) hj₂.subset
  have hψ0 : ψ (endTime b', 0) = (endTime b, 0) :=
    (h.1.2.2.2.1 j₂ j₂ _ (hψm hp') _ hp ((hψe _ hp').trans he.symm)).2
  have hm : MapsTo (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (Icc 0 1) bandRect :=
    fun t ht => ⟨ht, by norm_num, zero_le_one⟩
  have e1 := arcVelocity_comp (γ := fun t => ψ (t, 0)) (h.1.2.1 j₂)
    (hψ.comp (by fun_prop) hm) (fun t ht => hψm (hm ht)) (endTime_mem_Icc b')
  have e2 : arcVelocity (fun t => a j₂ (ψ (t, 0))) (endTime b') =
      bandVel (a' j') (endTime b', 0) := by
    rw [← arcVelocity_core (h'.1.2.1 j') (endTime_mem_Icc b'), arcVelocity, arcVelocity,
      mfderivWithin_congr (fun t ht => hψe _ (hm ht)) (hψe _ hp')]
    rfl
  have e3 : (bandAcross (a j₂) (endTime b, 0)).1 = 0 := by
    have := bandAcross_end_eq h.isTangleGerm_clampArc j₂ b
    rw [show bandAcross (clampArc a j₂) (endTime b, 0) = bandAcross (a j₂) (endTime b, 0) from
      congrArg FramedPoint.vector (arcCurve_clampArc a j₂ (endTime b))] at this
    rw [this]
  intro h0
  rw [← e2, e1] at hv
  simp only [hψ0] at hv
  refine hv ?_
  simp [e3, h0]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The middle points of the ends of one presentation lie inside the ends of any other one. -/
theorem exists_end_eq (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') (j : Fin m) (b : Bool) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, ∃ j' b', a j (endTime b, s) = a' j' (endTime b', 0) := by
  have ht : ∀ b, endParam b = endTime b := by rintro (_ | _) <;> rfl
  obtain ⟨⟨j', b'⟩, he⟩ := h.exists_endSegment_eq h' hset (j, b)
  have hmem : ∀ s' ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      a j (endTime b, s) = a' j' (endTime b', s') := fun s' hs' => by
    obtain ⟨s, hs, e⟩ := he.superset (mem_image_of_mem _ hs')
    exact ⟨s, hs, by simpa only [ht] using e⟩
  have hm := h.2.2.1 j _ (ht b ▸ endParam_mem b)
  have hm' := h'.2.2.1 j' _ (ht b' ▸ endParam_mem b')
  have hn : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have ho : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨s, hs, e⟩ := hmem 0 h0
  obtain ⟨s₀, hs₀, e₀⟩ := hmem (-1) hn
  obtain ⟨s₁, hs₁, e₁⟩ := hmem 1 ho
  have l₀ : s₀ < s := (hm.lt_iff_lt hs₀ hs).1 (by
    show (a j (endTime b, s₀)).2 < (a j (endTime b, s)).2
    rw [e, e₀]
    exact hm' hn h0 (by norm_num))
  have l₁ : s < s₁ := (hm.lt_iff_lt hs hs₁).1 (by
    show (a j (endTime b, s)).2 < (a j (endTime b, s₁)).2
    rw [e, e₁]
    exact hm' h0 ho (by norm_num))
  exact ⟨s, ⟨hs₀.1.trans_lt l₀, l₁.trans_le hs₁.2⟩, j', b', e⟩

/-- **Framed curves along a presentation.**  Let `K` be a tangle of bands, at heights between `0`
and `1`, which run along some stated tangle.  For every presentation of `K` by bands there is then a
stated tangle along which the bands run and whose curves are the core lines of this presentation,
but for arbitrarily short parts next to the ends of the arcs. -/
theorem exists_isBandsOf_core {α : Canon.Skein.StatedTangle F} {K : StatedSurfaceTangle (𝓡∂ 2) F}
    (hα : IsBandsOf α K) (hK : ∀ x ∈ K.1.1, x.2 ∈ Ioo (0 : ℝ) 1)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hset : K.1.1 = bandSystemSet c a) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
      (hb : IsTangleBand loop arc) (σ : Fin m × Bool → ℤˣ),
      IsBandsOf ⟨⟨n, m, loop, arc, hb⟩, σ⟩ K ∧ (∀ i t, (loop i t).proj = c i (t, 0)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (∃ s ∈ Icc (-1 : ℝ) 1, (arc j t).proj = a j (t, s)) ∧
        (t ∈ Icc δ (1 - δ) → (arc j t).proj = a j (t, 0)) := by
  obtain ⟨c₀, a₀, h₀, hK₀, hl₀, ha₀⟩ := hα
  have hset₀ : bandSystemSet c a = bandSystemSet c₀ a₀ := hset.symm.trans (congrArg Prod.fst hK₀)
  have hent₀ := (exists_isIsotopic_core h₀ hl₀ ha₀).1
  choose s hs k d he using exists_end_eq h h₀ hset₀
  choose u hu hu1 hu0 hub using fun j => exists_shift hδ (hs j)
  obtain ⟨σ, hσ⟩ := K.exists_labels_of_bands_eq h hset
  have hR := fun j => isRectReparam_shift (hu j) (hu1 j)
  obtain ⟨h₁, hset₁, hσ₁⟩ := h.comp_arc (fun j => (hR j).contDiffOn)
    (fun j => ⟨(hR j).mapsTo, (hR j).injOn, (hR j).surjOn⟩) (fun j => (hR j).injective_fderivWithin)
    (fun j p hp => ⟨Iff.rfl, Iff.rfl⟩) fun j => (hR j).strictMonoOn
  set a₁ : Fin m → ℝ × ℝ → F × ℝ :=
    fun j => a j ∘ fun p : ℝ × ℝ => (p.1, (p.2 + u j p.1) / (1 + u j p.1 * p.2)) with ha₁
  replace hσ₁ := hσ₁ σ
  have hcore : ∀ j t, a₁ j (t, 0) = a j (t, u j t) := fun j t => by simp [ha₁]
  have hvel : ∀ {m : ℕ} (a : Fin m → ℝ × ℝ → F × ℝ) j t,
      bandVel (clampArc a j) (t, 0) = bandVel (a j) (t, 0) := fun a j t =>
    DFunLike.congr_fun (mfderivWithin_clampArc a j t) ((1 : ℝ), (0 : ℝ))
  have hent : EntersAcross (clampArc a₁) := fun j b => by
    rw [hvel]
    refine bandVel_ne_zero_of_eq h₁ h₀ (hset₁.trans hset₀) (j' := k j b) (b' := d j b) ?_ ?_
    · rw [hcore, hub, he]
    · rw [← hvel]
      exact hent₀ _ _
  have ht := isTallTangle_core h₁.isTangleGerm_clampArc hent
  simp only [show (fun j => arcCurve (clampArc a₁ j)) = fun j => arcCurve (a₁ j) from
    funext fun j => funext (arcCurve_clampArc a₁ j)] at ht
  have hline : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun ht => ⟨ht, by norm_num, zero_le_one⟩
  have hb : IsTangleBand (fun i => loopCurve (c i)) fun j => arcCurve (a₁ j) :=
    ⟨ht.isMarkedCurves.loops, ht.isMarkedCurves.smooth, ht.isMarkedCurves.injective,
      ht.isMarkedCurves.disjoint,
      fun i t => hK _ (hset ▸ Or.inl ⟨i, t, 0, by simp, rfl⟩),
      fun j t ht => hK _ ((hset.trans hset₁.symm) ▸
        Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hline ht)⟩)),
      ht.isMarkedCurves.loop_interior, ht.isMarkedCurves.arc_interior,
      ht.isMarkedCurves.end_boundary, ht.isMarkedCurves.transverse, ht.isMarkedCurves.independent,
      ht.isMarkedCurves.vertical, ht.heights_ne⟩
  refine ⟨_, _, hb, fun p => σ p.1 p.2, ⟨c, a₁, h₁, Prod.ext (hset.trans hset₁.symm)
    (hσ.trans hσ₁.symm), fun i t => ?_, fun j t ht' => ?_⟩, fun _ _ => rfl, fun j t ht' => ?_⟩
  · refine follows_of_smul one_pos rfl (one_smul ℝ _).symm ?_
    exact curveVelocity_core (h.1.1.1 i) t ▸ hb.loops.independent i t
  · refine follows_of_smul one_pos rfl (one_smul ℝ _).symm ?_
    exact arcVelocity_core (h₁.1.2.1 j) ht' ▸ hb.independent j t ht'
  · exact ⟨⟨u j t, abs_le.1 (hu1 j t ht').le, hcore j t⟩, fun hm => by
      rw [← hu0 j t hm]
      exact hcore j t⟩

end Published2.Links.StatedTangle
