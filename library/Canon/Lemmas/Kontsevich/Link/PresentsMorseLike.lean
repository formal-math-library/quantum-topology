/-
A link picture that presents a Morse link has the properties of the pictures of Morse links.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Invariance.PresentsMorseLike

/-!
# Link pictures that present a Morse link

A link picture that presents a Morse link is made of pictures that present the components, and
these have the properties `Picture.IsMorseLike` of the pictures of Morse knots
(`Kontsevich.Invariance.Picture.Presents.isMorseLike`).  The properties
`LinkPicture.IsMorseLike` of the link picture that concern one component are those of its block.
The remaining ones say that edges and critical points of different components do not meet: an
edge of a picture that presents a knot passes, at each of its heights, through a point of the
knot, the centre of a chart at a critical point of the picture is the critical point of the
knot at the end of the arc of the edge, and different components of a link have no common
point.

## Main statements

* `Kontsevich.Invariance.Picture.PresentsBy.tipLevel_eq`,
  `Kontsevich.Invariance.Picture.PresentsBy.chart_zero_eq`: the level and the position of a
  critical point of a picture that presents a knot are the height and the complex coordinate of
  the knot at the end of the arc of the edge.
* `Kontsevich.LinkInvariance.eq_of_planar_eq_of_height_eq`: points of components of a link with
  the same complex coordinate and the same height lie on the same component.
* `Kontsevich.LinkInvariance.LinkPicture.Presents.isMorseLike`: a link picture that presents a
  Morse link has the properties of the pictures of Morse links.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The level of the critical point number `e` of a picture that presents a knot is the height
of the knot at the end of the arc of the edge `e`. -/
theorem tipLevel_eq (hP : M.PresentsBy K s) (e : Fin M.c) :
    M.tipLevel e = K.height 0 (s e.succ) := by
  unfold Picture.tipLevel
  cases he : M.up e
  · have h1 : ¬ K.height 0 (s e.castSucc) < K.height 0 (s e.succ) := fun h => by
      have := (hP.up e).2 h
      rw [he] at this
      exact Bool.false_ne_true this
    simp only [Bool.false_eq_true, if_false]
    rw [hP.lo e, min_eq_right (not_lt.1 h1)]
  · simp only [if_true]
    rw [hP.hi e, max_eq_right ((hP.up e).1 he).le]

/-- In a picture that presents a knot, a continuous curve `f` that passes through the points of
the edge `e` near its upper or lower end, `f (-u)` being the point at the distance `u ^ 2` from
the level of the critical point number `e`, passes at `0` through the point of the knot at the
end of the arc of the edge `e`. -/
theorem chart_zero_eq (hP : M.PresentsBy K s) {e : Fin M.c} {f : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : Continuous f) (h : ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.tipHeight e u) = f (-u)) :
    f 0 = integral.planar K 0 (s e.succ) := by
  have hab : s e.castSucc < s e.succ := hP.strictMono Fin.castSucc_lt_succ
  have hcont : Continuous (K.height 0) := (K.contDiff_height 0).continuous
  -- the square root of the distance of the height of a point to the critical level
  have hdc : Continuous fun x => Real.sqrt |M.tipLevel e - K.height 0 x| :=
    Real.continuous_sqrt.comp (continuous_abs.comp (continuous_const.sub hcont))
  have hd0 : Tendsto (fun x => Real.sqrt |M.tipLevel e - K.height 0 x|) (𝓝[<] (s e.succ))
      (𝓝 0) := by
    have h0 : Real.sqrt |M.tipLevel e - K.height 0 (s e.succ)| = 0 := by
      rw [hP.tipLevel_eq e, sub_self, abs_zero, Real.sqrt_zero]
    exact h0 ▸ (hdc.tendsto (s e.succ)).mono_left nhdsWithin_le_nhds
  -- near the end of the arc the points of the knot are points of the curve
  have hev : ∀ᶠ x in 𝓝[<] (s e.succ),
      integral.planar K 0 x = f (-Real.sqrt |M.tipLevel e - K.height 0 x|) := by
    have h1 : ∀ᶠ x in 𝓝[<] (s e.succ), x ∈ Ioo (s e.castSucc) (s e.succ) :=
      Ioo_mem_nhdsLT hab
    have h2 : ∀ᶠ x in 𝓝[<] (s e.succ), Real.sqrt |M.tipLevel e - K.height 0 x| < δ :=
      hd0.eventually (Iio_mem_nhds hδ)
    filter_upwards [h1, h2] with x hx hxδ
    obtain ⟨hal1, hal2⟩ := hP.alive_height hx
    have hne : M.tipLevel e - K.height 0 x ≠ 0 := by
      unfold Picture.tipLevel
      split_ifs
      · exact (sub_pos.2 hal2).ne'
      · exact (sub_neg.2 hal1).ne
    have hth : M.tipHeight e (Real.sqrt |M.tipLevel e - K.height 0 x|) = K.height 0 x := by
      unfold Picture.tipHeight Picture.tipLevel
      rw [Real.sq_sqrt (abs_nonneg _)]
      split_ifs
      · rw [abs_of_pos (sub_pos.2 hal2)]
        ring
      · rw [abs_of_neg (sub_neg.2 hal1)]
        ring
    have h3 := h _ ⟨Real.sqrt_pos.2 (abs_pos.2 hne), hxδ⟩
    rw [hth, hP.pos e x hx] at h3
    exact h3
  have hlim1 : Tendsto (integral.planar K 0) (𝓝[<] (s e.succ))
      (𝓝 (integral.planar K 0 (s e.succ))) :=
    ((contDiff_planar_knot K).continuous.tendsto _).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun x => f (-Real.sqrt |M.tipLevel e - K.height 0 x|))
      (𝓝[<] (s e.succ)) (𝓝 (f 0)) := by
    have h1 := hd0.neg
    rw [neg_zero] at h1
    exact (hf.tendsto 0).comp h1
  exact tendsto_nhds_unique (hlim2.congr' (hev.mono fun x hx => hx.symm)) hlim1

end Picture.PresentsBy

end Invariance

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- Points of components of a link with the same complex coordinate and the same height lie on
the same component. -/
theorem eq_of_planar_eq_of_height_eq {L : Link3 k} {i j : Fin k} {x y : ℝ}
    (hp : integral.planar (L.component i) 0 x = integral.planar (L.component j) 0 y)
    (hh : (L.component i).height 0 x = (L.component j).height 0 y) : i = j := by
  have h : L i x = L j y := by
    ext n
    fin_cases n
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp
    · exact hh
  exact (L.injective h).1

/-- **A link picture that presents a Morse link.**  A link picture that presents a Morse link
has the properties of the pictures of Morse links. -/
theorem LinkPicture.Presents.isMorseLike {L : Link3 k} {M : LinkPicture k} (hP : M.Presents L)
    (hL : L.IsMorse) : M.IsMorseLike := by
  obtain ⟨P, φ, hA, hPK⟩ := hP
  have hML : ∀ i, (P i).IsMorseLike := fun i =>
    (hPK i).isMorseLike (L.isMorse_iff_component.1 hL i)
  choose s hs using fun i => Picture.presents_iff.1 (hPK i)
  choose f δ hδ hf hsep1 hsep2 using fun i => (hML i).tips
  -- one size for the charts of all components
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i, δ₀ ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  -- an edge passes, at each of its heights, through a point of its component
  have hedge : ∀ (x : Σ i, Fin (P i).c) (t : ℝ), M.Alive (φ x) t →
      ∃ y, (L.component x.1).height 0 y = t ∧
        integral.planar (L.component x.1) 0 y = M.pos (φ x) t := by
    intro x t ht
    obtain ⟨y, hy, rfl⟩ := (hs x.1).exists_mem_Ioo_height_eq ((hA.alive_iff x t).1 ht)
    exact ⟨y, rfl, by rw [hA.pos x, (hs x.1).pos x.2 y hy]⟩
  -- the centre of the chart at a critical point is a point of its component on the level
  have htip : ∀ x : Σ i, Fin (P i).c,
      ∃ y, (L.component x.1).height 0 y = M.tipLevel (φ x) ∧
        integral.planar (L.component x.1) 0 y = f x.1 x.2 0 := fun x =>
    ⟨s x.1 x.2.succ, by rw [hA.tipLevel_apply x, (hs x.1).tipLevel_eq x.2],
      ((hs x.1).chart_zero_eq (hδ x.1) (hf x.1 x.2).1.continuous
        fun u hu => ((hf x.1 x.2).2.2.2 u hu).1).symm⟩
  -- the charts of the link picture
  obtain ⟨F, hF⟩ : ∃ F : Fin M.c → ℝ → ℂ, ∀ x : Σ i, Fin (P i).c, F (φ x) = f x.1 x.2 :=
    ⟨fun e => f (φ.symm e).1 (φ.symm e).2, fun x => by
      change f (φ.symm (φ x)).1 (φ.symm (φ x)).2 = f x.1 x.2
      rw [Equiv.symm_apply_apply]⟩
  refine
    { nodup_order := hA.nodup_order
      mem_order := hA.mem_order
      lo_lt_hi := fun e => ?_
      up_succ := fun e => ?_
      hi_succ := fun e he => ?_
      lo_succ := fun e he => ?_
      smooth := fun e => ?_
      pos_ne := fun e g t heg he hg => ?_
      tips := ⟨F, δ₀, hδ₀, fun e => ?_, fun e g hge hgs hg => ?_, fun e e' hee' hlev => ?_⟩ }
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hA.lo, hA.hi]
    exact (hML x.1).lo_lt_hi x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hA.succ_apply, hA.up, hA.up]
    exact (hML x.1).up_succ x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hA.up] at he
    rw [hA.succ_apply, hA.hi, hA.hi]
    exact (hML x.1).hi_succ x.2 he
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hA.up] at he
    rw [hA.succ_apply, hA.lo, hA.lo]
    exact (hML x.1).lo_succ x.2 he
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hA.pos, hA.lo, hA.hi]
    exact (hML x.1).smooth x.2
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective g
    by_cases hij : i = j
    · subst hij
      rw [hA.pos, hA.pos]
      exact (hML i).pos_ne a b t (fun hab => heg (by rw [hab])) ((hA.alive_iff _ t).1 he)
        ((hA.alive_iff _ t).1 hg)
    · intro hpos
      obtain ⟨y, hy, hyp⟩ := hedge ⟨i, a⟩ t he
      obtain ⟨z, hz, hzp⟩ := hedge ⟨j, b⟩ t hg
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos.trans hzp.symm)) (hy.trans hz.symm))
  · obtain ⟨x, rfl⟩ := φ.surjective e
    refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
    · rw [hF]
      exact (hf x.1 x.2).1
    · rw [hF]
      exact (hf x.1 x.2).2.1
    · rw [hA.lo, hA.hi]
      exact lt_of_le_of_lt (pow_le_pow_left₀ hδ₀.le (hδ₀le x.1) 2) (hf x.1 x.2).2.2.1
    · have hu' : u ∈ Ioo (0 : ℝ) (δ x.1) := ⟨hu.1, lt_of_lt_of_le hu.2 (hδ₀le x.1)⟩
      rw [hF, hA.succ_apply, hA.tipHeight_apply, hA.pos, hA.pos]
      exact (hf x.1 x.2).2.2.2 u hu'
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective g
    rw [hF]
    by_cases hij : i = j
    · subst hij
      rw [hA.succ_apply] at hgs
      rw [hA.tipLevel_apply, hA.pos]
      rw [hA.tipLevel_apply, hA.alive_iff] at hg
      exact hsep1 i a b (fun hba => hge (by rw [hba])) (fun hba => hgs (by rw [hba])) hg
    · intro hpos
      obtain ⟨y, hy, hyp⟩ := htip ⟨i, a⟩
      obtain ⟨z, hz, hzp⟩ := hedge ⟨j, b⟩ _ hg
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos.symm.trans hzp.symm))
        (hy.trans hz.symm))
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective e'
    rw [hF, hF]
    by_cases hij : i = j
    · subst hij
      rw [hA.tipLevel_apply, hA.tipLevel_apply] at hlev
      exact hsep2 i a b (fun hab => hee' (by rw [hab])) hlev
    · intro hpos
      obtain ⟨y, hy, hyp⟩ := htip ⟨i, a⟩
      obtain ⟨z, hz, hzp⟩ := htip ⟨j, b⟩
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos.trans hzp.symm))
        (hy.trans (hlev.trans hz.symm)))

end LinkInvariance

end Kontsevich

end
