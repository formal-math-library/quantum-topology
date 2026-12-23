/-
The second move at a tangency of the shadow.
-/
import Canon.Lemmas.GaussDiagram.Long.Cusp
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency

/-!
# The second move at a tangency

At a nondegenerate tangency of the shadow the crossings of a nearby time are the continued
crossings, and on one side of the time of the tangency two more, of opposite signs, whose upper
parameters are in a small window round one parameter of the tangency and whose lower parameters
are in a small window round the other one.

## Main definitions

* `LongLine.IsTangencyEvent`: a time with one nondegenerate tangency.

## Main results

* `LongLine.IsTangencyEvent.sameCode`.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (planeDet)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e t₁ t₂ : ℝ}

/-- At the time `e` the shadow has a nondegenerate tangency, with the upper branch at `t₁` and the
lower branch at `t₂`, and is regular otherwise. -/
structure IsTangencyEvent (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e t₁ t₂ : ℝ) : Prop extends
    IsProperTime F a b e where
  /-- The two branches meet, the first above the second. -/
  isCrossing : crossAt F a b e t₁ t₂
  /-- The two branches are tangent. -/
  planeDet_eq_zero : planeDet (deriv (shadow F e) t₁) (deriv (shadow F e) t₂) = 0
  /-- The tangency is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
    (shadow F x.1 x.2.1 - shadow F x.1 x.2.2,
      planeDet (deriv (shadow F x.1) x.2.1) (deriv (shadow F x.1) x.2.2))) (e, t₁, t₂))
  /-- The shadow is immersed. -/
  deriv_ne_zero : ∀ t ∈ Icc a b, deriv (shadow F e) t ≠ 0
  /-- The tangency is the only double point with dependent velocities. -/
  eq_of_planeDet : ∀ s t, crossAt F a b e s t →
    planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) = 0 → s = t₁ ∧ t = t₂
  /-- There are no triple points. -/
  no_triple : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
    shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r

/-- Near two parameters at different heights the first stays above the second. -/
theorem exists_pos_forall_height_lt (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {s t : ℝ}
    (h : F e t 2 < F e s 2) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ p q, |p - s| < r → |q - t| < r → F u q 2 < F u p 2 := by
  have hc : Continuous fun p : ℝ × ℝ => F p.1 p.2 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp hF.continuous
  have hopen : IsOpen {z : ℝ × ℝ × ℝ | F z.1 z.2.2 2 < F z.1 z.2.1 2} :=
    isOpen_lt (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (e, s, t) h
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.ball_mem_nhds e hr] with u hu p q hp hq
  refine @hball (u, p, q) ?_
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
    Real.dist_eq, Real.dist_eq]
  rw [Metric.mem_ball, Real.dist_eq] at hu
  exact ⟨hu, hp, hq⟩

/-- Near a parameter with nonzero velocity the shadow is injective. -/
theorem exists_pos_forall_shadow_ne (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {s : ℝ}
    (h : deriv (shadow F e) s ≠ 0) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ p q, |p - s| < r → |q - s| < r → p ≠ q →
      shadow F u p ≠ shadow F u q := by
  have hc := Reidemeister.continuous_dslope_of_contDiff
    ((contDiff_shadow hF).of_le (m := 1) (by simp))
  have hev : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (e, s, s), dslope (shadow F z.1) z.2.1 z.2.2 ≠ 0 :=
    hc.continuousAt.eventually_ne (by simpa [dslope_same] using h)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.ball_mem_nhds e hr] with u hu p q hp hq hne heq
  refine hball (y := (u, p, q)) ?_ ((dslope_eq_zero_iff_of_ne hne).2 heq)
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
    Real.dist_eq]
  rw [Metric.mem_ball, Real.dist_eq] at hu
  exact ⟨hu, hp, hq⟩

/-- The end position of the crossings `(p, q)`, `(p', q')` added to those of a family. -/
def addTwo {κ : Type*} (w : κ × Bool → ℝ) (p q p' q' : ℝ) : (κ ⊕ Bool) × Bool → ℝ
  | (Sum.inl k, β) => w (k, β)
  | (Sum.inr false, β) => if β then q else p
  | (Sum.inr true, β) => if β then q' else p'

/-- **Passing a tangency is a second move.** -/
theorem IsTangencyEvent.sameCode (h : IsTangencyEvent F a b e t₁ t₂)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) : SameCode F a b e := by
  classical
  have hsm : ContDiff ℝ ∞ (Function.uncurry (shadow F)) := contDiff_shadow hF
  obtain ⟨hne1, hne2, hne3⟩ := eq_of_crossAt_of_common h.no_triple
  have hc₁₂ := h.isCrossing
  obtain ⟨hi₁, hi₂⟩ := h.toIsProperTime.mem_Ioo hc₁₂
  have hloc := Reidemeister.Smooth.exists_local_tangency hsm hsm hc₁₂.2.2.1
    (h.deriv_ne_zero t₁ hc₁₂.1) (h.deriv_ne_zero t₂ hc₁₂.2.1) h.planeDet_eq_zero
    h.injective_fderiv
  let X : Set (ℝ × ℝ) := {z | crossAt F a b e z.1 z.2 ∧ z ≠ (t₁, t₂)}
  have htr : ∀ z ∈ X, planeDet (deriv (shadow F e) z.1) (deriv (shadow F e) z.2) ≠ 0 :=
    fun z hz h0 => hz.2 (Prod.ext (h.eq_of_planeDet _ _ hz.1 h0).1
      (h.eq_of_planeDet _ _ hz.1 h0).2)
  have hzeros : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 →
      z ∈ X ∪ Prod.swap '' X ∪ {(t₁, t₂), (t₂, t₁)} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ h0
    have hst : s ≠ t := by
      rintro rfl
      rw [dslope_same] at h0
      exact h.deriv_ne_zero s hs h0
    rcases h.toIsProperTime.crossAt_or hs ht hst ((dslope_eq_zero_iff_of_ne hst).1 h0) with hc | hc
    · by_cases heq : (s, t) = (t₁, t₂)
      · exact Or.inr (Or.inl heq)
      · exact Or.inl (Or.inl ⟨hc, heq⟩)
    · by_cases heq : (t, s) = (t₁, t₂)
      · exact Or.inr (Or.inr (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl))
      · exact Or.inl (Or.inr ⟨(t, s), ⟨hc, heq⟩, rfl⟩)
  obtain ⟨ρ₁, hρ₁, -, -, -, -, -, hiso, -, -⟩ := hloc 1 one_pos
  have hX : X.Finite := by
    refine (finite_of_forall_eventually_eq (isCompact_dslope_zeros hF a b e) ?_).subset
      fun z hz => ⟨⟨hz.1.1, hz.1.2.1⟩, hz.1.dslope_eq_zero⟩
    have hball : ∀ {x y : ℝ}, |x - y| < ρ₁ → x ∈ Icc (y - ρ₁) (y + ρ₁) := fun {x y} hxy =>
      ⟨by linarith [(abs_lt.1 hxy).1], by linarith [(abs_lt.1 hxy).2]⟩
    rintro z ⟨hz, h0⟩
    rcases hzeros z hz h0 with (hc | ⟨z', hc, rfl⟩) | rfl | rfl
    · filter_upwards [eventually_eq_of_transversal hF hc.1.ne hc.1.2.2.1 (htr _ hc)]
        with z' hz' hmem using hz' hmem.2
    · have htr' : planeDet (deriv (shadow F e) z'.2) (deriv (shadow F e) z'.1) ≠ 0 := by
        have := htr _ hc
        simp only [planeDet] at this ⊢
        contrapose! this
        linarith
      filter_upwards [eventually_eq_of_transversal hF (z := z'.swap) hc.1.ne.symm
        hc.1.2.2.1.symm htr'] with y hy hmem using hy hmem.2
    · have hopen : ∀ᶠ z' in 𝓝 (t₁, t₂), z'.1 ≠ z'.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hc₁₂.ne
      filter_upwards [hopen, Metric.ball_mem_nhds (t₁, t₂) hρ₁] with y hne hy hmem
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
      obtain ⟨e1, e2⟩ := hiso y.1 (hball hy.1) y.2 (hball hy.2)
        ((dslope_eq_zero_iff_of_ne hne).1 hmem.2)
      exact Prod.ext e1 e2
    · have hopen : ∀ᶠ z' in 𝓝 (t₂, t₁), z'.1 ≠ z'.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hc₁₂.ne.symm
      filter_upwards [hopen, Metric.ball_mem_nhds (t₂, t₁) hρ₁] with y hne hy hmem
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
      obtain ⟨e1, e2⟩ := hiso y.2 (hball hy.2) y.1 (hball hy.1)
        ((dslope_eq_zero_iff_of_ne hne).1 hmem.2).symm
      exact Prod.ext e2 e1
  have := hX.to_subtype
  obtain ⟨D₀, w, hwt, hgood, δ, hδ, huniq⟩ := exists_stable_family hF h.toIsProperTime hX
    (fun z hz => hz.1) htr (injective_endPos h.no_triple fun z hz => hz.1)
  have hne0 : ∀ x, endPos X x ≠ t₁ ∧ endPos X x ≠ t₂ := by
    rintro ⟨⟨⟨p, q⟩, hk⟩, β⟩
    cases β
    · refine ⟨fun heq => ?_, hne3 p q hk.1 t₁ t₂ hc₁₂⟩
      simp only [endPos, Bool.false_eq_true, if_false] at heq
      subst heq
      exact hk.2 (by rw [hne1 p q t₂ hk.1 hc₁₂])
    · refine ⟨fun heq => (hne3 t₁ t₂ hc₁₂ p q hk.1) heq.symm, fun heq => ?_⟩
      simp only [endPos, if_true] at heq
      subst heq
      exact hk.2 (by rw [hne2 p t₁ q hk.1 hc₁₂])
  obtain ⟨η₁, hη₁, hfar₁⟩ := exists_pos_forall_dist_le fun x => (hne0 x).1
  obtain ⟨η₂, hη₂, hfar₂⟩ := exists_pos_forall_dist_le fun x => (hne0 x).2
  obtain ⟨r₁, hr₁, hheight⟩ := exists_pos_forall_height_lt hF hc₁₂.2.2.2
  obtain ⟨r₂, hr₂, hinjt⟩ := exists_pos_forall_shadow_ne hF (h.deriv_ne_zero t₁ hc₁₂.1)
  obtain ⟨r₃, hr₃, hinjh⟩ := exists_pos_forall_shadow_ne hF (h.deriv_ne_zero t₂ hc₁₂.2.1)
  obtain ⟨d₁, hd₁, hd₁'⟩ := Metric.isOpen_iff.1 isOpen_Ioo t₁ hi₁
  obtain ⟨d₂, hd₂, hd₂'⟩ := Metric.isOpen_iff.1 isOpen_Ioo t₂ hi₂
  have hgap : 0 < |t₁ - t₂| := abs_pos.2 (sub_ne_zero.2 hc₁₂.ne)
  obtain ⟨ρ, hρ, hρle, δc, hδc, σ, hσ, -, hnone, htwo⟩ := hloc
    (min (min (η₁ / 3) (η₂ / 3)) (min (min (min r₁ r₂) r₃) (min (min d₁ d₂) (|t₁ - t₂| / 3))))
    (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (lt_min hr₁ hr₂) hr₃) (lt_min (lt_min hd₁ hd₂) (by positivity))))
  simp only [le_min_iff] at hρle
  obtain ⟨⟨hρη₁, hρη₂⟩, ⟨⟨hρr₁, hρr₂⟩, hρr₃⟩, ⟨hρd₁, hρd₂⟩, hρgap⟩ := hρle
  refine sameCode_of_eventually (D₀ := D₀) ?_
  filter_upwards [hgood.filter_mono nhdsWithin_le_nhds, huniq.filter_mono nhdsWithin_le_nhds,
    (eventually_forall_dist_lt hwt (η := min η₁ η₂ / 3) (by positivity)).filter_mono
      nhdsWithin_le_nhds,
    (eventually_crossAt_near hF hzeros (δ := min δ ρ) (lt_min hδ hρ)).filter_mono
      nhdsWithin_le_nhds,
    hheight.filter_mono nhdsWithin_le_nhds, hinjt.filter_mono nhdsWithin_le_nhds,
    hinjh.filter_mono nhdsWithin_le_nhds,
    Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds e hδc : ∀ᶠ u in 𝓝 e, u ∈ Metric.ball e δc), self_mem_nhdsWithin]
    with u hg hu hdist hnear hht hit hih hue hne
  rw [Real.dist_eq] at hue
  have hne' : u - e ≠ 0 := sub_ne_zero.2 hne
  -- the crossings of the time `u`
  have hwhere : ∀ p q, crossAt F a b u p q →
      (∃ k : X, p = w u (k, false) ∧ q = w u (k, true)) ∨ (|p - t₁| < ρ ∧ |q - t₂| < ρ) := by
    intro p q hpq
    obtain ⟨z, (hz | ⟨z', hz', rfl⟩) | rfl | rfl, hd1, hd2⟩ := hnear p q hpq
    · exact Or.inl ⟨⟨z, hz⟩, (hu p q hpq ⟨z, hz⟩).1 (hd1.trans_le (min_le_left _ _))
        (hd2.trans_le (min_le_left _ _))⟩
    · exact ((hu p q hpq ⟨z', hz'⟩).2 (hd1.trans_le (min_le_left _ _))
        (hd2.trans_le (min_le_left _ _))).elim
    · exact Or.inr ⟨hd1.trans_le (min_le_right _ _), hd2.trans_le (min_le_right _ _)⟩
    · exfalso
      exact lt_asymm hpq.2.2.2 (hht q p (hd2.trans_le ((min_le_right _ _).trans hρr₁))
        (hd1.trans_le ((min_le_right _ _).trans hρr₁)))
  have hmemW : ∀ {x y : ℝ}, |x - y| < ρ → x ∈ Icc (y - ρ) (y + ρ) := fun {x y} hxy =>
    ⟨by linarith [(abs_lt.1 hxy).1], by linarith [(abs_lt.1 hxy).2]⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hne' :
    σ * (u - e) ≠ 0) with hside | hside
  · refine ⟨D₀, hg.1.hasCode ⟨hg.1.injective, fun k => (hg.2 k).1, fun k => (hg.2 k).2,
      fun p q hpq => ?_⟩, Or.inl rfl⟩
    rcases hwhere p q hpq with ⟨k, h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, h1.symm, h2.symm⟩
    · refine absurd hpq.2.2.1 (hnone u ?_ ?_ p (hmemW h1) q (hmemW h2))
      · linarith
      · rcases hσ with rfl | rfl <;>
          [linarith [neg_abs_le (u - e)]; linarith [le_abs_self (u - e)]]
  · obtain ⟨p, q, p', q', hp, hp', hq, hq', hpq, hpq', hprod, huniqW⟩ := htwo u hside (by
      rcases hσ with rfl | rfl <;>
        [linarith [le_abs_self (u - e)]; linarith [neg_abs_le (u - e)]])
    have ap : |p - t₁| < ρ := abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have ap' : |p' - t₁| < ρ := abs_lt.2 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
    have aq : |q - t₂| < ρ := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have aq' : |q' - t₂| < ρ := abs_lt.2 ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    have hIcc₁ : ∀ {x}, |x - t₁| < ρ → x ∈ Icc a b := fun {x} hx => Ioo_subset_Icc_self
      (hd₁' (by rw [Metric.mem_ball, Real.dist_eq]; linarith))
    have hIcc₂ : ∀ {x}, |x - t₂| < ρ → x ∈ Icc a b := fun {x} hx => Ioo_subset_Icc_self
      (hd₂' (by rw [Metric.mem_ball, Real.dist_eq]; linarith))
    have hc : crossAt F a b u p q :=
      ⟨hIcc₁ ap, hIcc₂ aq, hpq, hht p q (ap.trans_le hρr₁) (aq.trans_le hρr₁)⟩
    have hc' : crossAt F a b u p' q' :=
      ⟨hIcc₁ ap', hIcc₂ aq', hpq', hht p' q' (ap'.trans_le hρr₁) (aq'.trans_le hρr₁)⟩
    have hpp : p ≠ p' := (hp.2.trans hp'.1).ne
    have hqq : q ≠ q' := by
      intro hqq
      exact hit p p' (ap.trans_le hρr₂) (ap'.trans_le hρr₂) hpp
        (by rw [hpq, hqq, ← hpq'])
    -- the ends of the family are outside the two windows, which are disjoint
    have hout : ∀ x, ρ ≤ |w u x - t₁| ∧ ρ ≤ |w u x - t₂| := by
      intro x
      have h1 := hdist x
      have h2 := hfar₁ x
      have h2' := hfar₂ x
      have h3 := abs_sub_le (endPos X x) (w u x) t₁
      have h3' := abs_sub_le (endPos X x) (w u x) t₂
      rw [abs_sub_comm (endPos X x) (w u x)] at h3 h3'
      have h4 := min_le_left η₁ η₂
      have h5 := min_le_right η₁ η₂
      constructor <;> linarith
    have hsep : ∀ {x y}, |x - t₁| < ρ → |y - t₂| < ρ → x ≠ y := by
      intro x y hx hy hxy
      subst hxy
      have := abs_sub_le t₁ x t₂
      rw [abs_sub_comm t₁ x] at this
      linarith
    let w' := addTwo (w u) p q p' q'
    let ε' : X ⊕ Bool → ℤˣ := Sum.elim (crossSign F e)
      (fun β => if posAt F u (w' (Sum.inr β, false)) (w' (Sum.inr β, true)) then 1 else -1)
    have hrec : BasedGaussDiagram.Records (crossAt F a b u) (posAt F u) w' ε' := by
      refine ⟨?_, ?_, ?_, fun x y hxy => ?_⟩
      · have o1 : ∀ k z, |z - t₁| < ρ → w u k ≠ z := fun k z hz hk =>
          absurd (hout k).1 (by rw [hk]; exact not_le.2 hz)
        have o2 : ∀ k z, |z - t₂| < ρ → w u k ≠ z := fun k z hz hk =>
          absurd (hout k).2 (by rw [hk]; exact not_le.2 hz)
        rintro ⟨k | γ, β⟩ ⟨k' | γ', β'⟩ heq
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.1.injective heq)
          rfl
        · cases γ' <;> cases β' <;> simp [w', addTwo] at heq
          exacts [absurd heq (o1 _ _ ap), absurd heq (o2 _ _ aq), absurd heq (o1 _ _ ap'),
            absurd heq (o2 _ _ aq')]
        · cases γ <;> cases β <;> simp [w', addTwo] at heq
          exacts [absurd heq.symm (o1 _ _ ap), absurd heq.symm (o2 _ _ aq),
            absurd heq.symm (o1 _ _ ap'), absurd heq.symm (o2 _ _ aq')]
        · cases γ <;> cases β <;> cases γ' <;> cases β' <;> simp [w', addTwo] at heq ⊢
          exacts [hsep ap aq heq, hpp heq, hsep ap aq' heq, hsep ap aq heq.symm,
            hsep ap' aq heq.symm, hqq heq, hpp heq.symm, hsep ap' aq heq, hsep ap' aq' heq,
            hsep ap aq' heq.symm, hqq heq.symm, hsep ap' aq' heq.symm]
      · rintro (k | γ)
        · exact (hg.2 k).1
        · cases γ
          · exact hc
          · exact hc'
      · rintro (k | γ)
        · exact (hg.2 k).2
        · simp only [ε', Sum.elim_inr]
          split_ifs with hpos
          · exact iff_of_true rfl hpos
          · exact iff_of_false (by decide) hpos
      · rcases hwhere x y hxy with ⟨k, h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Sum.inl k, h1.symm, h2.symm⟩
        · rcases huniqW x (hmemW h1) y (hmemW h2) hxy.2.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Sum.inr false, rfl, rfl⟩
          · exact ⟨Sum.inr true, rfl, rfl⟩
    obtain ⟨D, hD⟩ := BasedGaussDiagram.exists_isCodeOf hrec.injective ε'
    refine ⟨D, hD.hasCode hrec, Or.inr (Or.inr (Or.inl
      (BasedGaussDiagram.isOmega2_of_family hD (k₁ := Sum.inr false) (k₂ := Sum.inr true)
        (ι := Sum.inl) Sum.inl_injective (by simp) (fun x => ?_) ?_ (fun β z h1 h2 => ?_) hg.1)))⟩
    · cases x with
      | inl k => simp
      | inr γ => cases γ <;> simp
    · simp only [ε', Sum.elim_inr, w', addTwo, Bool.false_eq_true, if_false, if_true, posAt]
      rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, if_neg h2.not_gt, one_mul]
      · rw [if_neg h1.not_gt, if_pos h2, mul_one]
    · -- no end between the two tails or between the two heads
      obtain ⟨c, hcw, hcmin, hcmax⟩ : ∃ c, (c = t₁ ∧ β = false ∨ c = t₂ ∧ β = true) ∧
          c - ρ < min (w' (Sum.inr false, β)) (w' (Sum.inr true, β)) ∧
          max (w' (Sum.inr false, β)) (w' (Sum.inr true, β)) < c + ρ := by
        cases β
        · exact ⟨t₁, Or.inl ⟨rfl, rfl⟩, lt_min (by simp [w', addTwo]; linarith [(abs_lt.1 ap).1])
            (by simp [w', addTwo]; linarith [(abs_lt.1 ap').1]),
            max_lt (by simp [w', addTwo]; linarith [(abs_lt.1 ap).2])
            (by simp [w', addTwo]; linarith [(abs_lt.1 ap').2])⟩
        · exact ⟨t₂, Or.inr ⟨rfl, rfl⟩, lt_min (by simp [w', addTwo]; linarith [(abs_lt.1 aq).1])
            (by simp [w', addTwo]; linarith [(abs_lt.1 aq').1]),
            max_lt (by simp [w', addTwo]; linarith [(abs_lt.1 aq).2])
            (by simp [w', addTwo]; linarith [(abs_lt.1 aq').2])⟩
      have hz : |w' z - c| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨k | γ, β'⟩ := z
      · rcases hcw with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd (hout (k, β')).1 (not_le.2 hz)
        · exact absurd (hout (k, β')).2 (not_le.2 hz)
      · rcases hcw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases γ <;> cases β' <;>
          simp only [w', addTwo, Bool.false_eq_true, if_false, if_true] at h1 h2 hz
        all_goals first
          | exact hsep hz aq rfl
          | exact hsep hz aq' rfl
          | exact hsep ap hz rfl
          | exact hsep ap' hz rfl
          | (rcases min_lt_iff.1 h1 with hh | hh <;> rcases lt_max_iff.1 h2 with hh' | hh' <;>
              linarith)

end LongLine

end
