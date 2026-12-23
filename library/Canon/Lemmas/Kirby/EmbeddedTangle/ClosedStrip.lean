/-
Flat strips that are closed on the right.
-/
import Canon.Lemmas.Aarhus.Closure.Curves
import Canon.Lemmas.Kirby.EmbeddedTangle.ClosedLine

/-!
# Flat strips that are closed on the right

The ends of a flat strip in the left half of the cube are joined by a maximum, vertical lines on the
right and a minimum.  So the strip becomes an annulus, whose lines are the closed lines of the
strip.

## Main definitions

* `Kirby.IsClosedStrip q F`: the closed strip, as a periodic map.

## Main results

* `Kirby.exists_annulus`: the annulus.
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

open CubeTangle

variable {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ}

/-- The maximum over the strip and the vertical lines on its right, parametrised from the top of
the strip on. -/
def overStrip (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((bendMap id (1 / 2) (p.1 / 2, 2 * p.2 - 2)).1, 0,
    3 / 4 + (bendMap id (1 / 2) (p.1 / 2, 2 * p.2 - 2)).2 / 8)

/-- The vertical lines on the right of the strip and the minimum below it, parametrised up to the
bottom of the strip. -/
def underStrip (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((bendMap id (1 / 2) (p.1 / 2, 7 / 2 - p.2)).1, 0,
    1 / 2 - (bendMap id (1 / 2) (p.1 / 2, 7 / 2 - p.2)).2 / 4)

theorem contDiff_overStrip : ContDiff ℝ ∞ overStrip := by
  have h := (contDiff_bendMap (f := id) contDiff_id (1 / 2)).comp
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 / 2, 2 * p.2 - 2))
  exact h.fst.prodMk (contDiff_const.prodMk (contDiff_const.add (h.snd.div_const 8)))

theorem contDiff_underStrip : ContDiff ℝ ∞ underStrip := by
  have h := (contDiff_bendMap (f := id) contDiff_id (1 / 2)).comp
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 / 2, 7 / 2 - p.2))
  exact h.fst.prodMk (contDiff_const.prodMk (contDiff_const.sub (h.snd.div_const 4)))

theorem overStrip_of_le {p : ℝ × ℝ} (hp : p.2 ≤ 7 / 6) :
    overStrip p = (p.1 / 2, 0, 1 / 2 + p.2 / 4) := by
  rw [overStrip, bendMap_of_le _ _ (by simp only; linarith)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

theorem overStrip_of_ge {p : ℝ × ℝ} (hp : 4 / 3 ≤ p.2) :
    overStrip p = (1 - p.1 / 2, 0, 9 / 8 - p.2 / 4) := by
  rw [overStrip, bendMap_of_ge _ _ (by simp only; linarith)]
  refine Prod.ext (by simp) (Prod.ext rfl ?_)
  simp only
  ring

theorem underStrip_of_le {p : ℝ × ℝ} (hp : p.2 ≤ 17 / 6) :
    underStrip p = (1 - p.1 / 2, 0, 9 / 8 - p.2 / 4) := by
  rw [underStrip, bendMap_of_ge _ _ (by simp only; linarith)]
  refine Prod.ext (by simp) (Prod.ext rfl ?_)
  simp only
  ring

theorem underStrip_of_ge {p : ℝ × ℝ} (hp : 19 / 6 ≤ p.2) :
    underStrip p = (p.1 / 2, 0, p.2 / 4 - 3 / 8) := by
  rw [underStrip, bendMap_of_le _ _ (by simp only; linarith)]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

/-- **The closed strip** `F` leads up the strip `q`, over the maximum, down on the right and back
through the minimum, again and again. -/
structure IsClosedStrip (q F : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ F
  periodic : ∀ x s, F (x, s + 7 / 2) = F (x, s)
  strip : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, F (x, s) = stripPart (q (x, s))
  top : ∀ x, ∀ s ∈ Icc (1 : ℝ) (5 / 2), F (x, s) = overStrip (x, s)
  bottom : ∀ x, ∀ s ∈ Icc (5 / 2 : ℝ) (7 / 2), F (x, s) = underStrip (x, s)

theorem contDiff_stripPart (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ fun p => stripPart (q p) :=
  (hq.fst.div_const 2).prodMk (hq.snd.fst.prodMk (contDiff_const.add (hq.snd.snd.div_const 4)))

/-- A flat strip can be closed. -/
theorem IsFlatStrip.exists_isClosedStrip (hq : IsFlatStrip q (3 / 8) η) :
    ∃ F, IsClosedStrip q F := by
  obtain ⟨δ, hδ, he⟩ := hq.ends
  have hs : ∀ x s, s < δ ∨ 1 - δ < s → stripPart (q (x, s)) = (x / 2, 0, 1 / 2 + s / 4) :=
    fun x s h => by rw [he x s h, stripPart]
  set f : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => stripPart (q p) + overStrip p + underStrip p -
    (p.1 / 2, 0, 1 / 2 + p.2 / 4) - (1 - p.1 / 2, 0, 9 / 8 - p.2 / 4) with hf
  have h1 : ∀ x s, s ≤ 7 / 6 → f (x, s) = stripPart (q (x, s)) := fun x s h => by
    simp only [hf]
    rw [overStrip_of_le h, underStrip_of_le (h.trans (by norm_num))]
    abel
  have h2 : ∀ x s, 1 ≤ s → s ≤ 17 / 6 → f (x, s) = overStrip (x, s) := fun x s h h' => by
    simp only [hf]
    rw [hs x s (Or.inr (by linarith)), underStrip_of_le h']
    abel
  have h3 : ∀ x s, 4 / 3 ≤ s → f (x, s) = underStrip (x, s) := fun x s h => by
    simp only [hf]
    rw [hs x s (Or.inr (by linarith)), overStrip_of_ge h]
    abel
  have hfc : ContDiff ℝ ∞ f := ((((contDiff_stripPart hq.contDiff).add contDiff_overStrip).add
    contDiff_underStrip).sub (by fun_prop)).sub (by fun_prop)
  obtain ⟨F, hF, hFp, hFe⟩ := Aarhus.Closure.exists_contDiff_periodic (T := 7 / 2) (by norm_num)
    hfc (σ := min δ (1 / 3)) (by positivity) fun x s hs' => by
      have h4 := (abs_lt.1 (hs'.trans_le (min_le_right _ _)))
      rw [h3 _ _ (by linarith), h1 _ _ (by linarith), underStrip_of_ge (by simp only; linarith),
        hs _ _ (Or.inl ((le_abs_self s).trans_lt (hs'.trans_le (min_le_left _ _))))]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only
      ring
  refine ⟨F, hF, hFp, fun x s h => ?_, fun x s h => ?_, fun x s h => ?_⟩
  · rw [hFe x s ⟨h.1, h.2.trans (by norm_num)⟩, h1 x s (h.2.trans (by norm_num))]
  · rw [hFe x s ⟨by linarith [h.1], h.2.trans (by norm_num)⟩, h2 x s h.1 (h.2.trans (by norm_num))]
  · rw [hFe x s ⟨by linarith [h.1], h.2⟩, h3 x s (by linarith [h.1])]

/-- Maps of the plane that agree on a slab have the same derivatives there. -/
theorem fderiv_eq_of_slab {f g : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : ∀ x, ∀ s ∈ Icc a b, f (x, s) = g (x, s)) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc a b) : fderiv ℝ f p = fderiv ℝ g p := by
  have hu : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc a b) p :=
    uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Icc hab _ hp)
  rw [← (hf p).fderivWithin hu, ← (hg p).fderivWithin hu]
  exact fderivWithin_congr (fun y hy => h y.1 y.2 hy.2) (h p.1 p.2 hp)

/-- The bend is an immersion on the left of its centre line. -/
theorem injective_fderiv_bendMap {p : ℝ × ℝ} (hp : p.1 < 1 / 2) :
    Injective (fderiv ℝ (bendMap id (1 / 2)) p) := by
  have h : 0 < det2 (fderiv ℝ (bendMap id (1 / 2)) p (1, 0))
    (fderiv ℝ (bendMap id (1 / 2)) p (0, 1)) := det2_fderiv_bendMap_pos isIncrDiffeo_id hp
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, w⟩ hv
  have e : (v, w) = v • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, map_smul] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have h3 := h.ne'
  simp only [det2] at h3
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h3) ((mul_eq_zero.1 ?_).resolve_right h3)
  · linear_combination (fderiv ℝ (bendMap id (1 / 2)) p (0, 1)).2 * h1 -
      (fderiv ℝ (bendMap id (1 / 2)) p (0, 1)).1 * h2
  · linear_combination (fderiv ℝ (bendMap id (1 / 2)) p (1, 0)).1 * h2 -
      (fderiv ℝ (bendMap id (1 / 2)) p (1, 0)).2 * h1

namespace IsClosedStrip

variable {F : ℝ × ℝ → ℝ × ℝ × ℝ} {x s : ℝ}

/-- The abscissas of a flat strip lie between `0` and `1`. -/
theorem _root_.Kirby.IsFlatStrip.mem_Ioo (hq : IsFlatStrip q (3 / 8) η)
    (hx : x ∈ Icc (3 / 8 - η) (3 / 8 + η)) : x ∈ Ioo (0 : ℝ) 1 := by
  have h := (hq.mem (x, 0) ⟨hx, le_rfl, zero_le_one⟩).1
  rwa [hq.apply_zero] at h

/-- The closed strip projects without folds to the plane of the diagram. -/
theorem injective_fderiv (hF : IsClosedStrip q F) (hq : IsFlatStrip q (3 / 8) η)
    (hx : x ∈ Icc (3 / 8 - η) (3 / 8 + η)) (s : ℝ) : Injective (fderiv ℝ (proj ∘ F) (x, s)) := by
  have hd : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ (proj ∘ f) :=
    fun hf => (hf.fst.prodMk hf.snd.snd).differentiable (by simp)
  have hb := (contDiff_bendMap (f := id) contDiff_id (1 / 2)).differentiable (by simp)
  have hx1 := hq.mem_Ioo hx
  have key : ∀ s ∈ Icc (0 : ℝ) (7 / 2), Injective (fderiv ℝ (proj ∘ F) (x, s)) := fun s hs => by
    obtain h1 | h1 := le_total s 1
    · rw [fderiv_eq_of_slab one_pos (hd hF.contDiff) (hd (contDiff_stripPart hq.contDiff))
        (fun x s hs => congrArg proj (hF.strip x s hs)) (p := (x, s)) ⟨hs.1, h1⟩]
      refine injective_fderiv_of_scale (hd hq.contDiff) one_ne_zero one_ne_zero one_half_pos.ne'
        (l := 1 / 4) (by norm_num) (b := 0) (d := 0) (e := 0) (r := 1 / 2)
        (Eventually.of_forall fun p => ?_) ?_
      · simp only [Function.comp, stripPart, proj, one_mul, add_zero]
        exact Prod.ext (by ring) (by ring)
      · simpa using hq.injective_fderiv (x, s) ⟨hx, hs.1, h1⟩
    obtain h2 | h2 := le_total s (5 / 2)
    · rw [fderiv_eq_of_slab (by norm_num) (hd hF.contDiff) (hd contDiff_overStrip)
        (fun x s hs => congrArg proj (hF.top x s hs)) (p := (x, s)) ⟨h1, h2⟩]
      refine injective_fderiv_of_scale hb (m := 1 / 2) (by norm_num) two_ne_zero one_ne_zero
        (l := 1 / 8) (by norm_num) (b := 0) (d := -2) (e := 0) (r := 3 / 4)
        (Eventually.of_forall fun p => ?_) ?_
      · have e : (1 / 2 * p.1 + 0, 2 * p.2 + -2) = (p.1 / 2, 2 * p.2 - 2) :=
          Prod.ext (by simp only; ring) (by simp only; ring)
        simp only [Function.comp, overStrip, proj, e]
        exact Prod.ext (by ring) (by ring)
      · exact injective_fderiv_bendMap (by simp only; linarith [hx1.2])
    · rw [fderiv_eq_of_slab (by norm_num) (hd hF.contDiff) (hd contDiff_underStrip)
        (fun x s hs => congrArg proj (hF.bottom x s hs)) (p := (x, s)) ⟨h2, hs.2⟩]
      refine injective_fderiv_of_scale hb (m := 1 / 2) (by norm_num) (n := -1) (by norm_num)
        one_ne_zero (l := -1 / 4) (by norm_num) (b := 0) (d := 7 / 2) (e := 0) (r := 1 / 2)
        (Eventually.of_forall fun p => ?_) ?_
      · have e : (1 / 2 * p.1 + 0, -1 * p.2 + 7 / 2) = (p.1 / 2, 7 / 2 - p.2) :=
          Prod.ext (by simp only; ring) (by simp only; ring)
        simp only [Function.comp, underStrip, proj, e]
        exact Prod.ext (by ring) (by ring)
      · exact injective_fderiv_bendMap (by simp only; linarith [hx1.2])
  have hp : Periodic (fun s => fderiv ℝ (proj ∘ F) (x, s)) (7 / 2) := fun s => by
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := proj ∘ F) (x := (x, s)) ((0 : ℝ), (7 / 2 : ℝ))
    simp only [Prod.mk_add_mk, add_zero] at h
    refine h.symm.trans (congrArg (fun f => fderiv ℝ f (x, s)) (funext fun p => congrArg proj ?_))
    have e : p + ((0 : ℝ), (7 / 2 : ℝ)) = (p.1, p.2 + 7 / 2) := Prod.ext (add_zero _) rfl
    rw [e, hF.periodic]
  obtain ⟨s', hs', e⟩ := hp.exists_mem_Ico₀ (by norm_num) s
  rw [show fderiv ℝ (proj ∘ F) (x, s) = fderiv ℝ (proj ∘ F) (x, s') from e]
  exact key s' ⟨hs'.1, hs'.2.le⟩

/-- Where the points of the closed strip lie: in the strip, in the maximum, on the right, and in the
minimum. -/
theorem cases (hF : IsClosedStrip q F) (hq : IsFlatStrip q (3 / 8) η)
    (hx : x ∈ Icc (3 / 8 - η) (3 / 8 + η)) (hs : s ∈ Ico (0 : ℝ) (7 / 2)) :
    (s < 1 ∧ (F (x, s)).1 < 1 / 2 ∧ (F (x, s)).2.2 ∈ Ico (1 / 2 : ℝ) (3 / 4) ∧
        (s = 0 → (F (x, s)).2.2 = 1 / 2)) ∨
      (s ∈ Icc (1 : ℝ) (3 / 2) ∧ 3 / 4 ≤ (F (x, s)).2.2) ∨
      (s ∈ Ioc (3 / 2 : ℝ) (5 / 2) ∧ F (x, s) = (1 - x / 2, 0, 9 / 8 - s / 4)) ∨
      (5 / 2 < s ∧ (F (x, s)).2.2 < 1 / 2) := by
  have hx1 := hq.mem_Ioo hx
  obtain h1 | h1 := lt_or_ge s 1
  · refine Or.inl ⟨h1, ?_⟩
    obtain ⟨h2, -, h3, h4⟩ := hq.mem (x, s) ⟨hx, hs.1, h1.le⟩
    rw [hF.strip x s ⟨hs.1, h1.le⟩, stripPart]
    refine ⟨by simp only; linarith [h2.2], ⟨by simp only; linarith [h3.1], ?_⟩, ?_⟩
    · obtain rfl | h5 := hs.1.eq_or_lt
      · rw [hq.apply_zero]
        norm_num
      · have := (h4 ⟨h5, h1⟩).2
        simp only
        linarith
    · rintro rfl
      rw [hq.apply_zero]
      norm_num
  obtain h2 | h2 := le_or_gt s (3 / 2)
  · refine Or.inr (Or.inl ⟨⟨h1, h2⟩, ?_⟩)
    rw [hF.top x s ⟨h1, by linarith⟩, overStrip]
    have h3 := smoothHump_le_bendMap_snd id (C := 1 / 2) (p := (x / 2, 2 * s - 2))
      (by simp only; linarith [hx1.2])
    have h4 := min_le_smoothHump (2 * s - 2)
    have h5 : 0 ≤ min (2 * s - 2) (1 - (2 * s - 2)) := le_min (by linarith) (by linarith)
    simp only at h3 ⊢
    linarith
  obtain h3 | h3 := le_or_gt s (5 / 2)
  · refine Or.inr (Or.inr (Or.inl ⟨⟨h2, h3⟩, ?_⟩))
    rw [hF.top x s ⟨h1, h3⟩, overStrip_of_ge (by simp only; linarith)]
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_⟩))
    rw [hF.bottom x s ⟨h3.le, hs.2.le⟩, underStrip]
    have h4 := smoothHump_le_bendMap_snd id (C := 1 / 2) (p := (x / 2, 7 / 2 - s))
      (by simp only; linarith [hx1.2])
    have h5 := Curve.smoothHump_pos (show 0 < 7 / 2 - s by linarith [hs.2])
      (show 7 / 2 - s < 1 by linarith)
    simp only at h4 ⊢
    linarith

/-- The closed strip is embedded, one period long. -/
theorem injOn (hF : IsClosedStrip q F) (hq : IsFlatStrip q (3 / 8) η) :
    InjOn F (Icc (3 / 8 - η) (3 / 8 + η) ×ˢ Ico 0 (7 / 2)) := by
  have hb := injOn_bendMap (f := id) injective_id (1 / 2)
  have htop : ∀ {x s x' s' : ℝ}, x < 1 → x' < 1 → overStrip (x, s) = overStrip (x', s') →
      x = x' ∧ s = s' := fun h h' e => by
    simp only [overStrip, Prod.mk.injEq, true_and, add_right_inj] at e
    have := hb (by simp only [mem_ofPred_eq]; linarith) (by simp only [mem_ofPred_eq]; linarith)
      (Prod.ext e.1 ((div_left_inj' (by norm_num)).1 e.2))
    simp only [Prod.mk.injEq] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hbot : ∀ {x s x' s' : ℝ}, x < 1 → x' < 1 → underStrip (x, s) = underStrip (x', s') →
      x = x' ∧ s = s' := fun h h' e => by
    simp only [underStrip, Prod.mk.injEq, true_and, sub_right_inj] at e
    have := hb (by simp only [mem_ofPred_eq]; linarith) (by simp only [mem_ofPred_eq]; linarith)
      (Prod.ext e.1 ((div_left_inj' (by norm_num)).1 e.2))
    simp only [Prod.mk.injEq] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hreg : ∀ {x s : ℝ}, x ∈ Icc (3 / 8 - η) (3 / 8 + η) → s ∈ Ico (0 : ℝ) (7 / 2) →
      (s < 1 ∧ (F (x, s)).1 < 1 / 2 ∧ 1 / 2 ≤ (F (x, s)).2.2 ∧ (F (x, s)).2.2 < 3 / 4) ∨
        (s ∈ Icc (1 : ℝ) (5 / 2) ∧ 1 / 2 ≤ (F (x, s)).2.2 ∧
          (3 / 4 ≤ (F (x, s)).2.2 ∨ 1 / 2 < (F (x, s)).1)) ∨
        (5 / 2 < s ∧ (F (x, s)).2.2 < 1 / 2) := fun {x s} hx hs => by
    obtain ⟨h1, h2, h3, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h := hF.cases hq hx hs
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨⟨h1.1, by linarith [h1.2]⟩, by linarith, Or.inl h2⟩)
    · refine Or.inr (Or.inl ⟨⟨by linarith [h1.1], h1.2⟩, ?_⟩)
      have := (hq.mem_Ioo hx).2
      rw [h2]
      exact ⟨by simp only; linarith [h1.2], Or.inr (by simp only; linarith)⟩
    · exact Or.inr (Or.inr h)
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨x', s'⟩ ⟨hx', hs'⟩ e
  have h1 := hreg hx hs
  have h2 := hreg hx' hs'
  have hx1 := (hq.mem_Ioo hx).2
  have hx1' := (hq.mem_Ioo hx').2
  rw [← e] at h2
  obtain ⟨h, h3, h4, h5⟩ | ⟨h, h3, h4⟩ | ⟨h, h3⟩ := h1 <;>
    obtain ⟨h', h3', h4', h5'⟩ | ⟨h', h3', h4'⟩ | ⟨h', h3'⟩ := h2
  · rw [hF.strip x s ⟨hs.1, h.le⟩, hF.strip x' s' ⟨hs'.1, h'.le⟩] at e
    simp only [stripPart, Prod.mk.injEq] at e
    exact hq.injOn ⟨hx, hs.1, h.le⟩ ⟨hx', hs'.1, h'.le⟩ (Prod.ext (by linarith [e.1])
      (Prod.ext e.2.1 (by linarith [e.2.2])))
  · obtain h4' | h4' := h4' <;> linarith
  · linarith
  · obtain h4 | h4 := h4 <;> linarith
  · rw [hF.top x s h, hF.top x' s' h'] at e
    exact Prod.ext_iff.2 (htop hx1 hx1' e)
  · linarith
  · linarith
  · linarith
  · rw [hF.bottom x s ⟨h.le, hs.2.le⟩, hF.bottom x' s' ⟨h'.le, hs'.2.le⟩] at e
    exact Prod.ext_iff.2 (hbot hx1 hx1' e)

/-- The closed strip lies in the open box. -/
theorem mem_openBox (hF : IsClosedStrip q F) (hq : IsFlatStrip q (3 / 8) η)
    (hx : x ∈ Icc (3 / 8 - η) (3 / 8 + η)) (s : ℝ) : F (x, s) ∈ openBox 1 1 := by
  have hx1 := hq.mem_Ioo hx
  obtain ⟨s, hs, e⟩ :=
    (show Periodic (fun s => F (x, s)) (7 / 2) from hF.periodic x).exists_mem_Ico₀ (by norm_num) s
  rw [show F (x, _) = F (x, s) from e]
  obtain h1 | h1 := le_total s 1
  · obtain ⟨h2, h3, h4, -⟩ := hq.mem (x, s) ⟨hx, hs.1, h1⟩
    rw [hF.strip x s ⟨hs.1, h1⟩, stripPart]
    refine ⟨?_, ?_, h3.1, h3.2, ?_, ?_⟩ <;> simp only <;> linarith [h2.1, h2.2, h4.1, h4.2]
  have hbend : ∀ t, (bendMap id (1 / 2) (x / 2, t)).1 ∈ Ioo (0 : ℝ) 1 ∧
      min t (1 - t) ≤ (bendMap id (1 / 2) (x / 2, t)).2 ∧
        (bendMap id (1 / 2) (x / 2, t)).2 < 1 := fun t => by
    have h0 : x / 2 ≤ 1 / 2 := by linarith [hx1.2]
    have h2 := bend_abscissa_mem (C := 1 / 2) (p := (x / 2, t)) h0
    have h3 := smoothHump_le_bendMap_snd id (C := 1 / 2) (p := (x / 2, t)) h0
    have h4 := bendMap_snd_le id (C := 1 / 2) (p := (x / 2, t)) h0
    exact ⟨⟨lt_of_lt_of_le (by simp only; linarith [hx1.1]) h2.1,
      h2.2.trans_lt (by simp only; linarith [hx1.1])⟩, (min_le_smoothHump t).trans h3,
      h4.trans_lt (by simp only; linarith [hx1.1])⟩
  obtain h2 | h2 := le_total s (5 / 2)
  · obtain ⟨h3, h4, h5⟩ := hbend (2 * s - 2)
    have h6 : -2 ≤ min (2 * s - 2) (1 - (2 * s - 2)) := le_min (by linarith) (by linarith)
    rw [hF.top x s ⟨h1, h2⟩, overStrip]
    refine ⟨h3.1, h3.2, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  · obtain ⟨h3, h4, h5⟩ := hbend (7 / 2 - s)
    have h6 : 0 ≤ min (7 / 2 - s) (1 - (7 / 2 - s)) := le_min (by linarith [hs.2]) (by linarith)
    rw [hF.bottom x s ⟨h2, hs.2.le⟩, underStrip]
    refine ⟨h3.1, h3.2, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

/-- The lines of the closed strip. -/
theorem range_eq (hF : IsClosedStrip q F) (x : ℝ) : (range fun s => F (x, s)) = closedLine q x := by
  have h1 : (range fun s => F (x, s)) = (fun s => F (x, s)) '' Icc 0 (7 / 2) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    obtain ⟨s', hs, e⟩ :=
      (show Periodic (fun s => F (x, s)) (7 / 2) from hF.periodic x).exists_mem_Ico₀ (by norm_num) s
    exact ⟨s', ⟨hs.1, hs.2.le⟩, e.symm⟩
  have h2 : Icc (0 : ℝ) (7 / 2) = Icc 0 1 ∪ Icc (3 / 2) (5 / 2) ∪ (Icc 1 (3 / 2) ∪
      Icc (5 / 2) (7 / 2)) := by
    ext s
    simp only [mem_Icc, mem_union]
    constructor
    · rintro ⟨h, h'⟩
      rcases le_total s 1 with h1 | h1 <;> rcases le_total s (3 / 2) with h2 | h2 <;>
        rcases le_total s (5 / 2) with h3 | h3 <;> tauto
    · rintro ((h | h) | (h | h)) <;> constructor <;> linarith [h.1, h.2]
  rw [h1, h2, image_union, image_union, image_union, closedLine]
  congr 2
  · rw [singleton_prod, image_image, image_image]
    exact image_congr (hF.strip x)
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      simp only
      rw [hF.top x s ⟨by linarith [hs.1], hs.2⟩, overStrip_of_ge (by simp only; linarith [hs.1])]
      exact ⟨rfl, rfl, by simp only; linarith [hs.2], by simp only; linarith [hs.1]⟩
    · rintro ⟨h3, h4, h5⟩
      refine ⟨9 / 2 - 4 * p.2.2, ⟨by linarith [h5.2], by linarith [h5.1]⟩, ?_⟩
      simp only
      rw [hF.top x _ ⟨by linarith [h5.2], by linarith [h5.1]⟩,
        overStrip_of_ge (by simp only; linarith [h5.2])]
      exact Prod.ext h3.symm (Prod.ext h4.symm (by simp only; ring))
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨2 * s - 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, ?_⟩
      simp only
      rw [hF.top x s ⟨hs.1, by linarith [hs.2]⟩, overStrip]
      exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨1 + t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only
      rw [hF.top x _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, overStrip,
        show 2 * (1 + t / 2) - 2 = t by ring]
      exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨_, ⟨7 / 2 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, ?_⟩
      simp only
      rw [hF.bottom x s hs, underStrip]
      exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨7 / 2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only
      rw [hF.bottom x _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, underStrip, sub_sub_cancel]
      exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))

end IsClosedStrip

/-- A smooth decreasing change of parameter of the closed strips.  It makes a time `4` of a period,
and round a height on the right it is affine. -/
theorem exists_timing {d h : ℝ} (hh : 0 < h) (hh' : 32 * h ≤ 7 / 2) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, deriv θ t < 0) ∧ (∀ t, θ (t + 4) = θ t - 7 / 2) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, θ t = 9 / 2 - 4 * (d + 2 * h * t) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.stair (fun n => n) ((t + 1) / 2) :=
    (Real.contDiff_stair _).comp ((contDiff_id.add contDiff_const).div_const 2)
  refine ⟨fun t => 9 / 2 - 4 * (d + 2 * h * t) -
    (7 / 2 - 32 * h) * Real.stair (fun n => n) ((t + 1) / 2), ?_, fun t => ?_, fun t => ?_,
      fun t ht => ?_⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 9 / 2 - 4 * (d + 2 * h * t)).sub
      (contDiff_const.mul hs)
  · have h1 := Int.ceil_lt_add_one ((t + 1) / 4)
    have h2 := Int.le_ceil ((t + 1) / 4)
    have h3 := (Real.hasDerivAt_stair (fun n => n) (q := ⌈(t + 1) / 4⌉ - 1) (τ := (t + 1) / 2)
      (by push_cast; linarith) (by push_cast; linarith)).comp t
      (((hasDerivAt_id t).add_const 1).div_const 2)
    have h4 := (((((hasDerivAt_id t).const_mul (2 * h)).const_add d).const_mul 4).const_sub
      (9 / 2)).sub (h3.const_mul (7 / 2 - 32 * h))
    have h5 := (Real.smoothTransition.monotone.deriv_nonneg (x := (t + 1) / 2 -
      2 * ((⌈(t + 1) / 4⌉ - 1 : ℤ) : ℝ) - 1))
    refine h4.deriv.trans_lt ?_
    push_cast at h5 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hh') h5]
  · have h1 := Real.stair_shift (fun n => n) 1 ((t + 1) / 2)
    have h2 : Real.stair (fun n => ((n + 1 : ℤ) : ℝ)) ((t + 1) / 2) =
        Real.stair (fun n => n) ((t + 1) / 2) + 1 := by
      simp only [Real.stair]
      push_cast
      ring
    rw [h2] at h1
    beta_reduce
    rw [show (t + 4 + 1) / 2 = (t + 1) / 2 + 2 * (1 : ℤ) by push_cast; ring, ← h1]
    ring
  · beta_reduce
    rw [Real.stair_of_mem_Icc _ (q := 0) (by push_cast; linarith [ht.1])
      (by push_cast; linarith [ht.2])]
    simp

/-- **The annulus of a closed strip**, with its lines over the abscissas from `3 / 8` to
`3 / 8 - 4 * r`.  On the right, round the height `d`, it is parametrised by the height; along the
strip it follows the lines of the strip. -/
theorem exists_annulus {r d h : ℝ} (hq : IsFlatStrip q (3 / 8) η)
    (hr : 0 < r) (hη : 4 * r ≤ η) (hh : 0 < h) (hd : 1 / 2 < d - 2 * h) (hd' : d + 2 * h < 3 / 4) :
    ∃ (a : ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ → ℝ), IsFlatPiece a (Ico (-1) 3 ×ˢ Icc 0 1) ∧
      (∀ t u, a (t + 4, u) = a (t, u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (range fun t => a (t, u)) = closedLine q (3 / 8 - 4 * r * u)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        a (t, u) = (13 / 16 + 2 * r * u, 0, d + 2 * h * t)) ∧
      (∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, 1 / 2 < (a (t, u)).1 →
        2 * h ≤ |(a (t, u)).2.2 - d|) ∧
      ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (a (t, u)).1 < 1 / 2 → (a (t, u)).2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4) →
        σ t ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ σ t ∧ deriv σ t ≠ 0 ∧
          ∀ᶠ t' in 𝓝 t, ∀ v ∈ Icc (0 : ℝ) 1,
            a (t', v) = stripPart (q (3 / 8 - 4 * r * v, σ t')) := by
  obtain ⟨F, hF⟩ := hq.exists_isClosedStrip
  obtain ⟨θ, hθ, hθd, hθp, hθ1⟩ := exists_timing (d := d) hh (by linarith)
  have hanti : StrictAnti θ := strictAnti_of_deriv_neg hθd
  have hT : (0 : ℝ) < 7 / 2 := by norm_num
  have hθk : ∀ t (k : ℤ), θ (t + k * 4) = θ t - k * (7 / 2) := fun t k => by
    have h1 : Periodic (fun t => θ t + 7 / 8 * t) 4 := fun t => by
      beta_reduce
      rw [hθp]
      ring
    have h2 : θ (t + k * 4) + 7 / 8 * (t + k * 4) = θ t + 7 / 8 * t := h1.int_mul k t
    linarith
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, 3 / 8 - 4 * r * u ∈ Icc (3 / 8 - η) (3 / 8 + η) := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hq.pos]⟩
  set σ : ℝ → ℝ := fun t => toIcoMod hT 0 (θ t) with hσ
  have hσm : ∀ t, σ t ∈ Ico (0 : ℝ) (7 / 2) := fun t => by
    simpa using toIcoMod_mem_Ico hT 0 (θ t)
  have hσF : ∀ x t, F (x, θ t) = F (x, σ t) := fun x t => by
    have h1 : Periodic (fun s => F (x, s)) (7 / 2) := hF.periodic x
    exact (h1.sub_zsmul_eq (toIcoDiv hT 0 (θ t))).symm
  have hσe : ∀ t t', σ t = σ t' → ∃ k : ℤ, t = t' + k * 4 := fun t t' e => by
    obtain ⟨k, hk⟩ := (toIcoMod_eq_toIcoMod hT).1 e
    refine ⟨k, hanti.injective ?_⟩
    rw [hθk]
    rw [zsmul_eq_mul] at hk
    linarith
  refine ⟨fun p => F (3 / 8 - 4 * r * p.2, θ p.1), σ, ⟨?_, ?_, ?_, ?_⟩, fun t u => ?_,
    fun u hu => ?_, fun t ht u hu => ?_, fun t ht u hu h1 => ?_, fun t u hu h1 h2 => ?_⟩
  · exact hF.contDiff.comp ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
      (hθ.comp contDiff_fst))
  · rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ e
    simp only [hσF] at e
    have h1 := hF.injOn hq ⟨hx u hu, hσm t⟩ ⟨hx u' hu', hσm t'⟩ e
    simp only [Prod.mk.injEq] at h1
    obtain ⟨k, hk⟩ := hσe t t' h1.2
    have h2 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have h4 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    rw [h2, Int.cast_zero, zero_mul, add_zero] at hk
    exact Prod.ext hk (mul_left_cancel₀ (mul_pos four_pos hr).ne' (by linarith [h1.1]))
  · exact fun p hp => hF.mem_openBox hq (hx _ hp.2) _
  · intro p hp
    have h1 := hF.injective_fderiv hq (hx _ hp.2) (θ p.1)
    have h0 := hasFDerivAt_id (𝕜 := ℝ) p
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (3 / 8 - 4 * r * p.2, θ p.1)) _ p :=
      ((h0.snd.const_mul (4 * r)).const_sub (3 / 8)).prodMk
        ((hθ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p h0.fst)
    have h3 := ((hF.contDiff.fst.prodMk hF.contDiff.snd.snd).differentiable (by simp)
      (3 / 8 - 4 * r * p.2, θ p.1)).hasFDerivAt.comp p h2
    rw [show proj ∘ (fun p : ℝ × ℝ => F (3 / 8 - 4 * r * p.2, θ p.1)) =
      (fun p => ((F p).1, (F p).2.2)) ∘ fun p : ℝ × ℝ => (3 / 8 - 4 * r * p.2, θ p.1) from rfl,
      h3.fderiv]
    refine h1.comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h4 : -(4 * r * v.2) = 0 := congrArg Prod.fst hv
    have h5 : deriv θ p.1 * v.1 = 0 := congrArg Prod.snd hv
    exact Prod.ext ((mul_eq_zero.1 h5).resolve_left (hθd _).ne)
      ((mul_eq_zero.1 (neg_eq_zero.1 h4)).resolve_left (by positivity))
  · beta_reduce
    rw [hθp, ← hF.periodic _ (θ t - 7 / 2), sub_add_cancel]
  · rw [← hF.range_eq]
    have h1 : Surjective θ := fun s => by
      obtain ⟨n, hn⟩ := exists_nat_ge |s - θ 0|
      have h2 := hθk 0 n
      have h3 := hθk 0 (-n)
      push_cast at h2 h3
      have h4 := abs_le.1 hn
      have h5 : (0 : ℝ) ≤ n := n.cast_nonneg
      exact mem_range_of_exists_le_of_exists_ge hθ.continuous ⟨_, h2.trans_le (by linarith)⟩
        ⟨_, le_of_le_of_eq (by linarith) h3.symm⟩
    exact h1.range_comp fun s => F (3 / 8 - 4 * r * u, s)
  · have h1 : |h * t| ≤ h := by
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le (abs_le.2 ht)
    have h2 := abs_le.1 h1
    beta_reduce
    rw [hθ1 t ht, hF.top _ _ ⟨by linarith, by linarith⟩, overStrip_of_ge (by simp only; linarith)]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
  · by_contra! h2
    simp only [hσF] at h1 h2
    have h3 := abs_lt.1 h2
    obtain ⟨-, h4, -⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ := hF.cases hq (hx u hu) (hσm t)
    · linarith
    · linarith
    · rw [h4] at h3
      simp only at h3
      have h5 : |(9 / 8 - σ t / 4 - d) / (2 * h)| < 1 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hh), div_lt_one (mul_pos two_pos hh)]
        exact abs_lt.2 h3
      have h6 := abs_lt.1 h5
      have h7 : θ ((9 / 8 - σ t / 4 - d) / (2 * h)) = σ t := by
        rw [hθ1 _ ⟨h6.1.le, h6.2.le⟩, mul_div_cancel₀ _ (mul_pos two_pos hh).ne']
        ring
      obtain ⟨k, hk⟩ := hσe t ((9 / 8 - σ t / 4 - d) / (2 * h)) (by
        show σ t = toIcoMod hT 0 (θ _)
        rw [h7, (toIcoMod_eq_self hT).2 (by simpa using hσm t)])
      have h8 : (k : ℝ) < 1 := by linarith [ht.2, h6.1]
      have h9 : (0 : ℝ) < k := by linarith [ht.1, h6.2]
      have h10 : k < 1 := by exact_mod_cast h8
      have h11 : 0 < k := by exact_mod_cast h9
      omega
    · linarith
  · simp only [hσF] at h1 h2
    have h3 : σ t ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h3, -, -, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ := hF.cases hq (hx u hu) (hσm t)
      · exact ⟨(hσm t).1.lt_of_ne fun e => h2.1.ne (h4 e.symm).symm, h3⟩
      · linarith [h2.2]
      · rw [h4] at h1
        simp only at h1
        linarith [(hq.mem_Ioo (hx u hu)).2]
      · linarith [h2.1]
    have h4 : ∀ᶠ t' in 𝓝 t, σ t' = θ t' - toIcoDiv hT 0 (θ t) • (7 / 2) ∧ σ t' ∈ Icc (0 : ℝ) 1 := by
      have h5 : ∀ᶠ t' in 𝓝 t, θ t' - toIcoDiv hT 0 (θ t) • (7 / 2) ∈ Ioo (0 : ℝ) 1 :=
        (hθ.continuous.sub continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h3)
      filter_upwards [h5] with t' h5
      have h6 : σ t' = θ t' - toIcoDiv hT 0 (θ t) • (7 / 2) :=
        (toIcoMod_eq_iff hT).2 ⟨⟨h5.1.le, by linarith [h5.2]⟩, _, (sub_add_cancel _ _).symm⟩
      exact ⟨h6, h6 ▸ Ioo_subset_Icc_self h5⟩
    have h5 : HasDerivAt σ (deriv θ t) t :=
      (((hθ.differentiable (by simp) t).hasDerivAt).sub_const _).congr_of_eventuallyEq
        (h4.mono fun _ h => h.1)
    refine ⟨h3, h5.differentiableAt, h5.deriv ▸ (hθd t).ne, h4.mono fun t' h v hv => ?_⟩
    exact (hσF _ _).trans (hF.strip _ _ h.2)

end Kirby

end
