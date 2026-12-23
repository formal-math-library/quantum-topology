/-
Flat strips in the cube.
-/
import Canon.Tangle.Diagram
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Flat strips

A flat strip leads from the bottom of the cube to the top.  It projects without folds to the plane
of the diagram, so that the lines along it are parallels of each other for the blackboard framing.

## Main definitions

* `Kirby.IsFlatStrip q c η`: the strip `q` of half width `η` round the abscissa `c`.
* `Kirby.stackStrip q q'`: the strip `q'` on top of the strip `q`.

## Main results

* `Kirby.IsFlatStrip.stack`: flat strips on top of each other.
* `Kirby.IsFlatStrip.place`: a flat strip in a part of the cube.
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

/-- The strip of half width `η` round the vertical line over `c`. -/
def stripAt (c η : ℝ) : Set (ℝ × ℝ) :=
  Icc (c - η) (c + η) ×ˢ Icc 0 1

/-- The map `q` embeds a strip of the half width `η` into the cube, from the bottom to the top.
Near these faces it is the vertical strip round `c`, and its image projects without folds to the
plane of the diagram. -/
structure IsFlatStrip (q : ℝ × ℝ → ℝ × ℝ × ℝ) (c η : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  pos : 0 < η
  ends : ∃ δ > 0, ∀ x z, z < δ ∨ 1 - δ < z → q (x, z) = (x, 0, z)
  injOn : InjOn q (stripAt c η)
  mem : ∀ p ∈ stripAt c η, (q p).1 ∈ Ioo 0 1 ∧ (q p).2.1 ∈ Ioo (-1) 1 ∧
    (q p).2.2 ∈ Icc 0 1 ∧ (p.2 ∈ Ioo 0 1 → (q p).2.2 ∈ Ioo 0 1)
  injective_fderiv : ∀ p ∈ stripAt c η, Injective (fderiv ℝ (proj ∘ q) p)

variable {q q' : ℝ × ℝ → ℝ × ℝ × ℝ} {c η η' : ℝ}

/-- The derivative of the picture of a strip. -/
theorem fderiv_proj_comp (hq : Differentiable ℝ q) (p v : ℝ × ℝ) :
    fderiv ℝ (proj ∘ q) p v = ((fderiv ℝ q p v).1, (fderiv ℝ q p v).2.2) := by
  have h := (hq p).hasFDerivAt
  exact DFunLike.congr_fun (h.fst.prodMk h.snd.snd).fderiv v

/-- Changes of scale on both sides of a map of the plane do not change its rank. -/
theorem injective_fderiv_of_scale {f g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {m n k l b d e r : ℝ}
    (hg : Differentiable ℝ g) (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (h : f =ᶠ[𝓝 p] fun p => (k * (g (m * p.1 + b, n * p.2 + d)).1 + e,
      l * (g (m * p.1 + b, n * p.2 + d)).2 + r))
    (hi : Injective (fderiv ℝ g (m * p.1 + b, n * p.2 + d))) : Injective (fderiv ℝ f p) := by
  have h0 := hasFDerivAt_id (𝕜 := ℝ) p
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (m * p.1 + b, n * p.2 + d)) _ p :=
    ((h0.fst.const_mul m).add_const b).prodMk ((h0.snd.const_mul n).add_const d)
  have h2 := (hg (m * p.1 + b, n * p.2 + d)).hasFDerivAt.comp p h1
  have h3 := ((h2.fst.const_mul k).add_const e).prodMk ((h2.snd.const_mul l).add_const r)
  have h4 := (h.hasFDerivAt_iff.2 h3).fderiv
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [h4] at hv
  have h5 : fderiv ℝ g (m * p.1 + b, n * p.2 + d) (m * v.1, n * v.2) = 0 := by
    have e1 := congrArg Prod.fst hv
    have e2 := congrArg Prod.snd hv
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hk) ((mul_eq_zero.1 e2).resolve_left hl)
  have h6 := (injective_iff_map_eq_zero _).1 hi _ h5
  simp only [Prod.mk_eq_zero, mul_eq_zero, hm, hn, false_or] at h6
  exact Prod.ext h6.1 h6.2

/-- The vertical strip. -/
theorem isFlatStrip_vertical (hη : 0 < η) (hc : 0 < c - η ∧ c + η < 1) :
    IsFlatStrip (fun p => (p.1, 0, p.2)) c η := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  refine ⟨hd, hη, ⟨1, one_pos, fun _ _ _ => rfl⟩, fun p _ p' _ e => ?_, fun p hp => ?_,
    fun p _ => ?_⟩
  · simp only [Prod.mk.injEq, true_and] at e
    exact Prod.ext e.1 e.2
  · exact ⟨⟨hc.1.trans_le hp.1.1, hp.1.2.trans_lt hc.2⟩, ⟨by norm_num, by norm_num⟩, hp.2, id⟩
  · have h : fderiv ℝ (proj ∘ fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) p =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := fderiv_id
    rw [h]
    exact injective_id

theorem stripAt_mono (h : η' ≤ η) : stripAt c η' ⊆ stripAt c η :=
  prod_mono (Icc_subset_Icc (by linarith) (by linarith)) Subset.rfl

theorem IsFlatStrip.mono (h : IsFlatStrip q c η) (hη' : 0 < η') (hη : η' ≤ η) :
    IsFlatStrip q c η' :=
  ⟨h.contDiff, hη', h.ends, h.injOn.mono (stripAt_mono hη),
    fun p hp => h.mem p (stripAt_mono hη hp), fun p hp => h.injective_fderiv p (stripAt_mono hη hp)⟩

theorem IsFlatStrip.apply_zero (h : IsFlatStrip q c η) (x : ℝ) : q (x, 0) = (x, 0, 0) := by
  obtain ⟨δ, hδ, h⟩ := h.ends
  exact h x 0 (Or.inl hδ)

theorem IsFlatStrip.apply_one (h : IsFlatStrip q c η) (x : ℝ) : q (x, 1) = (x, 0, 1) := by
  obtain ⟨δ, hδ, h⟩ := h.ends
  exact h x 1 (Or.inr (by linarith))

/-- Only the ends of a flat strip lie on the bottom and on the top of the cube. -/
theorem IsFlatStrip.snd_snd_eq (h : IsFlatStrip q c η) {p : ℝ × ℝ} (hp : p ∈ stripAt c η) :
    ((q p).2.2 = 0 → p.2 = 0) ∧ ((q p).2.2 = 1 → p.2 = 1) := by
  obtain ⟨x, z⟩ := p
  have h1 := (h.mem _ hp).2.2.2
  obtain h2 | h2 := hp.2.1.eq_or_lt
  · obtain rfl : 0 = z := h2
    simp [h.apply_zero]
  obtain h3 | h3 := hp.2.2.eq_or_lt
  · obtain rfl : z = 1 := h3
    simp [h.apply_one]
  have h4 := h1 ⟨h2, h3⟩
  exact ⟨fun h => absurd h h4.1.ne', fun h => absurd h h4.2.ne⟩

/-! ### Strips on top of each other -/

/-- The strip `q'` on top of the strip `q`. -/
def stackStrip (q q' : ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((q (p.1, 2 * p.2)).1 + (q' (p.1, 2 * p.2 - 1)).1 - p.1,
    (q (p.1, 2 * p.2)).2.1 + (q' (p.1, 2 * p.2 - 1)).2.1,
    (q (p.1, 2 * p.2)).2.2 / 2 + ((q' (p.1, 2 * p.2 - 1)).2.2 + 1) / 2 - p.2)

/-- Below a level above the middle there is the lower strip only. -/
theorem exists_stackStrip_eq_lower (h : IsFlatStrip q' c η) : ∃ ζ > 1 / 2, ∀ p : ℝ × ℝ, p.2 < ζ →
    stackStrip q q' p = ((q (p.1, 2 * p.2)).1, (q (p.1, 2 * p.2)).2.1,
      (q (p.1, 2 * p.2)).2.2 / 2) := by
  obtain ⟨δ, hδ, h⟩ := h.ends
  refine ⟨(1 + δ) / 2, by linarith, fun p hp => ?_⟩
  rw [stackStrip, h p.1 (2 * p.2 - 1) (Or.inl (by linarith))]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Above a level below the middle there is the upper strip only. -/
theorem exists_stackStrip_eq_upper (h : IsFlatStrip q c η) : ∃ ζ < 1 / 2, ∀ p : ℝ × ℝ, ζ < p.2 →
    stackStrip q q' p = ((q' (p.1, 2 * p.2 - 1)).1, (q' (p.1, 2 * p.2 - 1)).2.1,
      ((q' (p.1, 2 * p.2 - 1)).2.2 + 1) / 2) := by
  obtain ⟨δ, hδ, h⟩ := h.ends
  refine ⟨(1 - δ) / 2, by linarith, fun p hp => ?_⟩
  rw [stackStrip, h p.1 (2 * p.2) (Or.inr (by linarith))]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem contDiff_stackStrip (h : ContDiff ℝ ∞ q) (h' : ContDiff ℝ ∞ q') :
    ContDiff ℝ ∞ (stackStrip q q') := by
  have h1 := h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * p.2))
  have h2 := h'.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1))
  exact ((h1.fst.add h2.fst).sub contDiff_fst).prodMk ((h1.snd.fst.add h2.snd.fst).prodMk
    (((h1.snd.snd.div_const 2).add ((h2.snd.snd.add contDiff_const).div_const 2)).sub contDiff_snd))

/-- **Flat strips on top of each other** are flat. -/
theorem IsFlatStrip.stack (h : IsFlatStrip q c η) (h' : IsFlatStrip q' c η) :
    IsFlatStrip (stackStrip q q') c η := by
  obtain ⟨ζ, hζ, hlo⟩ := exists_stackStrip_eq_lower (q := q) h'
  obtain ⟨ζ', hζ', hup⟩ := exists_stackStrip_eq_upper (q' := q') h
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ stripAt c η → (p.2 ≤ 1 / 2 → (p.1, 2 * p.2) ∈ stripAt c η) ∧
      (1 / 2 ≤ p.2 → (p.1, 2 * p.2 - 1) ∈ stripAt c η) := fun {p} hp =>
    ⟨fun h => ⟨hp.1, by linarith [hp.2.1], by linarith⟩, fun h => ⟨hp.1, by linarith, by
      linarith [hp.2.2]⟩⟩
  -- the heights
  have hle : ∀ p ∈ stripAt c η, p.2 ≤ 1 / 2 → (stackStrip q q' p).2.2 ≤ 1 / 2 := fun p hp hz => by
    rw [hlo p (by linarith)]
    have := (h.mem _ ((hmem hp).1 hz)).2.2.1.2
    simp only
    linarith
  have hgt : ∀ p ∈ stripAt c η, 1 / 2 < p.2 → 1 / 2 < (stackStrip q q' p).2.2 := fun p hp hz => by
    rw [hup p (by linarith)]
    obtain h1 | h1 := hp.2.2.lt_or_eq
    · have := ((h'.mem _ ((hmem hp).2 hz.le)).2.2.2
        ⟨by simp only; linarith, by simp only; linarith⟩).1
      simp only
      linarith
    · rw [h1, show (2 : ℝ) * 1 - 1 = 1 by norm_num, h'.apply_one]
      norm_num
  obtain ⟨δ, hδ, he⟩ := h.ends
  obtain ⟨δ', hδ', he'⟩ := h'.ends
  refine ⟨contDiff_stackStrip h.contDiff h'.contDiff, h.pos, ⟨min (min δ δ') 1 / 2, by positivity,
    fun x z hz => ?_⟩, fun p hp p' hp' e => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := min_le_left (min δ δ') 1
    have h2 := min_le_right (min δ δ') 1
    have h3 := min_le_left δ δ'
    have h4 := min_le_right δ δ'
    obtain hz | hz := hz
    · rw [hlo (x, z) (by simp only; linarith), he x (2 * z) (Or.inl (by linarith))]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
    · rw [hup (x, z) (by simp only; linarith), he' x (2 * z - 1) (Or.inr (by linarith))]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
  · obtain hz | hz := le_or_gt p.2 (1 / 2) <;> obtain hz' | hz' := le_or_gt p'.2 (1 / 2)
    · rw [hlo p (by linarith), hlo p' (by linarith)] at e
      simp only [Prod.mk.injEq, div_left_inj' (two_ne_zero (α := ℝ))] at e
      have := h.injOn ((hmem hp).1 hz) ((hmem hp').1 hz') (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 (by linarith [this.2])
    · exact absurd (e ▸ hle p hp hz) (hgt p' hp' hz').not_ge
    · exact absurd (e.symm ▸ hle p' hp' hz') (hgt p hp hz).not_ge
    · rw [hup p (by linarith), hup p' (by linarith)] at e
      simp only [Prod.mk.injEq, div_left_inj' (two_ne_zero (α := ℝ)), add_left_inj] at e
      have := h'.injOn ((hmem hp).2 hz.le) ((hmem hp').2 hz'.le)
        (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 (by linarith [this.2])
  · obtain hz | hz := le_or_gt p.2 (1 / 2)
    · rw [hlo p (by linarith)]
      obtain ⟨h1, h2, h3, h4⟩ := h.mem _ ((hmem hp).1 hz)
      refine ⟨h1, h2, ⟨by simp only; linarith [h3.1], by simp only; linarith [h3.2]⟩, fun h5 => ?_⟩
      refine ⟨?_, by simp only; linarith [h3.2]⟩
      obtain h6 | h6 := hz.lt_or_eq
      · have := (h4 ⟨by simp only; linarith [h5.1], by simp only; linarith⟩).1
        simp only
        linarith
      · rw [h6, mul_one_div_cancel two_ne_zero, h.apply_one]
        norm_num
    · rw [hup p (by linarith)]
      obtain ⟨h1, h2, h3, h4⟩ := h'.mem _ ((hmem hp).2 hz.le)
      refine ⟨h1, h2, ⟨by simp only; linarith [h3.1], by simp only; linarith [h3.2]⟩, fun h5 => ?_⟩
      have := h4 ⟨by simp only; linarith, by simp only; linarith [h5.2]⟩
      exact ⟨by simp only; linarith [this.1], by simp only; linarith [this.2]⟩
  · have hd : ∀ {q : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ q → Differentiable ℝ (proj ∘ q) :=
      fun hq => (hq.fst.prodMk hq.snd.snd).differentiable (by simp)
    obtain hz | hz := le_or_gt p.2 (1 / 2)
    · refine injective_fderiv_of_scale (hd h.contDiff) one_ne_zero two_ne_zero one_ne_zero
        one_half_pos.ne' (b := 0) (d := 0) (e := 0) (r := 0) ?_ ?_
      · filter_upwards [continuous_snd.continuousAt.eventually_lt_const (hz.trans_lt hζ)] with p hp
        simp only [Function.comp, hlo p hp, proj]
        refine Prod.ext ?_ ?_ <;> simp [div_eq_inv_mul]
      · simpa using h.injective_fderiv _ ((hmem hp).1 hz)
    · refine injective_fderiv_of_scale (hd h'.contDiff) one_ne_zero two_ne_zero one_ne_zero
        one_half_pos.ne' (b := 0) (d := -1) (e := 0) (r := 1 / 2) ?_ ?_
      · filter_upwards [continuous_snd.continuousAt.eventually_const_lt (hζ'.trans hz)] with p hp
        simp only [Function.comp, hup p hp, proj]
        refine Prod.ext ?_ ?_ <;> simp [← sub_eq_add_neg]; ring
      · simpa [← sub_eq_add_neg] using h'.injective_fderiv _ ((hmem hp).2 hz.le)

/-! ### Strips in a part of the cube -/

/-- The strip `q` in the column between the abscissas `b` and `b + m`. -/
def placeStrip (m b : ℝ) (q : ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (m * (q ((p.1 - b) / m, p.2)).1 + b, (q ((p.1 - b) / m, p.2)).2)

/-- **A flat strip in a column of the cube** is flat. -/
theorem IsFlatStrip.place (h : IsFlatStrip q c η) {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hmb : m + b ≤ 1) : IsFlatStrip (placeStrip m b q) (m * c + b) (m * η) := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 - b) / m, p.2) :=
    ((contDiff_fst.sub contDiff_const).div_const m).prodMk contDiff_snd
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ stripAt (m * c + b) (m * η) →
      ((p.1 - b) / m, p.2) ∈ stripAt c η := by
    intro p hp
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · rw [le_div_iff₀ hm]
      linarith [hp.1.1]
    · rw [div_le_iff₀ hm]
      linarith [hp.1.2]
  obtain ⟨δ, hδ, he⟩ := h.ends
  refine ⟨((contDiff_const.mul (h.contDiff.comp hd).fst).add contDiff_const).prodMk
    (h.contDiff.comp hd).snd, mul_pos hm h.pos, ⟨δ, hδ, fun x z hz => ?_⟩, fun p hp p' hp' e => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [placeStrip, he _ z hz, mul_div_cancel₀ _ hm.ne', sub_add_cancel]
  · simp only [placeStrip, Prod.mk.injEq, add_left_inj, mul_right_inj' hm.ne'] at e
    have := h.injOn (hmem hp) (hmem hp') (Prod.ext e.1 e.2)
    simp only [Prod.mk.injEq, div_left_inj' hm.ne', sub_left_inj] at this
    exact Prod.ext this.1 this.2
  · obtain ⟨h1, h2, h3, h4⟩ := h.mem _ (hmem hp)
    refine ⟨⟨?_, ?_⟩, h2, h3, h4⟩
    · have := mul_pos hm h1.1
      simp only [placeStrip]
      linarith
    · have := mul_lt_mul_of_pos_left h1.2 hm
      simp only [placeStrip]
      linarith
  · refine injective_fderiv_of_scale ((h.contDiff.fst.prodMk h.contDiff.snd.snd).differentiable
      (by simp)) (inv_ne_zero hm.ne') one_ne_zero hm.ne' one_ne_zero (b := - b / m) (d := 0)
      (e := b) (r := 0) (Eventually.of_forall fun p => ?_) ?_
    · have e : m⁻¹ * p.1 + -b / m = (p.1 - b) / m := by ring
      simp only [Function.comp, placeStrip, proj, e, one_mul, add_zero]
    · have e : m⁻¹ * p.1 + -b / m = (p.1 - b) / m := by ring
      rw [e, one_mul, add_zero]
      exact h.injective_fderiv _ (hmem hp)

end Kirby

end
