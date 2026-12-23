/-
The crossings of the loop of the vertical axis in a code read off a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Disc
import Canon.Lemmas.BorderedFloer.GeometricTwist.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.CodeCurves

/-!
# The site of a twist in a bordered code

The crossings on the loop of the vertical axis follow each other at increasing angles of its
parametrisation, from the extra point back to it.  At each, the chart sends the loop to the real
axis in one of the two directions, and the arc that leaves forwards arrives from behind at the
next crossing.  The faces on the left of the loop are closed under crossing the upper circles,
so one of them is marked as soon as the complement of the lower curves is connected.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsForward`: the end along which the loop leaves a crossing.

## Main results

* `FloerTheory.BorderedUniqueness.edge_eq_of_isForward`: the arc between neighbouring crossings.
* `FloerTheory.BorderedUniqueness.exists_twistSite`: the crossings in order.
* `FloerTheory.BorderedUniqueness.exists_marked_on_left`: the first marked face on the left.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
open BorderedFloer.GeometricTwist FloerTheory.BorderedUniqueness.CodeSquare

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] {bd C U : Set M} {φ : ℝ × ℝ → M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {w : M}

/-- The point of the loop of the vertical axis at a fraction of a turn. -/
def loopPoint (l : Fin 2 → Circle → M) (t : ℝ) : M :=
  l 0 (Circle.exp (2 * Real.pi * t))

omit [TopologicalSpace M] in
theorem loopPoint_add_intCast (l : Fin 2 → Circle → M) (t : ℝ) (i : ℤ) :
    loopPoint l (t + i) = loopPoint l t := by
  refine congrArg (l 0) (Circle.exp_eq_exp.2 ⟨i, ?_⟩)
  ring

omit [TopologicalSpace M] in
theorem loopPoint_add_one (l : Fin 2 → Circle → M) (t : ℝ) :
    loopPoint l (t + 1) = loopPoint l t := by
  simpa using loopPoint_add_intCast l t 1

/-- A whole number of turns between two angles. -/
theorem exists_intCast_of_exp_eq {s t : ℝ}
    (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) : ∃ i : ℤ, s = t + i := by
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h
  exact ⟨i, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

/-- Angles less than a turn apart at one point are equal. -/
theorem eq_of_turn_eq {s t : ℝ} (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t))
    (h₁ : s - t < 1) (h₂ : t - s < 1) : s = t := by
  obtain ⟨i, rfl⟩ := exists_intCast_of_exp_eq h
  have h₁' : (i : ℝ) < 1 := by linarith
  have h₂' : (-1 : ℝ) < i := by linarith
  have : i = 0 := by
    have h₁'' : i < 1 := by exact_mod_cast h₁'
    have h₂'' : -1 < i := by exact_mod_cast h₂'
    omega
  simp [this]

/-- The images of the open intervals of angles are open. -/
theorem isOpen_exp_image (x y : ℝ) :
    IsOpen ((fun t => Circle.exp (2 * Real.pi * t)) '' Ioo x y) :=
  (isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap) _ isOpen_Ioo

/-- Past the crossing `p` at the angle `x` the loop of the vertical axis runs along the end in the
direction `j`, and before it along the opposite one. -/
def IsForward (l : Fin 2 → Circle → M) (c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (p : Fin m)
    (x : ℝ) (j : ZMod 4) : Prop :=
  ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ,
    (∃ r ∈ Ioo (0 : ℝ) 1, loopPoint l (x + t) = radiusPoint c (p, j) r) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, loopPoint l (x - t) = radiusPoint c (p, j + 2) r

theorem IsForward.of_eq {p : Fin m} {x y : ℝ} {j : ZMod 4} (hj : IsForward l c p x j)
    (h : Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y)) : IsForward l c p y j := by
  obtain ⟨i, rfl⟩ := exists_intCast_of_exp_eq h
  obtain ⟨δ, hδ, hj⟩ := hj
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have e1 : y + (i : ℝ) + t = y + t + i := by ring
  have e2 : y + (i : ℝ) - t = y - t + i := by ring
  have := hj t ht
  rwa [e1, e2, loopPoint_add_intCast, loopPoint_add_intCast] at this

variable [T2Space M] (hd : IsBorderedDiagramOf bd φ g C U a b l)
  (h : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w)

include hd in
theorem exp_eq_of_loopPoint_eq {s t : ℝ} (e : loopPoint l s = loopPoint l t) :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
  (hd.lower_isEmbedding.2 0).1.injective e

include hd h in
/-- A crossing on the loop of the vertical axis is the extra point or names that loop. -/
theorem low_eq_of_mem_range {p : Fin m} (hp : p ≠ p₀) (hl : pt p ∈ range (l 0)) :
    low p = Sum.inr 0 := by
  obtain ⟨⟨hinj, hp₀, -, -⟩, hlow, -⟩ := h
  obtain ⟨-, hal, hll, -⟩ := hd.lower_disjoint
  obtain ⟨u, hu⟩ := (hlow p hp).1
  rcases hlo : low p with i | s <;> rw [hlo] at hu
  · exact absurd hl (disjoint_left.1 (hal i 0) ⟨u, hu⟩)
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by
      fin_cases s <;> simp
    · rfl
    · exact absurd (hinj ((hll.subset ⟨hl, u, hu⟩).trans hp₀.symm)) hp

include hd h in
/-- The ends at a crossing on the loop that are on it. -/
theorem endKey_eq_iff_of_mem_range {p : Fin m} (hl : pt p ∈ range (l 0)) (j : ZMod 4) :
    endKey p₀ low up (p, j) = Sum.inl (Sum.inr 0) ↔ j = 0 ∨ j = 2 := by
  by_cases hp : p = p₀
  · by_cases hj : j = 0 ∨ j = 2 <;> simp [endKey, alphaLabel, hp, hj]
  · by_cases hj : j = 0 ∨ j = 2 <;>
      simp [endKey, alphaLabel, hp, hj, low_eq_of_mem_range hd h hp hl]

include hd h in
/-- The loop leaves each of its crossings along one of the two ends on it. -/
theorem exists_isForward {p : Fin m} {x : ℝ} (hx : pt p = loopPoint l x) :
    ∃ j, (j = 0 ∨ j = 2) ∧ IsForward l c p x j := by
  obtain ⟨ht, hc, hax⟩ := h.2.2.1 p
  have hS : ∀ t : ℝ, loopPoint l t ∈ C ∩ U := fun t =>
    (hd.lower_isEmbedding.2 0).2 (mem_range_self _)
  let q : ℝ → ↥(C ∩ U) := fun t => ⟨loopPoint l (x + t), hS _⟩
  have hq : Continuous q := Continuous.subtype_mk
    ((hd.lower_isEmbedding.2 0).1.continuous.comp (by fun_prop)) _
  have h0 : (0 : ℂ) ∈ (c p).target := by rw [ht]; exact Metric.mem_ball_self one_pos
  have hq0 : q 0 = (c p).symm 0 := Subtype.ext (by simp [q, hc, hx])
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (((c p).open_source.preimage hq).mem_nhds
    (show q 0 ∈ (c p).source by rw [hq0]; exact (c p).map_target h0))
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hsrc : ∀ t ∈ Ioo (-δ) δ, q t ∈ (c p).source := fun t ht => hεs <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.2 ⟨ht.1, ht.2⟩).trans_le (min_le_left _ _)
  have hball : ∀ t ∈ Ioo (-δ) δ, c p (q t) ∈ Metric.ball (0 : ℂ) 1 := fun t ht' =>
    ht ▸ (c p).map_source (hsrc t ht')
  have him : ∀ t ∈ Ioo (-δ) δ, (c p (q t)).im = 0 := fun t ht' => by
    refine (hax _ (hball t ht')).1.1 ?_
    rw [(c p).left_inv (hsrc t ht')]
    split
    · exact mem_range_self _
    · exact Or.inr (mem_iUnion.2 ⟨0, mem_range_self _⟩)
  set f : ℝ → ℝ := fun t => (c p (q t)).re with hf
  have hval : ∀ t ∈ Ioo (-δ) δ, loopPoint l (x + t) = (((c p).symm (f t : ℂ) : ↥(C ∩ U)) : M) := by
    intro t ht'
    have : (f t : ℂ) = c p (q t) := Complex.ext (by simp [hf]) (by simp [him t ht'])
    rw [this, (c p).left_inv (hsrc t ht')]
  have habs : ∀ t ∈ Ioo (-δ) δ, |f t| < 1 := fun t ht' =>
    (Complex.abs_re_le_norm _).trans_lt (by simpa using hball t ht')
  have hmem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ0⟩
  have hf0 : f 0 = 0 := by simp [hf, hq0, (c p).right_inv h0]
  have hcont : ContinuousOn f (Ioo (-δ) δ) :=
    Complex.continuous_re.comp_continuousOn ((c p).continuousOn.comp hq.continuousOn hsrc)
  have hinj : InjOn f (Ioo (-δ) δ) := fun s hs t ht' e => by
    have := eq_of_turn_eq (exp_eq_of_loopPoint_eq hd (s := x + s) (t := x + t)
      (by rw [hval s hs, hval t ht', e]))
      (by linarith [hs.2, ht'.1, min_le_right ε (1 / 2)])
      (by linarith [hs.1, ht'.2, min_le_right ε (1 / 2)])
    linarith
  have h4 : (2 : ZMod 4).val = 2 := rfl
  have h40 : ((2 : ZMod 4) + 2).val = 0 := rfl
  rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | hm
  · refine ⟨0, Or.inl rfl, δ, hδ0, fun t ht' => ?_⟩
    have htp : t ∈ Ioo (-δ) δ := ⟨by linarith [ht'.1], ht'.2⟩
    have htn : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have hp' : 0 < f t := hf0 ▸ hm hmem htp ht'.1
    have hn' : f (-t) < 0 := hf0 ▸ hm htn hmem (by linarith [ht'.1])
    refine ⟨⟨f t, ⟨hp', (abs_lt.1 (habs t htp)).2⟩, ?_⟩,
      -f (-t), ⟨by linarith, by linarith [(abs_lt.1 (habs _ htn)).1]⟩, ?_⟩
    · simpa [radiusPoint] using hval t htp
    · simpa [radiusPoint, h4, ← sub_eq_add_neg] using hval (-t) htn
  · refine ⟨2, Or.inr rfl, δ, hδ0, fun t ht' => ?_⟩
    have htp : t ∈ Ioo (-δ) δ := ⟨by linarith [ht'.1], ht'.2⟩
    have htn : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have hp' : f t < 0 := hf0 ▸ hm hmem htp ht'.1
    have hn' : 0 < f (-t) := hf0 ▸ hm htn hmem (by linarith [ht'.1])
    refine ⟨⟨-f t, ⟨by linarith, by linarith [(abs_lt.1 (habs t htp)).1]⟩, ?_⟩,
      f (-t), ⟨hn', (abs_lt.1 (habs _ htn)).2⟩, ?_⟩
    · simpa [radiusPoint, h4] using hval t htp
    · simpa [radiusPoint, h40, ← sub_eq_add_neg] using hval (-t) htn

omit [T2Space M] in
include h in
/-- The forward end is one. -/
theorem IsForward.unique {p : Fin m} {x : ℝ} {j j' : ZMod 4} (hj : IsForward l c p x j)
    (hj' : IsForward l c p x j') : j = j' := by
  obtain ⟨δ, hδ, hj⟩ := hj
  obtain ⟨δ', hδ', hj'⟩ := hj'
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (lt_min hδ hδ')
  obtain ⟨r, hr, e⟩ := (hj t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1
  obtain ⟨r', hr', e'⟩ := (hj' t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).1
  exact congrArg Prod.snd
    (radiusPoint_inj h (d := (p, j)) (e := (p, j')) rfl hr hr' (e.symm.trans e')).1

omit [T2Space M] in
include h in
/-- At the extra point the loop leaves along the end `2`. -/
theorem IsForward.eq_two {j : ZMod 4} (hj : IsForward l c p₀ 0 j) : j = 2 := by
  obtain ⟨ε, hε, hs⟩ := h.2.2.2.1
  obtain ⟨δ, hδ, hj⟩ := hj
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (lt_min hδ hε)
  obtain ⟨r, hr, e⟩ := (hj t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).2
  obtain ⟨r', hr', e'⟩ := (hs t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).1
  have hv : (0 : ZMod 4).val = 0 := rfl
  have := congrArg Prod.snd (radiusPoint_inj h (d := (p₀, j + 2)) (e := (p₀, 0)) rfl hr hr'
    (e.symm.trans (by simpa [loopPoint, radiusPoint, hv] using e'))).1
  exact (by decide : ∀ j : ZMod 4, j + 2 = 0 → j = 2) j this

include hd h in
/-- Short radii along the loop are short pieces of it, on their side. -/
theorem IsForward.exists_radius {p : Fin m} {x : ℝ} (hx : pt p = loopPoint l x) {j : ZMod 4}
    (hj0 : j = 0 ∨ j = 2) (hj : IsForward l c p x j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) (min ρ 1),
      (∃ t ∈ Ioo 0 δ, radiusPoint c (p, j) r = loopPoint l (x + t)) ∧
      ∃ t ∈ Ioo 0 δ, radiusPoint c (p, j + 2) r = loopPoint l (x - t) := by
  obtain ⟨η, hη, hj⟩ := hj
  set ε := min δ (min η 1) with hε
  have hε0 : 0 < ε := lt_min hδ (lt_min hη one_pos)
  obtain ⟨W, hW, hWe⟩ := (hd.lower_isEmbedding.2 0).1.isInducing.isOpen_iff.1
    (isOpen_exp_image (x - ε) (x + ε))
  have hxW : pt p ∈ W := by
    rw [hx]
    refine hWe.symm.subset ⟨x, ⟨?_, ?_⟩, rfl⟩ <;> linarith
  have key : ∀ k : ZMod 4, k = 0 ∨ k = 2 → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo (-ε) ε,
      t ≠ 0 ∧ radiusPoint c (p, k) r = loopPoint l (x + t) := by
    intro k hk
    obtain ⟨ρ, hρ, hsub⟩ := CodeSquare.exists_radius h hd.isBorderedDiagram (p, k)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ one_pos),
      (tendsto_radiusPoint h (p, k)).eventually (hW.eventually_mem hxW)] with r hr hrW
    have := hsub r hr
    rw [(endKey_eq_iff_of_mem_range hd h (hx ▸ mem_range_self _) k).2 hk] at this
    obtain ⟨u, hu⟩ := this
    obtain ⟨y, hy, rfl⟩ : u ∈ (fun t => Circle.exp (2 * Real.pi * t)) '' Ioo (x - ε) (x + ε) :=
      hWe.subset (show l 0 u ∈ W by rw [show l 0 u = radiusPoint c (p, k) r from hu]; exact hrW)
    refine ⟨y - x, ⟨by linarith [hy.1], by linarith [hy.2]⟩, fun e => ?_, ?_⟩
    · have hz : radiusPoint c (p, k) r = pt p := by
        rw [← hu, hx, show y = x by linarith]
        rfl
      obtain ⟨ht, hc, -⟩ := h.2.2.1 p
      have : (r : ℂ) * Complex.I ^ k.val = 0 := (c p).symm.injOn
        (by simpa [ht] using mul_I_pow_mem_ball ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ k)
        (by simp [ht]) (Subtype.ext (hz.trans hc.symm))
      simp [hr.1.ne'] at this
    · rw [show x + (y - x) = y by ring]
      exact hu.symm
  have hne : ∀ k : ZMod 4, k + 2 ≠ k := by decide
  have hj2 : j + 2 = 0 ∨ j + 2 = 2 := by rcases hj0 with rfl | rfl <;> decide
  have main : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∃ t ∈ Ioo 0 δ, radiusPoint c (p, j) r = loopPoint l (x + t)) ∧
      ∃ t ∈ Ioo 0 δ, radiusPoint c (p, j + 2) r = loopPoint l (x - t) := by
    filter_upwards [key j hj0, key (j + 2) hj2, Ioo_mem_nhdsGT (zero_lt_one' ℝ)]
      with r ⟨t, ht, ht0, e⟩ ⟨s, hs, hs0, e'⟩ hr
    have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    have hεδ : ε ≤ δ := min_le_left _ _
    have htp : 0 < t := by
      refine lt_of_le_of_ne (le_of_not_gt fun hn => ?_) ht0.symm
      obtain ⟨r', hr', e''⟩ := (hj (-t) ⟨by linarith, by linarith [ht.1]⟩).2
      rw [sub_neg_eq_add] at e''
      exact hne j (congrArg Prod.snd (radiusPoint_inj h (d := (p, j)) (e := (p, j + 2)) rfl hr hr'
        (e.trans e'')).1).symm
    have hsn : s < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt fun hp' => ?_) hs0
      obtain ⟨r', hr', e''⟩ := (hj s ⟨hp', by linarith [hs.2]⟩).1
      exact hne j (congrArg Prod.snd (radiusPoint_inj h (d := (p, j + 2)) (e := (p, j)) rfl hr hr'
        (e'.trans e'')).1)
    refine ⟨⟨t, ⟨htp, by linarith [ht.2]⟩, e⟩, -s, ⟨by linarith, by linarith [hs.1]⟩, ?_⟩
    rw [sub_neg_eq_add]
    exact e'
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 main
  exact ⟨ρ, hρ, fun r hr => hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

include hd h in
/-- **The arc that leaves a crossing forwards arrives from behind at the next one.** -/
theorem edge_eq_of_isForward {p q : Fin m} {x y : ℝ} (hx : pt p = loopPoint l x)
    (hy : pt q = loopPoint l y) (hxy : x < y) (hyx : y ≤ x + 1)
    (hno : ∀ t ∈ Ioo x y, loopPoint l t ∉ range pt) {i j : ZMod 4} (hi0 : i = 0 ∨ i = 2)
    (hj0 : j = 0 ∨ j = 2) (hi : IsForward l c p x i) (hj : IsForward l c q y j) :
    edge (p, i) = (q, j + 2) := by
  classical
  have hK := (hd.lower_isEmbedding.2 0).1
  choose ρ₀ hρ₀ hsub₀ using CodeSquare.exists_radius h hd.isBorderedDiagram
  obtain ⟨γ, hγ, hγ0, hγ1, hγon, hγoff, hγs, hγe⟩ :=
    exists_arc h hd.isBorderedDiagram hρ₀ hsub₀ (p, i)
  rw [(endKey_eq_iff_of_mem_range hd h (hx ▸ mem_range_self _) i).2 hi0] at hγon
  set u : ℝ → Circle := fun t => invFun (l 0) (γ t)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, l 0 (u t) = γ t := fun t ht => invFun_eq (hγon t ht)
  have huc : ContinuousOn u (Icc 0 1) := hK.isInducing.continuousOn_iff.2 (hγ.congr hu)
  set e : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have he : Continuous e := by fun_prop
  set V : Set Circle := e '' Ioo x y
  set W : Set Circle := e '' Ioo y (x + 1)
  have hVW : Disjoint V W := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have := eq_of_turn_eq hst (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])
    linarith [hs.2, ht.1]
  have hcover : u '' Ioo 0 1 ⊆ V ∪ W := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective (u t)
    set z := s / (2 * Real.pi)
    set z' := z - ⌊z - x⌋
    have hz' : e z' = u t := by
      rw [← hs]
      refine Circle.exp_eq_exp.2 ⟨-⌊z - x⌋, ?_⟩
      simp only [z', z]
      field_simp
      push_cast
      ring
    have h1 : x ≤ z' := by linarith [Int.floor_le (z - x)]
    have h2 : z' < x + 1 := by linarith [Int.lt_floor_add_one (z - x)]
    have hpt : loopPoint l z' ∉ range pt := by
      have : l 0 (e z') = γ t := by rw [hz', hu t (Ioo_subset_Icc_self ht)]
      rw [show loopPoint l z' = γ t from this]
      exact hγoff t ht
    rcases lt_trichotomy z' y with hlt | heq | hgt
    · exact Or.inl ⟨z', ⟨lt_of_le_of_ne h1 fun w' => hpt ⟨p, by rw [← w']; exact hx⟩, hlt⟩, hz'⟩
    · exact absurd ⟨q, by rw [heq]; exact hy⟩ hpt
    · exact Or.inr ⟨z', ⟨hgt, h2⟩, hz'⟩
  -- it sets out between the two
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ V := by
    obtain ⟨ρ, hρ, hsub⟩ := hi.exists_radius hd h hx hi0 (sub_pos.2 hxy)
    have h0 : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (pt p)) := hγ0 ▸ (hγ 0
      (left_mem_Icc.2 zero_le_one)).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    have hsmall := eventually_radius h (p, i) hρ h0 (hγs.mono fun t ⟨r, hr, er⟩ =>
      ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, er.symm⟩)
    obtain ⟨t, ⟨r, hr, er⟩, ht⟩ := (hsmall.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨s, hs, es⟩ := (hsub r hr).1
    have hut : u t = e (x + s) :=
      hK.injective ((hu t (Ioo_subset_Icc_self ht)).trans (er.symm.trans es))
    have := (isPreconnected_Ioo.image u (huc.mono Ioo_subset_Icc_self)).subset_left_of_subset_union
      (isOpen_exp_image x y) (isOpen_exp_image y (x + 1)) hVW hcover
      ⟨u t, mem_image_of_mem u ht, hut ▸ ⟨x + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩⟩
    exact fun t ht => this (mem_image_of_mem u ht)
  -- it stops at one of the two
  have hend : ∃ z ∈ Icc x y, e z = u 1 := by
    have hclosed : IsClosed (e '' Icc x y) := (isCompact_Icc.image he).isClosed
    refine hclosed.mem_of_tendsto ((huc 1 (right_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    exact image_mono Ioo_subset_Icc_self (hin t ht)
  obtain ⟨z, hz, hz1⟩ := hend
  have hpt1 : loopPoint l z = pt (edge (p, i)).1 := by
    rw [← hγ1, ← hu 1 (right_mem_Icc.2 zero_le_one), ← hz1]
    rfl
  have hd2 : (edge (p, i)).2 = 0 ∨ (edge (p, i)).2 = 2 :=
    (endKey_eq_iff_of_mem_range hd h ⟨_, hpt1⟩ _).1 <| by
      rw [endKey_edge h hd.isBorderedDiagram,
        (endKey_eq_iff_of_mem_range hd h (hx ▸ mem_range_self _) i).2 hi0]
  have h2 : ∀ k k' : ZMod 4, k = 0 ∨ k = 2 → k' = 0 ∨ k' = 2 → k = k' ∨ k = k' + 2 := by decide
  have hlast : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 (pt (edge (p, i)).1)) := hγ1 ▸ (hγ 1
    (right_mem_Icc.2 zero_le_one)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  have hback := fun ρ (hρ : 0 < ρ) => ((eventually_radius h (edge (p, i)) hρ hlast
    (hγe.mono fun t ⟨r, hr, er⟩ => ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, er.symm⟩)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · by_cases hsame : e x = e y
    · -- the only crossing on the loop
      have hqp : q = p := h.1.1 (hy.trans ((congrArg (l 0) hsame.symm).trans hx.symm))
      subst hqp
      obtain rfl : i = j := hi.unique h (hj.of_eq hsame.symm)
      have hq1 : (edge (q, i)).1 = q := h.1.1 (hpt1.symm.trans hx.symm)
      refine Prod.ext hq1 ((h2 _ i hd2 hi0).resolve_left fun e2 => ?_)
      exact (h.2.2.2.2.2.1 (q, i)).2.1 (Prod.ext hq1 e2)
    · have hq1 : (edge (p, i)).1 = p := h.1.1 (hpt1.symm.trans hx.symm)
      rcases h2 _ i hd2 hi0 with e2 | e2
      · exact absurd (Prod.ext hq1 e2) (h.2.2.2.2.2.1 (p, i)).2.1
      · have hgap : y < x + 1 := lt_of_le_of_ne hyx fun w' => hsame (Circle.exp_eq_exp.2
          ⟨-1, by rw [w']; push_cast; ring⟩)
        obtain ⟨ρ, hρ, hsub⟩ := hi.exists_radius hd h hx hi0 (sub_pos.2 hgap)
        obtain ⟨t, ⟨r, hr, er⟩, ht⟩ := hback ρ hρ
        obtain ⟨s, hs, es⟩ := (hsub r hr).2
        rw [show edge (p, i) = (p, i + 2) from Prod.ext hq1 e2, es] at er
        obtain ⟨w', hw', ew⟩ := hin t ht
        have := eq_of_turn_eq (hK.injective
          (er.trans ((hu t (Ioo_subset_Icc_self ht)).symm.trans (congrArg (l 0) ew.symm))))
          (by linarith [hs.1, hw'.1]) (by linarith [hs.2, hw'.2])
        linarith [hs.1, hw'.1]
  · obtain rfl : z = y := by
      by_contra hne
      exact hno z ⟨hxz, lt_of_le_of_ne hz.2 hne⟩ ⟨_, hpt1.symm⟩
    have hq1 : (edge (p, i)).1 = q := h.1.1 (hpt1.symm.trans hy.symm)
    refine Prod.ext hq1 ((h2 _ j hd2 hj0).resolve_left fun e2 => ?_)
    rcases eq_or_lt_of_le hyx with heq | hgap
    · have hxy' : e x = e z := Circle.exp_eq_exp.2 ⟨-1, by rw [heq]; push_cast; ring⟩
      obtain rfl : q = p := h.1.1 (hy.trans ((congrArg (l 0) hxy'.symm).trans hx.symm))
      obtain rfl : i = j := hi.unique h (hj.of_eq hxy'.symm)
      exact (h.2.2.2.2.2.1 (q, i)).2.1 (Prod.ext hq1 e2)
    obtain ⟨ρ, hρ, hsub⟩ := hj.exists_radius hd h hy hj0 (sub_pos.2 hgap)
    obtain ⟨t, ⟨r, hr, er⟩, ht⟩ := hback ρ hρ
    obtain ⟨s, hs, es⟩ := (hsub r hr).1
    rw [show edge (p, i) = (q, j) from Prod.ext hq1 e2, es] at er
    obtain ⟨w', hw', ew⟩ := hin t ht
    have := eq_of_turn_eq (hK.injective
      (er.trans ((hu t (Ioo_subset_Icc_self ht)).symm.trans (congrArg (l 0) ew.symm))))
      (by linarith [hs.2, hw'.1]) (by linarith [hs.1, hw'.2])
    linarith [hs.1, hw'.2]

include hd h in
/-- **The crossings on the loop in their order.** -/
theorem exists_twistSite : ∃ (n : ℕ) (s : TwistSite p₀ edge low P n) (θ : ℕ → ℝ),
    StrictMonoOn θ (Iic (n + 1)) ∧ θ 0 = 0 ∧ θ (n + 1) = 1 ∧
    (∀ k ≤ n + 1, pt (s.pt k) = loopPoint l (θ k)) ∧
    (∀ t, loopPoint l t ∈ range pt → ∃ k ≤ n, ∃ i : ℤ, t = θ k + i) ∧
    ∀ k ≤ n, IsForward l c (s.pt k) (θ k) (s.dir k) := by
  classical
  obtain ⟨⟨hinj, hp₀, -, -⟩, hlow, -⟩ := id h
  have hroot : loopPoint l 0 = pt p₀ := by rw [hp₀]; simp [loopPoint]
  have hfin : {t ∈ Ioo (0 : ℝ) 1 | loopPoint l t ∈ range pt}.Finite :=
    Finite.of_finite_image ((finite_range pt).subset (image_subset_iff.2 fun t ht => ht.2))
      fun s hs t ht e => eq_of_turn_eq (exp_eq_of_loopPoint_eq hd e)
        (by linarith [hs.1.2, ht.1.1]) (by linarith [hs.1.1, ht.1.2])
  set Θ := hfin.toFinset
  set n := Θ.card
  set θ : ℕ → ℝ := fun k => if hk : 1 ≤ k ∧ k ≤ n then Θ.orderEmbOfFin rfl ⟨k - 1, by omega⟩
    else if k = 0 then 0 else 1 with hθ
  have hθ0 : θ 0 = 0 := by simp [hθ]
  have hθn : θ (n + 1) = 1 := by simp [hθ]
  have hθmid : ∀ k, ∀ hk : 1 ≤ k ∧ k ≤ n, θ k = Θ.orderEmbOfFin rfl ⟨k - 1, by omega⟩ :=
    fun k hk => by simp [hθ, hk]
  have hmid : ∀ k, 1 ≤ k → k ≤ n → θ k ∈ Ioo (0 : ℝ) 1 ∧ loopPoint l (θ k) ∈ range pt :=
    fun k h1 h2 => by
      rw [hθmid k ⟨h1, h2⟩]
      exact hfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem Θ rfl _)
  have hmono : StrictMonoOn θ (Iic (n + 1)) := fun k hk k' hk' hlt => by
    simp only [mem_Iic] at hk hk'
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · rw [hθ0]
      rcases Nat.lt_or_ge k' (n + 1) with h2 | h2
      · exact (hmid k' hlt (by omega)).1.1
      · rw [show k' = n + 1 by omega, hθn]; norm_num
    rcases Nat.lt_or_ge k' (n + 1) with h2 | h2
    · rw [hθmid k ⟨h1, by omega⟩, hθmid k' ⟨by omega, by omega⟩]
      exact (Θ.orderEmbOfFin rfl).strictMono (show k - 1 < k' - 1 by omega)
    · rw [show k' = n + 1 by omega, hθn]
      exact (hmid k h1 (by omega)).1.2
  have hrange : ∀ k, loopPoint l (θ k) ∈ range pt := fun k => by
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · exact (hmid k hk.1 hk.2).2
    by_cases hk0 : k = 0
    · exact ⟨p₀, by rw [hk0, hθ0, hroot]⟩
    · exact ⟨p₀, by rw [show θ k = 0 + 1 by simp [hθ, hk, hk0], loopPoint_add_one, hroot]⟩
  choose p hp using hrange
  have hall : ∀ t, loopPoint l t ∈ range pt → ∃ k ≤ n, ∃ i : ℤ, t = θ k + i := fun t ht => by
    rcases eq_or_lt_of_le (Int.fract_nonneg t) with h0 | h0
    · exact ⟨0, Nat.zero_le _, ⌊t⌋, by linarith [Int.fract_add_floor t, hθ0]⟩
    have hmem : Int.fract t ∈ Θ := hfin.mem_toFinset.2 ⟨⟨h0, Int.fract_lt_one t⟩, by
      rwa [← Int.fract_add_floor t, loopPoint_add_intCast] at ht⟩
    obtain ⟨k, hk⟩ : Int.fract t ∈ range (Θ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    refine ⟨k + 1, k.2, ⌊t⌋, ?_⟩
    rw [hθmid _ ⟨by omega, k.2⟩]
    exact (Int.fract_add_floor t).symm.trans (by rw [← hk]; rfl)
  choose dir hdir0 hdir using fun k => exists_isForward hd h (hp k)
  have hpθ : ∀ k k', k ≤ n → k' ≤ n → p k = p k' → k = k' := fun k k' hk hk' e => by
    have hb : ∀ i ≤ n, θ i ∈ Ico (0 : ℝ) 1 := fun i hi =>
      ⟨hθ0 ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 (by omega)) (Nat.zero_le i),
        hθn ▸ hmono (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) (by omega)⟩
    refine hmono.injOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (eq_of_turn_eq
      (exp_eq_of_loopPoint_eq hd (by rw [← hp, ← hp, e]))
      (by linarith [(hb k hk).2, (hb k' hk').1]) (by linarith [(hb k hk).1, (hb k' hk').2]))
  have hdz : dir 0 = 2 ∧ dir (n + 1) = 2 := by
    have hp0 : p 0 = p₀ ∧ p (n + 1) = p₀ := by
      refine ⟨hinj ?_, hinj ?_⟩
      · rw [hp, hθ0, hroot]
      · rw [hp, hθn, ← zero_add (1 : ℝ), loopPoint_add_one, hroot]
    have h0 := hdir 0
    have h1 := hdir (n + 1)
    rw [hp0.1, hθ0] at h0
    rw [hp0.2, hθn] at h1
    exact ⟨h0.eq_two h, (h1.of_eq (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)).eq_two h⟩
  refine ⟨n,
    { pt := p
      dir := dir
      pt_zero := hinj (by rw [hp, hθ0, hroot])
      pt_succ_last := hinj (by rw [hp, hθn, ← zero_add (1 : ℝ), loopPoint_add_one, hroot])
      dir_zero := hdz.1
      dir_succ_last := hdz.2
      dir_eq := fun k _ => hdir0 k
      pt_injOn := fun k hk k' hk' e => hpθ k k' hk hk' e
      edge_edge := fun d => (h.2.2.2.2.2.1 d).1
      edge_pt := fun k hk => ?_
      low_eq_zero_iff := fun q hq => ⟨fun hl => ?_, ?_⟩
      faceNext_mem_iff := faceNext_mem h
      zero_mem := (h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1 },
    θ, hmono, hθ0, hθn, fun k _ => hp k, hall, fun k _ => hdir k⟩
  · have hlt := hmono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (Nat.lt_succ_self k)
    have hle : θ (k + 1) ≤ θ k + 1 := by
      have h1 := hθn ▸ hmono.monotoneOn (mem_Iic.2 (by omega : k + 1 ≤ n + 1)) (mem_Iic.2 le_rfl)
        (by omega : k + 1 ≤ n + 1)
      have h2 := hθ0 ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _))
        (mem_Iic.2 (by omega : k ≤ n + 1)) (Nat.zero_le k)
      linarith
    refine edge_eq_of_isForward hd h (hp k) (hp (k + 1)) hlt hle (fun t ht hmem => ?_) (hdir0 k)
      (hdir0 _) (hdir k) (hdir (k + 1))
    obtain ⟨k', hk', i, rfl⟩ := hall t hmem
    have hb0 := hθ0 ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _))
      (mem_Iic.2 (by omega : k' ≤ n + 1)) (Nat.zero_le k')
    have hb1 := hθn ▸ hmono (mem_Iic.2 (by omega : k' ≤ n + 1)) (mem_Iic.2 le_rfl)
      (by omega : k' < n + 1)
    have hc0 := hθ0 ▸ hmono.monotoneOn (mem_Iic.2 (Nat.zero_le _))
      (mem_Iic.2 (by omega : k ≤ n + 1)) (Nat.zero_le k)
    have hc1 := hθn ▸ hmono.monotoneOn (mem_Iic.2 (by omega : k + 1 ≤ n + 1)) (mem_Iic.2 le_rfl)
      (by omega : k + 1 ≤ n + 1)
    have hi1 : (i : ℝ) < 1 := by linarith [ht.2]
    have hi2 : (-1 : ℝ) < i := by linarith [ht.1]
    have : i = 0 := by
      have hi1' : i < 1 := by exact_mod_cast hi1
      have hi2' : -1 < i := by exact_mod_cast hi2
      omega
    subst this
    simp only [Int.cast_zero, add_zero, mem_Ioo] at ht
    have hkk := (hmono.lt_iff_lt (mem_Iic.2 (by omega : k ≤ n + 1))
      (mem_Iic.2 (by omega : k' ≤ n + 1))).1 ht.1
    have hkk' := (hmono.lt_iff_lt (mem_Iic.2 (by omega : k' ≤ n + 1))
      (mem_Iic.2 (by omega : k + 1 ≤ n + 1))).1 ht.2
    omega
  · obtain ⟨u, hu⟩ := (hlow q hq).1
    rw [hl] at hu
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    have hqt : loopPoint l (t / (2 * Real.pi)) = pt q := by
      rw [← hu, ← ht]
      exact congrArg (fun z => l 0 (Circle.exp z)) (by field_simp)
    obtain ⟨k, hk, i, hi⟩ := hall _ ⟨q, hqt.symm⟩
    have hpk : p k = q := hinj (by rw [hp, ← hqt, hi, loopPoint_add_intCast])
    refine ⟨k, Nat.one_le_iff_ne_zero.2 fun e => hq ?_, hk, hpk⟩
    rw [← hpk, e]
    exact hinj (by rw [hp, hθ0, hroot])
  · rintro ⟨k, -, -, rfl⟩
    exact low_eq_of_mem_range hd h hq (hp k ▸ mem_range_self _)

omit [TopologicalSpace M] [T2Space M] in
/-- **Some face on the left of the loop is marked**, the complement of the lower curves being
connected in the code. -/
theorem exists_marked_on_left {n : ℕ} (s : TwistSite p₀ edge low P n) (hs : HasSmallFaces p₀ edge P)
    (hL : IsLoopCode p₀ edge low P)
    (hα : ∀ f : Fin m × ZMod 4 → ℤ, (∀ d, f (faceNext edge d) = f d) → (∀ d ∈ P, f d = 0) →
      (∀ d, ¬IsAlphaEnd p₀ d → f (edge d) = f d) → f = 0) :
    ∃ R ≤ n, (s.pt R, s.dir R) ∈ P ∧ ∀ k < R, (s.pt k, s.dir k) ∉ P := by
  classical
  suffices hex : ∃ R, R ≤ n ∧ (s.pt R, s.dir R) ∈ P from
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hm =>
      Nat.find_min hex hk ⟨hk.le.trans (Nat.find_spec hex).1, hm⟩⟩
  by_contra hno
  push Not at hno
  have hce := hL.edge_edge
  set F : Set (Fin m × ZMod 4) := {d | ∃ k ≤ n, d ∈ faceOf edge (s.pt k, s.dir k)}
  have hz := congrFun (hα (F.indicator fun _ => 1)
    (fun d => indicator_eq_indicator (exists_congr fun k => and_congr_right fun _ =>
      GeometricTwist.faceNext_mem_faceOf hce _ d) rfl)
    (fun d hd => indicator_of_notMem (fun (hF : d ∈ F) =>
      hno _ hF.choose_spec.1 ((hL.mem_iff_of_mem_faceOf hF.choose_spec.2).1 hd)) _) ?_) (p₀, 2)
  · rw [indicator_of_mem (show (p₀, (2 : ZMod 4)) ∈ F from
      ⟨0, Nat.zero_le n, by rw [s.pt_zero, s.dir_zero]; exact self_mem_faceOf hce _⟩)] at hz
    simp at hz
  have hA : ∀ e, IsAlphaEnd p₀ (edge e) ↔ IsAlphaEnd p₀ e := fun e =>
    ⟨fun w => by simpa [hce] using hL.isAlphaEnd_edge _ w, hL.isAlphaEnd_edge e⟩
  have hflip : ∀ e, (faceNext edge e).1 ≠ p₀ →
      (IsAlphaEnd p₀ (faceNext edge e) ↔ ¬IsAlphaEnd p₀ e) := fun e he => by
    rw [← hA e]
    simp only [IsAlphaEnd, faceNext] at he ⊢
    simpa [he] using (by decide : ∀ j : ZMod 4, (j - 1 = 0 ∨ j - 1 = 2) ↔ ¬(j = 0 ∨ j = 2)) _
  have h12 : ∀ j : ZMod 4, j + 2 - 1 = j + 1 ∧ j + 1 - 1 = j := by decide
  have key : ∀ e, ¬IsAlphaEnd p₀ e → e ∈ F → edge e ∈ F := by
    rintro e he ⟨k, hk, hek⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i < (faceOf edge (s.pt k, s.dir k)).card,
        (faceNext edge)^[i] (s.pt k, s.dir k) = e := by
      obtain ⟨i, rfl⟩ := (mem_faceOf_iff hce).1 hek
      rw [FloerAnalysis.CodeDarts.card_faceOf hce]
      exact ⟨_, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
        ((HeegaardFloer.faceNext_injective hce).mem_periodicPts _)),
        (iterate_mod_minimalPeriod_eq).trans rfl⟩
    have hA0 : IsAlphaEnd p₀ (s.pt k, s.dir k) := Or.inr (s.dir_eq k hk)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact absurd hA0 he
    by_cases hi1 : i = 1
    · -- the side after the loop
      subst hi1
      rw [iterate_one] at he ⊢
      have hk1 : k + 1 ≤ n := by
        by_contra hcon
        refine he (Or.inl ?_)
        obtain rfl : k = n := by omega
        rw [faceNext, s.edge_pt k hk]
        exact s.pt_succ_last
      refine ⟨k + 1, hk1, ?_⟩
      rw [← GeometricTwist.faceNext_mem_faceOf hce]
      simpa [faceNext, hce, s.edge_pt k hk, (h12 _).1, (h12 _).2] using
        self_mem_faceOf hce (s.pt (k + 1), s.dir (k + 1))
    -- the side before the loop
    have hlast : (faceNext edge)^[i + 1] (s.pt k, s.dir k) = (s.pt k, s.dir k) := by
      have hper : (faceNext edge)^[(faceOf edge (s.pt k, s.dir k)).card] (s.pt k, s.dir k) =
          (s.pt k, s.dir k) := by
        rw [FloerAnalysis.CodeDarts.card_faceOf hce]
        exact iterate_minimalPeriod
      have hsm := hs _ (hno k hk)
      split_ifs at hsm with hpe
      · rwa [show i + 1 = (faceOf edge (s.pt k, s.dir k)).card by omega]
      rcases hsm with h2 | h4
      · omega
      by_cases hi3 : i = 3
      · rwa [show i + 1 = (faceOf edge (s.pt k, s.dir k)).card by omega]
      obtain rfl : i = 2 := by omega
      have hne : ∀ j, ((faceNext edge)^[j] (s.pt k, s.dir k)).1 ≠ p₀ := fun j e =>
        hpe (Finset.mem_image.2 ⟨_, (mem_faceOf_iff hce).2 ⟨j, rfl⟩, e⟩)
      exact absurd ((hflip _ (hne 2)).2 fun w => (hflip _ (hne 1)).1 w hA0) he
    rw [iterate_succ_apply'] at hlast
    set e := (faceNext edge)^[i] (s.pt k, s.dir k)
    have he' : edge e = (s.pt k, s.dir k + 1) := by
      have h1 := congrArg Prod.fst hlast
      have h2 := congrArg Prod.snd hlast
      exact Prod.ext h1 (by simpa [faceNext, sub_eq_iff_eq_add] using h2)
    have hk0 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun e0 => he <| (hA e).1 <| Or.inl <| by
      rw [he', e0, s.pt_zero]
    refine ⟨k - 1, by omega, ?_⟩
    refine (show faceNext edge (s.pt (k - 1), s.dir (k - 1)) = edge e from ?_) ▸
      (GeometricTwist.faceNext_mem_faceOf hce _ _).2 (self_mem_faceOf hce _)
    rw [he', faceNext, s.edge_pt (k - 1) (by omega), Nat.sub_add_cancel hk0, (h12 _).1]
  intro d hd
  exact indicator_eq_indicator
    ⟨fun he => by simpa [hce] using key (edge d) (fun w => hd ((hA d).1 w)) he, key d hd⟩ rfl

end FloerTheory.BorderedUniqueness
