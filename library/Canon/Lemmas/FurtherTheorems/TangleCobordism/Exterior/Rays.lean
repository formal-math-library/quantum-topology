/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Map
import Canon.Lemmas.Tangle.Events
import Canon.Tangle.Presents

/-!
# Tangles that run on outside their box

Outside its box a tangle runs on along the vertical half-lines over and under its end points
(`FurtherTheorems.TangleCobordism.HasRays`).  The tangle with these half-lines is still embedded, and
so is its mirror image outside the box.

## Main definitions

* `FurtherTheorems.TangleCobordism.HasRays`: an arc is run along the half-lines outside the box with
  unit speed.
* `FurtherTheorems.TangleCobordism.outerSpace h`: the map of space that puts the mirror image of a box
  of height `h` outside the box.
-/

open Set
open scoped ContDiff Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (proj projL projL_apply)

variable {h : ℝ}

/-- The map of space that acts on the plane of the diagram by `outer h` and keeps the depth. -/
noncomputable def outerSpace (h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((outer h (proj p)).1, p.2.1, (outer h (proj p)).2)

@[simp] theorem proj_outerSpace (h : ℝ) (p : ℝ × ℝ × ℝ) :
    proj (outerSpace h p) = outer h (proj p) := rfl

theorem contDiff_outerSpace (h : ℝ) : ContDiff ℝ ∞ (outerSpace h) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => outer h (proj p) :=
    (contDiff_outer h).comp projL.contDiff
  exact (contDiff_fst.comp h1).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_snd.comp h1))

/-- Different points over the strip are moved to different points. -/
theorem eq_of_outerSpace_eq (h0 : 0 < h) {p q : ℝ × ℝ × ℝ} (hp : proj p ∈ outerStrip h)
    (hq : proj q ∈ outerStrip h) (he : outerSpace h p = outerSpace h q) : p = q := by
  have h1 : proj p = proj q := injOn_outer h0 hp hq (congrArg proj he)
  exact Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext (congrArg (fun p => p.2.1) he)
    (Prod.ext_iff.1 h1).2)

/-- The velocity of a curve that is moved outside the box. -/
theorem deriv_outerSpace_comp {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hc : DifferentiableAt ℝ c s) :
    proj (deriv (fun s => outerSpace h (c s)) s) =
        fderiv ℝ (outer h) (proj (c s)) (proj (deriv c s)) ∧
      (deriv (fun s => outerSpace h (c s)) s).2.1 = (deriv c s).2.1 := by
  have h1 : HasDerivAt (fun s => proj (c s)) (proj (deriv c s)) s :=
    projL.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  have h2 : HasDerivAt (fun s => outer h (proj (c s)))
      (fderiv ℝ (outer h) (proj (c s)) (proj (deriv c s))) s :=
    (((contDiff_outer h).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      s h1
  have h3 : HasDerivAt (fun s => (c s).2.1) (deriv c s).2.1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  have h4 : HasDerivAt (fun s => outerSpace h (c s)) _ s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2).prodMk
      (h3.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2))
  rw [h4.deriv]
  exact ⟨rfl, rfl⟩

/-- A curve with a velocity keeps one when it is moved outside the box. -/
theorem deriv_outerSpace_comp_ne_zero (h0 : 0 < h) {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hx : 0 < (c s).1)
    (hc : deriv c s ≠ 0) : deriv (fun s => outerSpace h (c s)) s ≠ 0 := by
  intro he
  obtain ⟨h1, h2⟩ := deriv_outerSpace_comp (h := h) (differentiableAt_of_deriv_ne_zero hc)
  rw [he] at h1 h2
  have h3 : proj (deriv c s) = 0 :=
    eq_zero_of_fderiv_outer_eq_zero h0 (p := proj (c s)) hx (h1.symm.trans rfl)
  exact hc (Prod.ext (Prod.ext_iff.1 h3).1 (Prod.ext h2.symm (Prod.ext_iff.1 h3).2))

/-- The direction, up or down, in which one enters a box at a point of height `z` of its bottom or
top face. -/
noncomputable def inward (z : ℝ) : ℝ := if z = 0 then 1 else -1

/-- The point outside a box on the half-line of the point `q` of its bottom or top face, at the
distance `d` from `q`. -/
noncomputable def rayPoint (q : ℝ × ℝ × ℝ) (d : ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2.1, q.2.2 - inward q.2.2 * d)

/-- The arcs of the tangle run on along the vertical half-lines outside the box, with unit speed. -/
structure HasRays {k l : ℕ} (T : TangleB k l) : Prop where
  start : ∀ i, ∀ d ≥ 0, T.arc i (-d) = rayPoint (T.arc i 0) d
  stop : ∀ i, ∀ d ≥ 0, T.arc i (1 + d) = rayPoint (T.arc i 1) d

/-- Far out on the half-line of an end point, the map of space leads back to the half-line. -/
theorem outerSpace_rayPoint (h0 : 0 < h) {q : ℝ × ℝ × ℝ} (hq : q.2.2 = 0 ∨ q.2.2 = h) {d : ℝ}
    (hd : 5 / 2 ≤ d) : outerSpace h (rayPoint q d) = rayPoint q (4 - d) := by
  rcases hq with hq | hq
  · rw [rayPoint, rayPoint, outerSpace, hq, inward, if_pos rfl]
    simp only [proj]
    rw [outer_of_le h0.le (by simp only; linarith)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    ring
  · rw [rayPoint, rayPoint, outerSpace, hq, inward, if_neg h0.ne']
    simp only [proj]
    rw [outer_of_ge h0.le (by simp only; linarith)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    ring

/-- The points of the half-lines are those of no other end point, and lie outside the box. -/
theorem eq_of_rayPoint_eq (h0 : 0 < h) {q q' : ℝ × ℝ × ℝ} (hq : q.2.2 = 0 ∨ q.2.2 = h)
    (hq' : q'.2.2 = 0 ∨ q'.2.2 = h) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (he : rayPoint q d = rayPoint q' d') : q = q' ∧ d = d' := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
  obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
  simp only [rayPoint, inward] at e1 e2 e3
  have key : q.2.2 = q'.2.2 ∧ d = d' := by
    rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;> rw [hq, hq'] at e3 ⊢
    · exact ⟨rfl, by simpa using e3⟩
    · rw [if_pos rfl, if_neg h0.ne'] at e3
      linarith
    · rw [if_pos rfl, if_neg h0.ne'] at e3
      linarith
    · rw [if_neg h0.ne'] at e3
      exact ⟨rfl, by linarith⟩
  exact ⟨Prod.ext e1 (Prod.ext e2 key.1), key.2⟩

/-- The height of a point of a half-line. -/
theorem rayPoint_height (h0 : 0 < h) {q : ℝ × ℝ × ℝ} (hq : q.2.2 = 0 ∨ q.2.2 = h) (d : ℝ) :
    (rayPoint q d).2.2 = -d ∨ (rayPoint q d).2.2 = h + d := by
  rcases hq with hq | hq <;> simp only [rayPoint, hq, inward]
  · simp
  · rw [if_neg h0.ne']
    exact Or.inr (by ring)

section Tangle

variable {k l : ℕ} {T : TangleB k l}

theorem height_arc_zero (T : TangleB k l) (i : Fin k) :
    (T.arc i 0).2.2 = 0 ∨ (T.arc i 0).2.2 = T.height := (T.arc_zero_mem i).2.2.2

theorem height_arc_one (T : TangleB k l) (i : Fin k) :
    (T.arc i 1).2.2 = 0 ∨ (T.arc i 1).2.2 = T.height := (T.arc_one_mem i).2.2.2

/-- In its box, a point of an arc has a height between those of the faces. -/
theorem arc_mem_box (T : TangleB k l) (i : Fin k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (T.arc i s).1 ∧ 0 ≤ (T.arc i s).2.2 ∧ (T.arc i s).2.2 ≤ T.height := by
  have h0 := T.height_pos
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · refine ⟨(T.arc_zero_mem i).1, ?_⟩
    rcases height_arc_zero T i with h | h <;> rw [h]
    · exact ⟨le_rfl, h0.le⟩
    · exact ⟨h0.le, le_rfl⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · refine ⟨(T.arc_one_mem i).1, ?_⟩
    rcases height_arc_one T i with h | h <;> rw [h]
    · exact ⟨le_rfl, h0.le⟩
    · exact ⟨h0.le, le_rfl⟩
  · have := T.arc_mem_openBox i s ⟨h1, h2⟩
    exact ⟨this.1, this.2.2.2.2.1.le, this.2.2.2.2.2.le⟩

/-- Outside the parameters from `0` to `1` an arc runs on a half-line. -/
theorem HasRays.exists_rayPoint (hT : HasRays T) (i : Fin k) {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    ∃ t ∈ ({0, 1} : Set ℝ), ∃ d > 0, s = t + (2 * t - 1) * d ∧
      T.arc i s = rayPoint (T.arc i t) d := by
  rcases lt_or_ge s 0 with h | h
  · refine ⟨0, by simp, -s, neg_pos.2 h, by ring, ?_⟩
    rw [← hT.start i (-s) (neg_nonneg.2 h.le), neg_neg]
  · have h1 : 1 < s := not_le.1 fun h1 => hs ⟨h, h1⟩
    refine ⟨1, by simp, s - 1, sub_pos.2 h1, by ring, ?_⟩
    rw [← hT.stop i (s - 1) (sub_nonneg.2 h1.le), add_sub_cancel]

theorem height_of_mem (T : TangleB k l) (i : Fin k) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    (T.arc i t).2.2 = 0 ∨ (T.arc i t).2.2 = T.height := by
  rcases ht with rfl | rfl
  · exact height_arc_zero T i
  · exact height_arc_one T i

/-- Up to the distance `D` from the box, the arcs with their half-lines are at most by `D` below or
above the box. -/
theorem HasRays.arc_mem_strip (hT : HasRays T) (i : Fin k) {s D : ℝ} (hD : 0 ≤ D) (h1 : -D ≤ s)
    (h2 : s ≤ 1 + D) :
    0 < (T.arc i s).1 ∧ -D ≤ (T.arc i s).2.2 ∧ (T.arc i s).2.2 ≤ T.height + D := by
  have h0 := T.height_pos
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · obtain ⟨h3, h4, h5⟩ := arc_mem_box T i hs
    exact ⟨h3, by linarith, by linarith⟩
  · obtain ⟨t, ht, d, hd, e1, e2⟩ := hT.exists_rayPoint i hs
    have h3 : d ≤ D := by
      rcases ht with rfl | rfl <;> linarith
    have h4 : 0 < (T.arc i t).1 := by
      rcases ht with rfl | rfl
      · exact (T.arc_zero_mem i).1
      · exact (T.arc_one_mem i).1
    rw [e2]
    refine ⟨h4, ?_⟩
    rcases rayPoint_height h0 (height_of_mem T i ht) d with h5 | h5 <;> rw [h5] <;>
      constructor <;> linarith

/-- The arcs with their half-lines are disjoint and have no double points. -/
theorem HasRays.arc_injective (hT : HasRays T) {i i' : Fin k} {s s' : ℝ}
    (he : T.arc i s = T.arc i' s') : i = i' ∧ s = s' := by
  have h0 := T.height_pos
  have key : ∀ i i' s s', s ∈ Icc (0 : ℝ) 1 → s' ∉ Icc (0 : ℝ) 1 → T.arc i s ≠ T.arc i' s' := by
    intro i i' s s' hs hs' he
    obtain ⟨t, ht, d, hd, -, e⟩ := hT.exists_rayPoint i' hs'
    obtain ⟨-, h1, h2⟩ := arc_mem_box T i hs
    rw [he, e] at h1 h2
    rcases rayPoint_height h0 (height_of_mem T i' ht) d with h3 | h3 <;> rw [h3] at h1 h2 <;>
      linarith
  by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> by_cases hs' : s' ∈ Icc (0 : ℝ) 1
  · exact T.arc_injective i i' s hs s' hs' he
  · exact absurd he (key _ _ _ _ hs hs')
  · exact absurd he.symm (key _ _ _ _ hs' hs)
  · obtain ⟨t, ht, d, hd, e1, e2⟩ := hT.exists_rayPoint i hs
    obtain ⟨t', ht', d', hd', e1', e2'⟩ := hT.exists_rayPoint i' hs'
    rw [e2, e2'] at he
    obtain ⟨h1, rfl⟩ := eq_of_rayPoint_eq h0 (height_of_mem T i ht) (height_of_mem T i' ht') hd.le
      hd'.le he
    have hI : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
      rintro t (rfl | rfl) <;> simp
    obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t (hI t ht) t' (hI t' ht') h1
    exact ⟨rfl, e1.trans e1'.symm⟩

/-- The arcs with their half-lines do not meet the closed components. -/
theorem HasRays.arc_ne_circle (hT : HasRays T) (i : Fin k) (j : Fin l) (s s' : ℝ) :
    T.arc i s ≠ T.circle j s' := by
  intro he
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact T.arc_ne_circle i j s hs s' he
  · obtain ⟨t, ht, d, hd, -, e⟩ := hT.exists_rayPoint i hs
    obtain ⟨-, -, -, -, h1, h2⟩ := T.circle_mem_openBox j s'
    rw [← he, e] at h1 h2
    rcases rayPoint_height T.height_pos (height_of_mem T i ht) d with h3 | h3 <;>
      rw [h3] at h1 h2 <;> linarith

theorem inward_ne_zero (z : ℝ) : inward z ≠ 0 := by
  unfold inward
  split_ifs <;> norm_num

/-- Outwards on a half-line the velocity is vertical. -/
theorem hasDerivAt_rayPoint (q : ℝ × ℝ × ℝ) (d : ℝ) :
    HasDerivAt (rayPoint q) (0, 0, -inward q.2.2) d := by
  refine (hasDerivAt_const d q.1).prodMk ((hasDerivAt_const d q.2.1).prodMk ?_)
  simpa using ((hasDerivAt_id d).const_mul (inward q.2.2)).const_sub q.2.2

/-- The velocity of an arc before its start. -/
theorem HasRays.deriv_of_neg (hT : HasRays T) (i : Fin k) {s : ℝ} (hs : s < 0) :
    deriv (T.arc i) s = (0, 0, inward (T.arc i 0).2.2) := by
  have h : T.arc i =ᶠ[𝓝 s] fun s => rayPoint (T.arc i 0) (-s) := by
    filter_upwards [gt_mem_nhds hs] with s hs
    rw [← hT.start i (-s) (neg_nonneg.2 hs.le), neg_neg]
  have h1 := (hasDerivAt_rayPoint (T.arc i 0) (-s)).scomp s (hasDerivAt_neg s)
  rw [h.deriv_eq]
  exact h1.deriv.trans (by simp)

/-- The velocity of an arc after its end. -/
theorem HasRays.deriv_of_one_lt (hT : HasRays T) (i : Fin k) {s : ℝ} (hs : 1 < s) :
    deriv (T.arc i) s = (0, 0, -inward (T.arc i 1).2.2) := by
  have h : T.arc i =ᶠ[𝓝 s] fun s => rayPoint (T.arc i 1) (s - 1) := by
    filter_upwards [lt_mem_nhds hs] with s hs
    rw [← hT.stop i (s - 1) (sub_nonneg.2 hs.le), add_sub_cancel]
  have h1 := (hasDerivAt_rayPoint (T.arc i 1) (s - 1)).scomp s ((hasDerivAt_id s).sub_const 1)
  rw [h.deriv_eq]
  exact h1.deriv.trans (by simp)

/-- No other point of the tangle with its half-lines has the same projection as a point of a
half-line. -/
theorem HasRays.eq_of_proj_eq (hT : HasRays T) {i : Fin k} {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1)
    (x : Fin k ⊕ Fin l) (t : ℝ) (he : proj (T.arc i s) = proj (T.curve x t)) :
    T.arc i s = T.curve x t := by
  have h0 := T.height_pos
  have hy : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), (T.arc i t).2.1 = 0 := by
    rintro i t (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  obtain ⟨r, hr, d, hd, -, e⟩ := hT.exists_rayPoint i hs
  have e2 : (T.arc i s).2.2 = (T.curve x t).2.2 := (Prod.ext_iff.1 he).2
  refine Prod.ext (Prod.ext_iff.1 he).1 (Prod.ext ?_ e2)
  have h1 := rayPoint_height h0 (height_of_mem T i hr) d
  rw [← e, e2] at h1
  rcases x with i' | j
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨-, h2, h3⟩ := arc_mem_box T i' ht
      have h4 : (T.curve (Sum.inl i') t) = T.arc i' t := rfl
      rw [h4] at h1
      rcases h1 with h1 | h1 <;> rw [h1] at h2 h3 <;> linarith
    · obtain ⟨r', hr', d', -, -, e'⟩ := hT.exists_rayPoint i' ht
      show (T.arc i s).2.1 = (T.arc i' t).2.1
      rw [e, e']
      exact (hy i r hr).trans (hy i' r' hr').symm
  · obtain ⟨-, -, -, -, h2, h3⟩ := T.circle_mem_openBox j t
    have h4 : (T.curve (Sum.inr j) t) = T.circle j t := rfl
    rw [h4] at h1
    rcases h1 with h1 | h1 <;> rw [h1] at h2 h3 <;> linarith

/-- The arcs have a velocity on their half-lines too. -/
theorem HasRays.deriv_ne_zero (hT : HasRays T) (i : Fin k) (s : ℝ) : deriv (T.arc i) s ≠ 0 := by
  rcases lt_or_ge s 0 with h | h
  · rw [hT.deriv_of_neg i h]
    simp [inward_ne_zero]
  · rcases le_or_gt s 1 with h1 | h1
    · exact T.arc_deriv_ne_zero i s ⟨h, h1⟩
    · rw [hT.deriv_of_one_lt i h1]
      simp [inward_ne_zero]

end Tangle

end FurtherTheorems.TangleCobordism
