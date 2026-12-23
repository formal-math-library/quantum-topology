/-
Strips on a surface that end on circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripOrder
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Strips that end on circles

A surface carries circles with collars and disjoint strips that run straight into the circles.  The
ends of the strips follow each other in a cyclic order on each circle.

## Main definitions

* `FurtherProofs.ContactClass.stripTurn`: a strip seen from one of its two ends.
* `FurtherProofs.ContactClass.IsStripFrame`: the circles and the strips.

## Main results

* `FurtherProofs.ContactClass.IsStripFrame.exists_successor`: the next end.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- The coordinates of a strip seen from its end `1` (`b = true`) or from its end `0`. -/
def stripTurn (b : Bool) (w : ℂ) : ℂ := if b then w else 1 - w

/-- The turn is an involution. -/
theorem stripTurn_stripTurn (b : Bool) (w : ℂ) : stripTurn b (stripTurn b w) = w := by
  cases b <;> simp [stripTurn]

/-- The turn is continuous. -/
theorem continuous_stripTurn (b : Bool) : Continuous (stripTurn b) := by
  cases b
  · exact continuous_const.sub continuous_id
  · exact continuous_id

/-- The two ends see each other through the half turn. -/
theorem stripTurn_not (b : Bool) (w : ℂ) : stripTurn (!b) w = stripTurn b (1 - w) := by
  cases b <;> simp [stripTurn]

/-- The turn keeps the rectangles. -/
theorem stripTurn_mem {b : Bool} {r : ℝ} {w : ℂ} (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-r) r) :
    stripTurn b w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-r) r := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  cases b
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [stripTurn] <;> linarith
  · exact ⟨⟨h1, h2⟩, h3, h4⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {κ : Type*}
  {d : ℕ}

/-- The circles `t ↦ C j t` with collars `C j` and the disjoint strips `S i` on the rectangle
`[0, 1] × [-1, 1]` are a *frame*: seen from the end `p` the strip runs straight into the circle
`J p`, with its middle at `m p`, half its width `c p` and slope `k p`. -/
structure IsStripFrame (C : κ → ℂ → X) (S : Fin d → ℂ → X) (J : Fin d × Bool → κ)
    (m c k : Fin d × Bool → ℝ) : Prop where
  /-- The strips have a width. -/
  width_pos : ∀ p, 0 < c p
  /-- They run across the circles. -/
  slope_pos : ∀ p, 0 < k p
  /-- The collars are local diffeomorphisms. -/
  isLocalDiffeomorph_collar : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (C j)
  /-- They are embedded and disjoint. -/
  collar_eq_iff : ∀ {i j : κ} {w z : ℂ},
    C i w = C j z ↔ i = j ∧ ∃ l : ℤ, w = z + (l * (2 * Real.pi) : ℝ)
  /-- The strips are local diffeomorphisms. -/
  isLocalDiffeomorphAt_strip : ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (S i) w
  /-- They are embedded and disjoint. -/
  eq_of_strip_eq : ∀ {i j : Fin d}, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1,
    ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, S i w = S j z → i = j ∧ w = z
  /-- Their ends are straight. -/
  strip_eq : ∀ p : Fin d × Bool, ∀ᶠ s in 𝓝 (1 : ℝ), ∀ u ∈ Icc (-1 : ℝ) 1,
    S p.1 (stripTurn p.2 ⟨s, u⟩) = C (J p) ⟨m p + c p * u, k p * (1 - s)⟩
  /-- Only their ends are on the circles. -/
  re_eq : ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, ∀ j, ∀ t : ℝ, S i w = C j t →
    w.re = 0 ∨ w.re = 1

/-- The parameter at which the gap after the end `p` meets the next end. -/
def gapStop (m c : Fin d × Bool → ℝ) (ν : Equiv.Perm (Fin d × Bool)) (r : Fin d × Bool → ℤ)
    (p : Fin d × Bool) : ℝ :=
  m (ν p) + r p * (2 * Real.pi) - 3 / 4 * c (ν p)

/-- The end `ν p` is the next one after `p` on its circle, with `r p` turns between them: nothing is
in the gap between the strips of three quarters of the width, and these gaps and strips cover the
circles that have an end. -/
structure IsNext (J : Fin d × Bool → κ) (m c : Fin d × Bool → ℝ) (ν : Equiv.Perm (Fin d × Bool))
    (r : Fin d × Bool → ℤ) : Prop where
  /-- The next end is on the same circle. -/
  circle_eq : ∀ p, J (ν p) = J p
  /-- It comes later. -/
  lt : ∀ p, m p + 3 / 4 * c p < gapStop m c ν r p
  /-- There is no end between them. -/
  notMem : ∀ p q, J q = J p → ∀ t ∈ Icc (m q - 3 / 4 * c q) (m q + 3 / 4 * c q), ∀ l : ℤ,
    t + l * (2 * Real.pi) ∉ Ioo (m p + 3 / 4 * c p) (gapStop m c ν r p)
  /-- The ends and the gaps cover the circles. -/
  exists_mem : ∀ p₀ t, ∃ p, ∃ l : ℤ, J p = J p₀ ∧
    t + l * (2 * Real.pi) ∈ Ico (m p - 3 / 4 * c p) (gapStop m c ν r p)

namespace IsStripFrame

variable {C : κ → ℂ → X} {S : Fin d → ℂ → X} {J : Fin d × Bool → κ} {m c k : Fin d × Bool → ℝ}
  (h : IsStripFrame C S J m c k)

include h

/-- The end of a strip on its circle. -/
theorem strip_one (p : Fin d × Bool) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    S p.1 (stripTurn p.2 ⟨1, u⟩) = C (J p) ((m p + c p * u : ℝ) : ℂ) := by
  rw [(h.strip_eq p).self_of_nhds u hu, sub_self, mul_zero]
  rfl

/-- A point of a strip on a circle is on an end. -/
theorem exists_end {i : Fin d} {w : ℂ} (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) {j : κ} {t : ℝ}
    (he : S i w = C j t) : ∃ b, (stripTurn b w).re = 1 := by
  rcases h.re_eq i w hw j t he with h1 | h1
  · exact ⟨false, by simp [stripTurn, h1]⟩
  · exact ⟨true, by simpa [stripTurn] using h1⟩

/-- Different points of the ends are different points of the circles. -/
theorem eq_of_end_eq {p q : Fin d × Bool} {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : v ∈ Icc (-1 : ℝ) 1) {l : ℤ} (hJ : J p = J q)
    (he : m p + c p * u = m q + c q * v + l * (2 * Real.pi)) : p = q ∧ u = v ∧ l = 0 := by
  have h1 : S p.1 (stripTurn p.2 ⟨1, u⟩) = S q.1 (stripTurn q.2 ⟨1, v⟩) := by
    rw [h.strip_one p hu, h.strip_one q hv]
    exact h.collar_eq_iff.2 ⟨hJ, l, by rw [he]; push_cast; exact rfl⟩
  have hbox : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → (⟨1, u⟩ : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 :=
    fun hu => ⟨⟨zero_le_one, le_rfl⟩, hu⟩
  obtain ⟨h2, h3⟩ := h.eq_of_strip_eq _ (stripTurn_mem (hbox hu)) _ (stripTurn_mem (hbox hv)) h1
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  obtain rfl : i = j := h2
  have h4 : a = b := by
    have := congrArg re h3
    cases a <;> cases b <;> simp [stripTurn] at this ⊢
  subst h4
  have h5 : u = v := by
    have := congrArg (fun w => (stripTurn a w).im) h3
    simpa only [stripTurn_stripTurn] using this
  subst h5
  refine ⟨rfl, rfl, ?_⟩
  have h6 : (l : ℝ) * (2 * Real.pi) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h6).resolve_right Real.two_pi_pos.ne'

omit h in
/-- A point near the middle of an end has a coordinate. -/
theorem coord_mem {η m c : ℝ} (hc : 0 < c) (hη : η ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (m - η * c) (m + η * c)) :
    (t - m) / c ∈ Icc (-1 : ℝ) 1 ∧ m + c * ((t - m) / c) = t := by
  refine ⟨⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hc]
    nlinarith [ht.1]
  · rw [div_le_iff₀ hc]
    nlinarith [ht.2]

/-- **The next end exists.** -/
theorem exists_isNext : ∃ (ν : Equiv.Perm (Fin d × Bool)) (r : Fin d × Bool → ℤ),
    IsNext J m c ν r := by
  obtain ⟨ν, r, h1, h2⟩ := exists_successor (ι := Fin d × Bool) Real.two_pi_pos (c := J)
    (l := fun p => m p - 3 / 4 * c p) (u := fun p => m p + 3 / 4 * c p)
    (fun p => by linarith [h.width_pos p]) fun p q hJ s hs t ht l he => by
      have hu := coord_mem (h.width_pos p) (by norm_num) hs
      have hv := coord_mem (h.width_pos q) (by norm_num) ht
      rw [← hu.2, ← hv.2] at he
      obtain ⟨h1, -, h2⟩ := h.eq_of_end_eq hu.1 hv.1 hJ he
      exact ⟨h1, h2⟩
  have h3 : ∀ p, m (ν p) - 3 / 4 * c (ν p) + r p * (2 * Real.pi) = gapStop m c ν r p :=
    fun p => by
      rw [gapStop]
      ring
  refine ⟨ν, r, fun p => (h1 p).1, fun p => ?_, fun p q hq t ht l => ?_, fun p t => ?_⟩
  · rw [← h3]
    exact (h1 p).2.1
  · rw [← h3]
    exact (h1 p).2.2 q hq t ht l
  · simp only [← h3]
    exact h2 p t

variable {ν : Equiv.Perm (Fin d × Bool)} {r : Fin d × Bool → ℤ} (hν : IsNext J m c ν r)

include hν

/-- The next end is apart, also up to the edges of the strips. -/
theorem add_lt (p : Fin d × Bool) : m p + c p < m (ν p) + r p * (2 * Real.pi) - c (ν p) := by
  have h1 := hν.lt p
  rw [gapStop] at h1
  have hc := h.width_pos p
  have hc' := h.width_pos (ν p)
  by_contra! h2
  obtain ⟨x, hx⟩ : ∃ x, x = max (m p - c p) (m (ν p) + r p * (2 * Real.pi) - c (ν p)) := ⟨_, rfl⟩
  have hx1 : m p - c p ≤ x := hx ▸ le_max_left _ _
  have hx2 : m (ν p) + r p * (2 * Real.pi) - c (ν p) ≤ x := hx ▸ le_max_right _ _
  have hx3 : x ≤ m p + c p := hx ▸ max_le (by linarith) h2
  have hx4 : x ≤ m (ν p) + r p * (2 * Real.pi) + c (ν p) :=
    hx ▸ max_le (by linarith) (by linarith)
  have hu := coord_mem (η := 1) (m := m p) (t := x) hc le_rfl ⟨by linarith, by linarith⟩
  have hv := coord_mem (η := 1) (m := m (ν p)) (t := x - r p * (2 * Real.pi)) hc' le_rfl
    ⟨by linarith, by linarith⟩
  obtain ⟨h3, -, h4⟩ := h.eq_of_end_eq hu.1 hv.1 (hν.circle_eq p).symm (l := r p)
    (by rw [hu.2, hv.2]; ring)
  rw [← h3, h4] at h1
  push_cast at h1
  linarith

/-- **A point of a gap on a closed strip is a corner.** -/
theorem eq_of_mem_gap {p q : Fin d × Bool} {s v : ℝ}
    (hs : s ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p)) (hv : v ∈ Icc (-(3 / 4) : ℝ) (3 / 4))
    (hJ : J q = J p) {l : ℤ} (he : s = m q + c q * v + l * (2 * Real.pi)) :
    q = p ∧ v = 3 / 4 ∧ s = m p + 3 / 4 * c p ∨
      q = ν p ∧ v = -(3 / 4) ∧ s = gapStop m c ν r p := by
  have hc := h.width_pos q
  have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2.trans (by norm_num)⟩
  have h1 := hν.notMem p q hJ (m q + c q * v) ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ l
  rw [← he] at h1
  rcases hs.1.eq_or_lt with h2 | h2
  · obtain ⟨h3, h4, -⟩ := h.eq_of_end_eq (p := p) (q := q) (u := 3 / 4) (v := v) (by norm_num) hv'
      hJ.symm (l := l) (by rw [← he, ← h2]; ring)
    exact Or.inl ⟨h3.symm, h4.symm, h2.symm⟩
  · rcases hs.2.eq_or_lt with h3 | h3
    · obtain ⟨h4, h5, -⟩ := h.eq_of_end_eq (p := q) (q := ν p) (u := v) (v := -(3 / 4)) hv'
        (by norm_num) (hJ.trans (hν.circle_eq p).symm) (l := r p - l) (by
          have h4 := h3
          rw [he, gapStop] at h4
          push_cast
          linarith)
      exact Or.inr ⟨h4, h5, h3⟩
    · exact absurd ⟨h2, h3⟩ h1

/-- **Different gaps are disjoint.** -/
theorem eq_of_gap_eq {p q : Fin d × Bool} {s t : ℝ}
    (hs : s ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p))
    (ht : t ∈ Icc (m q + 3 / 4 * c q) (gapStop m c ν r q)) (hJ : J p = J q) {l : ℤ}
    (he : s = t + l * (2 * Real.pi)) : p = q ∧ l = 0 := by
  have key : ∀ {p q : Fin d × Bool} {s t : ℝ}
      (_ : s ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p))
      (_ : t ∈ Icc (m q + 3 / 4 * c q) (gapStop m c ν r q)) (_ : J p = J q) {l : ℤ}
      (_ : s = t + l * (2 * Real.pi)),
      m p + 3 / 4 * c p ≤ m q + 3 / 4 * c q + l * (2 * Real.pi) → p = q ∧ l = 0 := by
    intro p q s t hs ht hJ l he hle
    rcases h.eq_of_mem_gap hν (p := p) (q := q) (v := 3 / 4) (l := l)
      (s := m q + 3 / 4 * c q + l * (2 * Real.pi)) ⟨hle, by linarith [hs.2, ht.1]⟩ (by norm_num)
      hJ.symm (by ring) with ⟨rfl, -, h1⟩ | ⟨-, h1, -⟩
    · refine ⟨rfl, ?_⟩
      have h6 : (l : ℝ) * (2 * Real.pi) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 h6).resolve_right Real.two_pi_pos.ne'
    · norm_num at h1
  rcases le_total (m p + 3 / 4 * c p) (m q + 3 / 4 * c q + l * (2 * Real.pi)) with h1 | h1
  · exact key hs ht hJ he h1
  · obtain ⟨h2, h3⟩ := key ht hs hJ.symm (l := -l) (by push_cast; linarith)
      (by push_cast; linarith)
    exact ⟨h2.symm, neg_eq_zero.1 h3⟩

end IsStripFrame

end FurtherProofs.ContactClass
