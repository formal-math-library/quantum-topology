/-
The corners of a cell and the curves of its edges.
-/
import Canon.Lemmas.BorderedFloer.BetaCollar
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry

/-!
# The curves of the edges of a cell

An upper edge of a cell lies on one circle, and so does a lower edge that meets a lower circle.
A point of a lower edge on an arc is joined along the edge, away from the puncture, to a corner on
the same arc.  The puncture is met only in the chord case, inside the lower edge.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_edge_of_norm_eq_one`: the circle.
* `FloerTheory.BorderedNice.Cell.beta_edge_mem`, `FloerTheory.BorderedNice.Cell.alpha_edge_mem`: the
  edges.
* `FloerTheory.BorderedNice.Cell.exists_end_mem_arc`: the ends of a lower edge on an arc.
* `FloerTheory.BorderedNice.Cell.exists_of_param_eq_puncture`: the point over the puncture.
-/

open Set Metric HeegaardFloer BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedNice

/-- A preconnected set covered by two closed sets with no common point in it lies in each that it
meets. -/
theorem subset_of_closed_cover {S : Type*} [TopologicalSpace S] {s A B : Set S}
    (hs : IsPreconnected s) (hA : IsClosed A) (hB : IsClosed B) (hcov : s ⊆ A ∪ B)
    (hno : ∀ a ∈ s, a ∈ A → a ∈ B → False) {a : S} (ha : a ∈ s) (haA : a ∈ A) : s ⊆ A := by
  intro b hb
  by_contra hbA
  obtain ⟨c, hc, hcA, hcB⟩ := isPreconnected_closed_iff.1 hs A B hA hB hcov ⟨a, ha, haA⟩
    ⟨b, hb, (hcov hb).resolve_left hbA⟩
  exact hno c hc hcA hcB

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A preconnected subset of the upper circles lies in the circle of each of its points. -/
theorem subset_range_beta {s : Set H.Surface} (hs : IsPreconnected s) (hsub : s ⊆ H.betaSet)
    {j : Fin H.genus} {a : H.Surface} (ha : a ∈ s) (haj : a ∈ range (H.beta j)) :
    s ⊆ range (H.beta j) := by
  refine subset_of_closed_cover hs (BetaCollar.isClosed_range_beta j)
    ((toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => BetaCollar.isClosed_range_beta (H := H) i)
    (fun b hb => ?_) (fun b _ h1 h2 => ?_) ha haj
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hb)
    rcases eq_or_ne i j with rfl | hij
    exacts [.inl hi, .inr (mem_biUnion hij hi)]
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h2
    exact disjoint_left.1 (H.circle_spec.2.2.1 hi) h h1

/-- A preconnected subset of the lower curves that avoids the puncture, or the puncture is off the
curve of one of its points, lies in that curve. -/
theorem subset_range_alphaCurve {s : Set H.Surface} (hs : IsPreconnected s)
    (hsub : s ⊆ H.alphaSet) {l : Fin H.alphaCount ⊕ Fin (2 * k)}
    (hp : H.puncture ∉ s ∨ H.puncture ∉ range (DomainFiniteness.alphaCurve H l)) {a : H.Surface}
    (ha : a ∈ s) (hal : a ∈ range (DomainFiniteness.alphaCurve H l)) :
    s ⊆ range (DomainFiniteness.alphaCurve H l) := by
  have hcl : ∀ i, IsClosed (range (DomainFiniteness.alphaCurve H i)) := fun i =>
    (isCompact_range (DomainFiniteness.alphaCurve_spec H i).1.continuous).isClosed
  refine subset_of_closed_cover hs (hcl l) (isClosed_singleton.union
    ((toFinite {i | i ≠ l}).isClosed_biUnion fun i _ => hcl i))
    (B := {H.puncture} ∪ ⋃ i ∈ {i | i ≠ l}, range (DomainFiniteness.alphaCurve H i))
    (fun b hb => ?_) (fun b hb h1 h2 => ?_) ha hal
  · rcases eq_or_ne b H.puncture with rfl | hne
    · exact .inr (.inl rfl)
    obtain ⟨i, t, rfl⟩ := DomainFiniteness.exists_alphaCurve H (hsub hb) hne
    rcases eq_or_ne i l with rfl | hil
    exacts [.inl (mem_range_self t), .inr (.inr (mem_biUnion hil (mem_range_self t)))]
  · have hne : b ≠ H.puncture := fun e => by
      subst e
      exact hp.elim (fun h => h hb) fun h => h h1
    rcases h2 with h2 | h2
    · exact hne h2
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h2
      exact hi (DomainFiniteness.eq_of_mem_range_alphaCurve H hne h h1)

namespace Cell

variable {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {n : H.Surface → ℤ} (C : Cell H x y ρs n)

include C

/-- The points at the lower end, with the first again at the last angle. -/
theorem bot_mem {i : ℕ} (hi : i ≤ C.sides) :
    C.param (circlePoint (C.corner (2 * i))) ∈ x.1 \ y.1 := by
  rcases hi.lt_or_eq with hi | rfl
  · exact C.bot_eq ▸ mem_image_of_mem _ (mem_Iio.2 hi)
  · rw [C.corner_last, show circlePoint (C.corner 0 + 2 * π) = circlePoint (C.corner (2 * 0)) by
      unfold circlePoint
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]
    exact C.bot_eq ▸ mem_image_of_mem (fun i => C.param (circlePoint (C.corner (2 * i))))
      (mem_Iio.2 C.sides_pos)

/-- The points at the upper end. -/
theorem top_mem {i : ℕ} (hi : i < C.sides) :
    C.param (circlePoint (C.corner (2 * i + 1))) ∈ y.1 \ x.1 :=
  C.top_eq ▸ mem_image_of_mem _ (mem_Iio.2 hi)

/-- A point inside an edge is no corner. -/
theorem circlePoint_ne_corner {l j : ℕ} (hl : l < 2 * C.sides) (hj : j < 2 * C.sides) {s : ℝ}
    (hs : s ∈ Ioo (C.corner l) (C.corner (l + 1))) :
    circlePoint s ≠ circlePoint (C.corner j) := by
  intro e
  have hlast := C.corner_last
  have h1 := C.corner_lt (2 * C.sides - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1
  have h0 : C.corner 0 ≤ s := (C.corner_mono (Nat.zero_le l) hl.le).trans hs.1.le
  have hs2 : s < C.corner (2 * C.sides) := hs.2.trans_le (C.corner_mono hl le_rfl)
  have he : s = C.corner j := circlePoint_injOn
    (a := C.corner 0) (b := max s (C.corner (2 * C.sides - 1)))
    (max_lt (by linarith) (by linarith)) ⟨h0, le_max_left _ _⟩
    ⟨C.corner_mono (Nat.zero_le j) hj.le,
      (C.corner_mono (by omega) (Nat.sub_le _ _)).trans (le_max_right _ _)⟩ e
  rcases Nat.lt_or_ge l j with h | h
  · exact (hs.2.trans_le (C.corner_mono h hj.le)).ne he
  · exact ((C.corner_mono h hl.le).trans_lt hs.1).ne' he

/-- Different corners are different points. -/
theorem circlePoint_corner_inj {i j : ℕ} (hi : i < 2 * C.sides) (hj : j < 2 * C.sides)
    (e : circlePoint (C.corner i) = circlePoint (C.corner j)) : i = j := by
  have hlast := C.corner_last
  have h1 := C.corner_lt (2 * C.sides - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1
  have he := circlePoint_injOn (a := C.corner 0) (b := C.corner (2 * C.sides - 1)) (by linarith)
    ⟨C.corner_mono (Nat.zero_le i) hi.le, C.corner_mono (by omega) (Nat.sub_le _ _)⟩
    ⟨C.corner_mono (Nat.zero_le j) hj.le, C.corner_mono (by omega) (Nat.sub_le _ _)⟩ e
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd he ((C.corner_lt i (by omega)).trans_le (C.corner_mono h hj.le)).ne
  · exact h
  · exact absurd he ((C.corner_lt j (by omega)).trans_le (C.corner_mono h hi.le)).ne'

/-- A point of the circle is a corner or lies inside an edge. -/
theorem exists_edge_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    (hc : z ∉ (fun i => circlePoint (C.corner i)) '' Iio (2 * C.sides)) :
    ∃ l < 2 * C.sides, ∃ s ∈ Ioo (C.corner l) (C.corner (l + 1)), circlePoint s = z := by
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq hz (C.corner 0)
  rw [← C.corner_last] at ht
  obtain ⟨l, hl, htl⟩ : ∃ l < 2 * C.sides, t ∈ Ico (C.corner l) (C.corner (l + 1)) := by
    by_contra! hcon
    have : ∀ i ≤ 2 * C.sides, C.corner i ≤ t := fun i hi => by
      induction i with
      | zero => exact ht.1
      | succ m ih => exact le_of_not_gt fun h => hcon m (by omega) ⟨ih (by omega), h⟩
    exact ht.2.not_ge (this _ le_rfl)
  exact ⟨l, hl, t, ⟨lt_of_le_of_ne htl.1 fun e => hc ⟨l, hl, congrArg circlePoint e⟩, htl.2⟩, rfl⟩

/-- An edge is preconnected. -/
theorem isPreconnected_edge (a b : ℝ) :
    IsPreconnected ((fun t => C.param (circlePoint t)) '' uIcc a b) :=
  isPreconnected_uIcc.image _ C.continuous_edge.continuousOn

/-- An upper edge is on the circle of each of its points. -/
theorem beta_edge_mem {i : ℕ} (hi : i < C.sides) {t s : ℝ}
    (ht : t ∈ Icc (C.corner (2 * i + 1)) (C.corner (2 * i + 2)))
    (hs : s ∈ Icc (C.corner (2 * i + 1)) (C.corner (2 * i + 2))) {j : Fin H.genus}
    (h : C.param (circlePoint t) ∈ range (H.beta j)) :
    C.param (circlePoint s) ∈ range (H.beta j) :=
  subset_range_beta (C.isPreconnected_edge t s)
    (by rintro _ ⟨r, hr, rfl⟩; exact C.beta_arc i hi r (uIcc_subset_Icc ht hs hr))
    (mem_image_of_mem _ left_mem_uIcc) h (mem_image_of_mem _ right_mem_uIcc)

/-- A piece of a lower edge is on the curve of each of its points, when it avoids the puncture or
the curve does. -/
theorem alpha_edge_mem {i : ℕ} (hi : i < C.sides) {t s : ℝ}
    (ht : t ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1)))
    (hs : s ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1)))
    {l : Fin H.alphaCount ⊕ Fin (2 * k)}
    (hp : (∀ r ∈ uIcc t s, C.param (circlePoint r) ≠ H.puncture) ∨
      H.puncture ∉ range (DomainFiniteness.alphaCurve H l))
    (h : C.param (circlePoint t) ∈ range (DomainFiniteness.alphaCurve H l)) :
    C.param (circlePoint s) ∈ range (DomainFiniteness.alphaCurve H l) :=
  subset_range_alphaCurve (C.isPreconnected_edge t s)
    (by rintro _ ⟨r, hr, rfl⟩; exact C.alpha_arc i hi r (uIcc_subset_Icc ht hs hr))
    (hp.imp_left fun h ⟨r, hr, e⟩ => h r hr e)
    (mem_image_of_mem _ left_mem_uIcc) h (mem_image_of_mem _ right_mem_uIcc)

/-- A lower edge is on the lower circle of each of its points. -/
theorem alpha_circle_mem {i : ℕ} (hi : i < C.sides) {t s : ℝ}
    (ht : t ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1)))
    (hs : s ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1))) {a : Fin H.alphaCount}
    (h : C.param (circlePoint t) ∈ range (H.alpha a)) :
    C.param (circlePoint s) ∈ range (H.alpha a) :=
  C.alpha_edge_mem hi ht hs (l := .inl a)
    (.inr fun h' => disjoint_left.1 (H.circle_spec.2.1 a).2 h' H.endChart_spec.1) h

/-- The puncture is met only for a chord, at one point inside the lower edge. -/
theorem exists_of_param_eq_puncture {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : C.param z = H.puncture) :
    C.sides = 1 ∧ ∃ t ∈ Ioo (C.corner 0) (C.corner 1),
      z = circlePoint t ∧ C.param (circlePoint t) = H.puncture := by
  rcases C.east with ⟨-, hno⟩ | ⟨c, -, -, h1, ⟨t, ht, he⟩, -⟩
  · exact absurd (h ▸ mem_image_of_mem _ hz) hno
  · exact ⟨h1, t, ht, C.injOn hz (circlePoint_mem t) (h.trans he.symm), he⟩

/-- The ends of a lower edge: a point of it on an arc, other than the puncture, is joined to one
of them along the arc, and to the upper one when the edge misses the puncture. -/
theorem exists_end_mem_arc {i : ℕ} (hi : i < C.sides) {s : ℝ}
    (hs : s ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1))) {a : Fin (2 * k)}
    (hne : C.param (circlePoint s) ≠ H.puncture)
    (h : C.param (circlePoint s) ∈ range (H.arc a)) :
    (∃ l, l < C.sides ∧ C.param (circlePoint (C.corner (2 * l + 1))) ∈ range (H.arc a)) ∨
      ∃ l, l ≤ C.sides ∧ C.param (circlePoint (C.corner (2 * l))) ∈ range (H.arc a) := by
  have hlt := C.corner_lt (2 * i) (by omega)
  by_cases hfree : ∀ r ∈ uIcc s (C.corner (2 * i + 1)), C.param (circlePoint r) ≠ H.puncture
  · exact .inl ⟨i, hi, C.alpha_edge_mem hi hs (right_mem_Icc.2 hlt.le) (l := .inr a) (.inl hfree) h⟩
  push Not at hfree
  obtain ⟨p, hp, hpe⟩ := hfree
  rw [uIcc_of_le hs.2] at hp
  refine .inr ⟨i, hi.le, C.alpha_edge_mem hi hs (left_mem_Icc.2 hlt.le) (l := .inr a)
    (.inl fun r hr e => hne ?_) h⟩
  rw [uIcc_of_ge hs.1] at hr
  have : r = p := C.injOn_edge (i := 2 * i) (by omega) ⟨hr.1, hr.2.trans hs.2⟩
    ⟨hs.1.trans hp.1, hp.2⟩ (e.trans hpe.symm)
  rw [le_antisymm hp.1 (this ▸ hr.2)]
  exact hpe

/-- Without chords a point of a lower edge on an arc has the upper end of the edge on it. -/
theorem top_mem_arc (hρ : ρs = []) {i : ℕ} (hi : i < C.sides) {s : ℝ}
    (hs : s ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1))) {a : Fin (2 * k)}
    (h : C.param (circlePoint s) ∈ range (H.arc a)) :
    C.param (circlePoint (C.corner (2 * i + 1))) ∈ range (H.arc a) :=
  C.alpha_edge_mem hi hs (right_mem_Icc.2 (C.corner_lt (2 * i) (by omega)).le) (l := .inr a)
    (.inl fun r _ e => by
      rcases C.east with ⟨-, hno⟩ | ⟨c, -, h', -⟩
      · exact hno ⟨_, circlePoint_mem r, e⟩
      · simp [hρ] at h') h

end Cell

end FloerTheory.BorderedNice
