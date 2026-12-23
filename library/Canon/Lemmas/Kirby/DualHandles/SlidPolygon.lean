/-
The paths around the polygons after a slide.
-/
import Canon.Lemmas.Kirby.DualHandles.SlideArcs

/-!
# The paths around a slid polygon

If a path runs around a polygon in normal position, the path with the rising polygons in place of
the strands runs around the polygon after the slide.  Its break points are the old ones and nine
more on each strand, at the shares `3/8 + k/32` of its gap.

## Main definitions

* `Kirby.DualHandles.cutBreaks`: the break points.

* `Kirby.DualHandles.IsReplaced`: a polygon with each strand replaced by other segments.

## Main results

* `Kirby.DualHandles.IsReplaced.realises_substitute`,
  `Kirby.DualHandles.IsSlide.realises_substitute`.
-/

open PolyLink Knot Real

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- The share of the gap of a strand at the `j`-th vertex of the replacing polygon. -/
def cutFrac (j : ℕ) : ℝ := if j = 0 then 0 else if 10 ≤ j then 1 else 3 / 8 + ((j : ℝ) - 1) / 32

/-- The time of the `j`-th vertex. -/
def cutTime (a b : Strand n → ℝ) (s : Strand n) (j : ℕ) : ℝ := a s + (b s - a s) * cutFrac j

/-- The break points after the slide. -/
def cutBreaks (B : Fin (n + 1) → Set ℝ) (strands : List (Strand n)) (a b : Strand n → ℝ) :
    Fin (n + 1) → Set ℝ :=
  Fin.cases (B 0) fun i => B i.succ ∪
    {t | ∃ s ∈ strands, s.comp = i ∧ ∃ j ≤ 10, ∃ m : ℤ, t = cutTime a b s j + m * (2 * π)}

/-- The `j`-th vertex of the replacing polygon in the direction of the component. -/
def Strand.turnVertex (ccw : Bool) (s : Strand n) (j : ℕ) : IntPoint :=
  (s.orient (s.helix ccw)).getD j (0, 0, 0)

/-- The shares lie in the gap. -/
theorem cutFrac_mem (j : ℕ) : cutFrac j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cutFrac
  split_ifs with h0 h10
  · simp
  · simp
  · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h2 : (j : ℝ) ≤ 9 := by exact_mod_cast (by omega : j ≤ 9)
    constructor <;> linarith

/-- The shares increase by at least `1/32`. -/
theorem cutFrac_add_le {i j : ℕ} (h : i < j) (hj : j ≤ 10) :
    cutFrac i + 1 / 32 ≤ cutFrac j := by
  interval_cases j <;> interval_cases i <;> norm_num [cutFrac]

/-- The first share is zero. -/
@[simp] theorem cutFrac_zero : cutFrac 0 = 0 := rfl

/-- The last share is one. -/
@[simp] theorem cutFrac_ten : cutFrac 10 = 1 := by simp [cutFrac]

/-- The vertices of the rising polygon. -/
theorem intPoint_helix (ccw : Bool) (s : Strand n) {j : ℕ} (hj : j ≤ 10) :
    intPoint ((s.helix ccw).getD j (0, 0, 0)) =
      handR3 ccw (levelPoint (helixVertex s.x (min (j - 1) 8)) (4 / 5 * (2 * cutFrac j - 1))) := by
  interval_cases j <;> cases ccw <;> refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [Strand.helix, helixVertex, helixCentre, cutFrac, pow_succ, intPoint] <;> ring

/-- A segment of the rising polygon. -/
theorem polyArc_segment (ccw : Bool) (s : Strand n) {j : ℕ} (hj : j < 10) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    handR3 ccw (s.polyArc ((1 - u) * (2 * cutFrac j - 1) + u * (2 * cutFrac (j + 1) - 1))) =
      (1 - u) • intPoint ((s.helix ccw).getD j (0, 0, 0)) +
        u • intPoint ((s.helix ccw).getD (j + 1) (0, 0, 0)) := by
  rw [intPoint_helix ccw s hj.le, intPoint_helix ccw s (show j + 1 ≤ 10 from hj),
    ← handR3_combine, Nat.add_sub_cancel]
  congr 1
  set σ := (1 - u) * (2 * cutFrac j - 1) + u * (2 * cutFrac (j + 1) - 1) with hσ
  have hh : helixHoriz s.x σ =
      (1 - u) • helixVertex s.x (min (j - 1) 8) + u • helixVertex s.x (min j 8) := by
    have hv : ∀ k, (k = 0 ∨ k = 8) → helixVertex s.x k = ((s.x / 1000000 : ℝ) : ℂ) := fun k hk => by
      rcases hk with rfl | rfl <;>
        (apply Complex.ext <;> (simp [helixVertex, helixCentre, pow_succ]; try ring))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [helixHoriz_of_le_abs, show min (0 - 1) 8 = 0 from rfl,
        hv _ (Or.inl rfl), ← add_smul, sub_add_cancel, one_smul]
      refine le_abs.2 (Or.inr ?_)
      rw [hσ, cutFrac_zero, show cutFrac (0 + 1) = 3 / 8 by norm_num [cutFrac]]
      linarith [hu.1, hu.2]
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj9
    · rw [helixHoriz_of_le_abs, show min (9 - 1) 8 = 8 from rfl, show min 9 8 = 8 from rfl,
        hv _ (Or.inr rfl), ← add_smul, sub_add_cancel,
        one_smul]
      refine le_abs.2 (Or.inl ?_)
      rw [hσ, cutFrac_ten, show cutFrac 9 = 5 / 8 by norm_num [cutFrac]]
      linarith [hu.1, hu.2]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [min_eq_left (by omega : k + 1 - 1 ≤ 8), min_eq_left (by omega : k + 1 ≤ 8),
      Nat.add_sub_cancel, helixHoriz]
    have ht : 16 * σ + 4 = k + u := by
      rw [hσ, show cutFrac (k + 1) = 3 / 8 + (k : ℝ) / 32 by
          rw [cutFrac, if_neg (by omega), if_neg (by omega)]; push_cast; ring,
        show cutFrac (k + 1 + 1) = 3 / 8 + ((k : ℝ) + 1) / 32 by
          rw [cutFrac, if_neg (by omega), if_neg (by omega)]; push_cast; ring]
      ring
    refine sum_clamp_eq (helixVertex s.x) (by omega) ?_ (fun i hi => ?_) (fun i hi _ => ?_)
    · rw [ht, add_sub_cancel_left, min_eq_right hu.2, max_eq_right hu.1]
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      rw [ht, min_eq_left (by linarith [hu.1]), max_eq_right zero_le_one]
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hi
      rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith [hu.2]))]
  refine PolyLink.ext3 ?_ ?_ ?_
  · simp [Strand.polyArc, hh]
  · simp [Strand.polyArc, hh]
  · simp [Strand.polyArc, hσ]
    ring

/-- Arcs through the vertices from below at the times `cutFrac` are arcs through them in either
direction. -/
theorem orient_segment (s : Strand n) {l : List IntPoint} (hl : l.length = 11) {G : ℝ → R3}
    (h : ∀ j < 10, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      G ((1 - u) * (2 * cutFrac j - 1) + u * (2 * cutFrac (j + 1) - 1)) =
        (1 - u) • intPoint (l.getD j (0, 0, 0)) + u • intPoint (l.getD (j + 1) (0, 0, 0)))
    {j : ℕ} (hj : j < 10) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    G (if s.up then 2 * ((1 - u) * cutFrac j + u * cutFrac (j + 1)) - 1
        else 1 - 2 * ((1 - u) * cutFrac j + u * cutFrac (j + 1))) =
      (1 - u) • intPoint ((s.orient l).getD j (0, 0, 0)) +
        u • intPoint ((s.orient l).getD (j + 1) (0, 0, 0)) := by
  cases hup : s.up
  · -- downwards the segments are those from below in the other order
    have hsym : ∀ i ≤ 10, cutFrac (10 - i) = 1 - cutFrac i ∧
        (s.orient l).getD i (0, 0, 0) = l.getD (10 - i) (0, 0, 0) := fun i hi => by
      constructor
      · interval_cases i <;> norm_num [cutFrac]
      · simp only [Strand.orient, hup, Bool.false_eq_true, if_false]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse
          (by omega), hl]
    obtain ⟨f1, v1⟩ := hsym j hj.le
    obtain ⟨f2, v2⟩ := hsym (j + 1) hj
    have key := h (10 - (j + 1)) (by omega) (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [show 10 - (j + 1) + 1 = 10 - j by omega, sub_sub_cancel, f1, f2, ← v1, ← v2] at key
    rw [if_neg Bool.false_ne_true, add_comm ((1 - u) • _), ← key]
    congr 1
    ring
  · rw [if_pos rfl, show s.orient l = l by simp [Strand.orient, hup], ← h j hj u hu]
    congr 1
    ring

/-- A segment of the rising polygon in the direction of the component. -/
theorem turn_segment (ccw : Bool) (s : Strand n) {j : ℕ} (hj : j < 10) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    handR3 ccw (s.polyArc (if s.up then 2 * ((1 - u) * cutFrac j + u * cutFrac (j + 1)) - 1
        else 1 - 2 * ((1 - u) * cutFrac j + u * cutFrac (j + 1)))) =
      (1 - u) • intPoint (s.turnVertex ccw j) + u • intPoint (s.turnVertex ccw (j + 1)) :=
  orient_segment s (G := fun σ => handR3 ccw (s.polyArc σ)) (by simp [Strand.helix])
    (fun _ hi _ hv => polyArc_segment ccw s hi hv) hj hu

/-- The edges of a path of eleven vertices are its ten segments. -/
theorem mem_zip_tail {l : List IntPoint} (hl : l.length = 11) {e : IntPoint × IntPoint} :
    e ∈ l.zip l.tail ↔ ∃ j < 10, e = (l.getD j (0, 0, 0), l.getD (j + 1) (0, 0, 0)) := by
  have hlz : (l.zip l.tail).length = 10 := by simp [hl]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hlz] at hj
    refine ⟨j, hj, ?_⟩
    simp only [List.getElem_zip, List.getElem_tail]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some,
      Option.getD_some]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_tail]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some,
      Option.getD_some]

/-- The rising polygons have eleven vertices. -/
theorem length_orient_helix (ccw : Bool) (s : Strand n) :
    (s.orient (s.helix ccw)).length = 11 := by
  cases hup : s.up <;> simp [Strand.orient, Strand.helix, hup]

/-- Different integer points are different points. -/
theorem intPoint_injective : Function.Injective intPoint := fun v w h => by
  have h0 := congrArg (fun p : R3 => p 0) h
  have h1 := congrArg (fun p : R3 => p 1) h
  have h2 := congrArg (fun p : R3 => p 2) h
  simp only [intPoint_zero, intPoint_one, intPoint_two,
    div_left_inj' (by norm_num : (1000000 : ℝ) ≠ 0), Int.cast_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- A strand is determined by its component and its edge. -/
theorem Strand.eq_of_edge_eq {s s' : Strand n} (hc : s.comp = s'.comp) (he : s.edge = s'.edge) :
    s = s' := by
  obtain ⟨c, x, up⟩ := s
  obtain ⟨c', x', up'⟩ := s'
  subst hc
  cases up <;> cases up' <;> simp [Strand.edge] at he ⊢ <;> omega

namespace StrandGaps

variable {u : Fin (n + 1) → List IntPoint} {strands : List (Strand n)} {a b : Strand n → ℝ}
  {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}

/-- The times of a strand in its shifted gap. -/
theorem cutTime_mem (hg : StrandGaps B q strands a b) {s : Strand n} (hs : s ∈ strands) (j : ℕ) :
    cutTime a b s j ∈ Set.Icc (a s) (b s) := by
  obtain ⟨h0, h1⟩ := cutFrac_mem j
  have := (hg.isGap s hs).2.2.1
  constructor <;> simp only [cutTime] <;> nlinarith

/-- The times increase. -/
theorem cutTime_add_le (hg : StrandGaps B q strands a b) {s : Strand n} (hs : s ∈ strands)
    {i j : ℕ} (h : i < j) (hj : j ≤ 10) :
    cutTime a b s i + (b s - a s) / 32 ≤ cutTime a b s j := by
  have := mul_le_mul_of_nonneg_left (cutFrac_add_le h hj)
    (sub_nonneg.2 (hg.isGap s hs).2.2.1.le)
  simp only [cutTime]
  linarith

/-- A new break point inside an old gap is on the gap of a strand. -/
theorem exists_of_mem_cut (hg : StrandGaps B q strands a b) (hB : ∀ i, IsBreakSet (B i) γ)
    {i : Fin n} {c d x : ℝ} (hcd : IsGap (B i.succ) c d) (hx : x ∈ cutBreaks B strands a b i.succ)
    (hxI : x ∈ Set.Ioo c d) :
    ∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, c = a s + m * (2 * π) ∧ d = b s + m * (2 * π) := by
  simp only [cutBreaks, Fin.cases_succ, Set.mem_union, Set.mem_ofPred_eq] at hx
  rcases hx with hx | ⟨s, hs, hc, j, -, m, rfl⟩
  · exact (hcd.notMem hx hxI.1 hxI.2).elim
  · have hs' := hg.isGap s hs
    rw [hc] at hs'
    have hsh := hs'.shift (hB _) m
    obtain ⟨h1, h2⟩ := hg.cutTime_mem hs j
    rcases hcd.eq_or_eq hsh ⟨hxI.1.le, hxI.2.le⟩ ⟨by linarith, by linarith⟩ with
      ⟨e1, e2⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨s, hs, hc, m, e1, e2⟩
    · exact absurd e hxI.2.ne
    · exact absurd e hxI.1.ne'

/-- The break points on the closed gap of a strand are its times. -/
theorem exists_cut_eq (hg : StrandGaps B q strands a b) (hB : ∀ i, IsBreakSet (B i) γ)
    {s : Strand n} (hs : s ∈ strands) {m : ℤ} {x : ℝ}
    (hx : x ∈ cutBreaks B strands a b s.comp.succ)
    (hxI : x - m * (2 * π) ∈ Set.Icc (a s) (b s)) :
    ∃ j ≤ 10, x = cutTime a b s j + m * (2 * π) := by
  rcases hxI.1.eq_or_lt with h0 | h0
  · exact ⟨0, by norm_num, by simp [cutTime]; linarith⟩
  rcases hxI.2.eq_or_lt with h1 | h1
  · exact ⟨10, le_rfl, by simp [cutTime]; linarith⟩
  simp only [cutBreaks, Fin.cases_succ, Set.mem_union, Set.mem_ofPred_eq] at hx
  have hsh := (hg.isGap s hs).shift (hB _) m
  rcases hx with hx | ⟨s', hs', hc, j, hj, m', rfl⟩
  · exact (hsh.notMem hx (by linarith) (by linarith)).elim
  · have hs'' := hg.isGap s' hs'
    rw [hc] at hs''
    obtain ⟨h2, h3⟩ := hg.cutTime_mem hs' j
    rcases hsh.eq_or_eq (hs''.shift (hB _) m') (s := cutTime a b s' j + m' * (2 * π))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · have hss : s' = s := hg.injective s' hs' s hs hc ⟨m - m', by push_cast; linarith⟩
      subst hss
      exact ⟨j, hj, by rw [show m' = m by
        have h4 : ((m : ℝ) - m') * (2 * π) = 0 := by linarith
        have h5 : (m' : ℝ) = m := by
          linarith [(mul_eq_zero.1 h4).resolve_right Real.two_pi_pos.ne']
        exact_mod_cast h5]⟩
    · exact absurd e (by linarith)
    · exact absurd e (by linarith)

/-- The new break points. -/
theorem isBreakSet_cut (hg : StrandGaps B q strands a b) (hB : ∀ i, IsBreakSet (B i) γ)
    (i : Fin (n + 1)) : IsBreakSet (cutBreaks B strands a b i) (γ / 32) := by
  have hγ : 0 < γ := (hB 0).pos
  induction i using Fin.cases with
  | zero => exact (hB 0).mono (by linarith) (by linarith)
  | succ i =>
    have hsub : ∀ x ∈ B i.succ, x ∈ cutBreaks B strands a b i.succ := fun x hx => by
      simp only [cutBreaks, Fin.cases_succ]
      exact Or.inl hx
    obtain ⟨x₀, hx₀⟩ := (hB i.succ).nonempty
    have hshift : ∀ x ∈ cutBreaks B strands a b i.succ, ∀ k : ℤ,
        x + k * (2 * π) ∈ cutBreaks B strands a b i.succ := fun x hx k => by
      simp only [cutBreaks, Fin.cases_succ, Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
      rcases hx with hx | ⟨s, hs, hc, j, hj, m, rfl⟩
      · exact Or.inl ((hB i.succ).add_int_mul_mem hx k)
      · exact Or.inr ⟨s, hs, hc, j, hj, m + k, by push_cast; ring⟩
    have near : ∀ x ∈ cutBreaks B strands a b i.succ, ∀ y ∈ cutBreaks B strands a b i.succ,
        ∀ c d, IsGap (B i.succ) c d → x < y → c ≤ x → y ≤ d → γ / 32 ≤ y - x := by
      intro x hx y hy c d hcd hxy hcx hyd
      have hgap := hcd.gap_le (hB _)
      by_cases hs : ∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, c = a s + m * (2 * π) ∧
          d = b s + m * (2 * π)
      · obtain ⟨s, hs, rfl, m, rfl, rfl⟩ := hs
        obtain ⟨j, hj, rfl⟩ := hg.exists_cut_eq hB hs (m := m) hx ⟨by linarith, by linarith⟩
        obtain ⟨k, hk, rfl⟩ := hg.exists_cut_eq hB hs (m := m) hy ⟨by linarith, by linarith⟩
        rcases lt_trichotomy j k with hlt | rfl | hlt
        · linarith [hg.cutTime_add_le hs hlt hk]
        · exact absurd hxy (lt_irrefl _)
        · linarith [hg.cutTime_add_le hs hlt hj]
      · have hxc : x = c := by
          by_contra hne
          exact hs (hg.exists_of_mem_cut hB hcd hx
            ⟨lt_of_le_of_ne hcx (Ne.symm hne), by linarith⟩)
        have hyd' : y = d := by
          by_contra hne
          exact hs (hg.exists_of_mem_cut hB hcd hy ⟨by linarith, lt_of_le_of_ne hyd hne⟩)
        linarith
    refine ⟨by linarith, ⟨x₀, hsub x₀ hx₀⟩, fun x hx => by simpa using hshift x hx 1,
      fun x hx => by simpa [sub_eq_add_neg] using hshift x hx (-1), fun x hx y hy hxy => ?_⟩
    obtain ⟨c, d, hcd, h1, h2⟩ := (hB i.succ).exists_gap x
    rcases le_or_gt y d with h | h
    · exact near x hx y hy c d hcd hxy h1 h
    · linarith [near x hx d (hsub d hcd.2.1) c d hcd h2 h1 le_rfl]

/-- A gap after the slide is a segment of a rising polygon or an old gap of an edge kept. -/
theorem isGap_cut_cases (hg : StrandGaps B q strands a b) (hB : ∀ i, IsBreakSet (B i) γ)
    {i : Fin n} {x y : ℝ} (hxy : IsGap (cutBreaks B strands a b i.succ) x y) :
    (∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, ∃ j < 10, x = cutTime a b s j + m * (2 * π) ∧
      y = cutTime a b s (j + 1) + m * (2 * π)) ∨
      (IsGap (B i.succ) x y ∧ ∀ s ∈ strands, s.comp = i → ∀ m : ℤ, x ≠ a s + m * (2 * π)) := by
  have hsub : ∀ z ∈ B i.succ, z ∈ cutBreaks B strands a b i.succ := fun z hz => by
    simp only [cutBreaks, Fin.cases_succ]
    exact Or.inl hz
  obtain ⟨hx, hy, hlt, -⟩ := id hxy
  obtain ⟨c, d, hcd, h1, h2⟩ := (hB i.succ).exists_gap x
  have hyd : y ≤ d := le_of_not_gt fun h => hxy.notMem (hsub d hcd.2.1) h2 h
  by_cases hs : ∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, c = a s + m * (2 * π) ∧
      d = b s + m * (2 * π)
  · obtain ⟨s, hs, rfl, m, rfl, rfl⟩ := hs
    obtain ⟨j, hj, rfl⟩ := hg.exists_cut_eq hB hs (m := m) hx ⟨by linarith, by linarith⟩
    obtain ⟨k, hk, rfl⟩ := hg.exists_cut_eq hB hs (m := m) hy ⟨by linarith, by linarith⟩
    have hd := (hg.isGap s hs).2.2.1
    have hjk : j < k := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with rfl | h
      · exact lt_irrefl _ hlt
      · linarith [hg.cutTime_add_le hs h hj]
    refine Or.inl ⟨s, hs, rfl, m, j, by omega, rfl, ?_⟩
    rcases Nat.succ_le_of_lt hjk |>.eq_or_lt with h | h
    · rw [← h]
    · have hmid : cutTime a b s (j + 1) + m * (2 * π) ∈ cutBreaks B strands a b s.comp.succ := by
        simp only [cutBreaks, Fin.cases_succ]
        exact Or.inr ⟨s, hs, rfl, j + 1, by omega, m, rfl⟩
      exact (hxy.notMem hmid (by linarith [hg.cutTime_add_le hs (Nat.lt_succ_self j) (by omega)])
        (by linarith [hg.cutTime_add_le hs h hk])).elim
  · have hxc : x = c := by
      by_contra hne
      exact hs (hg.exists_of_mem_cut hB hcd hx ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩)
    have hyd' : y = d := by
      by_contra hne
      exact hs (hg.exists_of_mem_cut hB hcd hy ⟨by linarith, lt_of_le_of_ne hyd hne⟩)
    subst hxc hyd'
    refine Or.inr ⟨hcd, fun s hs' hc m e => hs ⟨s, hs', hc, m, e, ?_⟩⟩
    have hsh := (hg.isGap s hs').shift (hB _) m
    rw [hc, ← e] at hsh
    exact hcd.eq_of_left hsh

/-- A segment of the gap of a strand is a gap after the slide. -/
theorem isGap_cutTime (hg : StrandGaps B q strands a b) (hB : ∀ i, IsBreakSet (B i) γ)
    {s : Strand n} (hs : s ∈ strands) {j : ℕ} (hj : j < 10) :
    IsGap (cutBreaks B strands a b s.comp.succ) (cutTime a b s j) (cutTime a b s (j + 1)) := by
  have hmem : ∀ k ≤ 10, cutTime a b s k ∈ cutBreaks B strands a b s.comp.succ := fun k hk => by
    simp only [cutBreaks, Fin.cases_succ]
    exact Or.inr ⟨s, hs, rfl, k, hk, 0, by simp⟩
  have hd := (hg.isGap s hs).2.2.1
  refine ⟨hmem j hj.le, hmem _ hj, by linarith [hg.cutTime_add_le hs (Nat.lt_succ_self j) hj], ?_⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨hxI, hxB⟩ := hx
  obtain ⟨k, hk, e⟩ := hg.exists_cut_eq hB hs (m := 0) hxB (by
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨by linarith [hxI.1, (hg.cutTime_mem hs j).1],
      by linarith [hxI.2, (hg.cutTime_mem hs (j + 1)).2]⟩)
  simp only [Int.cast_zero, zero_mul, add_zero] at e
  rw [e] at hxI
  rcases lt_trichotomy k (j + 1) with h | h | h
  · rcases (Nat.lt_succ_iff.1 h).eq_or_lt with h' | h'
    · rw [h'] at hxI
      exact lt_irrefl _ hxI.1
    · linarith [hg.cutTime_add_le hs h' hj.le, hxI.1]
  · rw [h] at hxI
    exact lt_irrefl _ hxI.2
  · linarith [hg.cutTime_add_le hs h hk, hxI.2]

end StrandGaps

/-- The edges that replace an edge when each strand gives way to a list of vertices. -/
def replaceEdges (V : Strand n → List IntPoint) (strands : List (Strand n)) (i : Fin n)
    (e : IntPoint × IntPoint) : List (IntPoint × IntPoint) :=
  match strands.find? fun s => decide (s.comp = i ∧ s.edge = e) with
  | some s => (V s).zip (V s).tail
  | none => [e]

/-- `u'` is `u` with each strand replaced by the path through its list of vertices. -/
structure IsReplaced (V : Strand n → List IntPoint) (u u' : Fin (n + 1) → List IntPoint)
    (strands : List (Strand n)) : Prop where
  /-- The first component does not move. -/
  alpha : u' 0 = u 0
  /-- The new edges replace the strands. -/
  mem_new : ∀ i : Fin n, ∀ e ∈ intEdges (u i.succ), ∀ f ∈ replaceEdges V strands i e,
    f ∈ intEdges (u' i.succ)
  /-- There are no further edges. -/
  mem_old : ∀ i : Fin n, ∀ f ∈ intEdges (u' i.succ), ∃ e ∈ intEdges (u i.succ),
    f ∈ replaceEdges V strands i e

instance (V : Strand n → List IntPoint) (u u' : Fin (n + 1) → List IntPoint)
    (strands : List (Strand n)) : Decidable (IsReplaced V u u' strands) :=
  decidable_of_iff (u' 0 = u 0 ∧
      (∀ i : Fin n, ∀ e ∈ intEdges (u i.succ), ∀ f ∈ replaceEdges V strands i e,
        f ∈ intEdges (u' i.succ)) ∧
      ∀ i : Fin n, ∀ f ∈ intEdges (u' i.succ), ∃ e ∈ intEdges (u i.succ),
        f ∈ replaceEdges V strands i e)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **The paths around a polygon with replaced strands.**  The arcs are the new segments at the
shares of the times of the new vertices. -/
theorem IsReplaced.realises_substitute {u u' : Fin (n + 1) → List IntPoint}
    {strands : List (Strand n)} {V : Strand n → List IntPoint} (h : IsReplaced V u u' strands)
    (hu : IsNormal u strands) (hlen : ∀ s ∈ strands, (V s).length = 11) {F : Strand n → ℝ → R3}
    (hFA : StrandArcs strands F)
    (hturn : ∀ s ∈ strands, ∀ j < 10, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      F s (if s.up then 2 * ((1 - v) * cutFrac j + v * cutFrac (j + 1)) - 1
          else 1 - 2 * ((1 - v) * cutFrac j + v * cutFrac (j + 1))) =
        (1 - v) • intPoint ((V s).getD j (0, 0, 0)) +
          v • intPoint ((V s).getD (j + 1) (0, 0, 0)))
    {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}
    (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hinj : ∀ i j s t,
      substitute q strands a b F (q 0) i s = substitute q strands a b F (q 0) j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    Realises (realLink u') (cutBreaks B strands a b) (γ / 32)
      (substitute q strands a b F (q 0)) := by
  set q' := substitute q strands a b F (q 0) with hq'
  have hu0 : realLink u' 0 = realLink u 0 := by simp [realLink, h.alpha]
  have hγ := hq.pos 0
  have hkeep : ∀ (i : Fin n) t, t ∈ B i.succ → q' i.succ t = q i.succ t := fun i t ht =>
    hg.substitute_of_notMem hq hFA fun s hs hc m hm => by
      have hs' := (hg.isGap s hs).shift (hq.breaks _) m
      rw [hc] at hs'
      exact hs'.notMem ht (by linarith [hm.1]) (by linarith [hm.2])
  -- the segments of the rising polygons
  have hseg : ∀ s ∈ strands, ∀ j < 10, ∀ (m : ℤ), ∀ v ∈ Set.Icc (0 : ℝ) 1,
      q' s.comp.succ ((1 - v) * cutTime a b s j + v * cutTime a b s (j + 1) + m * (2 * π)) =
        (1 - v) • intPoint ((V s).getD j (0, 0, 0)) +
          v • intPoint ((V s).getD (j + 1) (0, 0, 0)) := by
    intro s hs j hj m v hv
    rw [hq', hg.substitute_of_mem hq hFA hs m, ← hturn s hs j hj v hv]
    · simp only [add_sub_cancel_right]
      have hd : b s - a s ≠ 0 := (sub_pos.2 (hg.isGap s hs).2.2.1).ne'
      have e : ((1 - v) * cutTime a b s j + v * cutTime a b s (j + 1) - a s) / (b s - a s) =
          (1 - v) * cutFrac j + v * cutFrac (j + 1) := by
        rw [div_eq_iff hd]
        simp only [cutTime]
        ring
      simp only [strandLevel, e]
    · rw [add_sub_cancel_right]
      exact (convex_Icc (a s) (b s)) (hg.cutTime_mem hs j) (hg.cutTime_mem hs (j + 1))
        (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
  have hends : ∀ s ∈ strands, ∀ j < 10, ∀ m : ℤ,
      q' s.comp.succ (cutTime a b s j + m * (2 * π)) = intPoint ((V s).getD j (0, 0, 0)) ∧
      q' s.comp.succ (cutTime a b s (j + 1) + m * (2 * π)) =
        intPoint ((V s).getD (j + 1) (0, 0, 0)) := fun s hs j hj m => by
    have e0 := hseg s hs j hj m 0 ⟨le_rfl, zero_le_one⟩
    have e1 := hseg s hs j hj m 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, sub_self, zero_add]
      at e0 e1
    exact ⟨e0, e1⟩
  -- kept edges are not edges of strands
  have hnot : ∀ (i : Fin n) x y e, IsGap (B i.succ) x y →
      (∀ s ∈ strands, s.comp = i → ∀ m : ℤ, x ≠ a s + m * (2 * π)) →
      q i.succ x = intPoint e →
      ∀ s ∈ strands, s.comp = i → s.edge.1 ≠ e := fun i x y e hxy hno he s hs hc hse => by
    subst hc
    have e2 : q s.comp.succ x = q s.comp.succ (a s) := by
      rw [he, ← hse, hg.apply_eq s hs _ ⟨le_rfl, (hg.isGap s hs).2.2.1.le⟩, (intPoint_edge s).1]
      simp [strandLevel]
    obtain ⟨m, hm⟩ := hq.inj_breaks _ x (a s) hxy.1 (hg.isGap s hs).1 e2
    exact hno s hs rfl m (by linarith)
  have hslid : ∀ (i : Fin n) (e : IntPoint × IntPoint),
      (∀ s ∈ strands, s.comp = i → s.edge.1 ≠ e.1) → replaceEdges V strands i e = [e] :=
    fun i e he => by
    rw [replaceEdges, List.find?_eq_none.2 fun s hs => by
      simp only [decide_eq_true_eq, not_and]
      exact fun hc hse => he s hs hc (by rw [hse])]
  have hslidS : ∀ s ∈ strands, replaceEdges V strands s.comp s.edge =
      (V s).zip (V s).tail := by
    intro s hs
    rw [replaceEdges]
    cases hf : strands.find? fun s' => decide (s'.comp = s.comp ∧ s'.edge = s.edge) with
    | none => exact absurd (List.find?_eq_none.1 hf s hs) (by simp)
    | some s' =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      rw [Strand.eq_of_edge_eq this.1 this.2]
  have hmem : ∀ i x y, IsGap (cutBreaks B strands a b i) x y →
      (q' i x, q' i y) ∈ edgeList (realLink u' i) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, q' i ((1 - v) * x + v * y) = (1 - v) • q' i x + v • q' i y := by
    intro i x y hxy
    have aff : ∀ (j : Fin (n + 1)) x y, IsGap (B j) x y → ∀ v ∈ Set.Icc (0 : ℝ) 1,
        q j ((1 - v) * x + v * y) = (1 - v) • q j x + v • q j y := fun j x y hg' v hv => by
      have hd : 0 < y - x := sub_pos.2 hg'.2.2.1
      rw [hq.apply_of_gap hg' (by nlinarith [hv.1]) (by nlinarith [hv.2]),
        show ((1 - v) * x + v * y - x) / (y - x) = v by field_simp; ring]
      module
    induction i using Fin.cases with
    | zero =>
      simp only [hq', StrandGaps.substitute_zero, hu0]
      exact ⟨hq.mem_edge 0 x y hxy, aff 0 x y hxy⟩
    | succ i =>
      rcases hg.isGap_cut_cases hq.breaks hxy with
        ⟨s, hs, rfl, m, j, hj, rfl, rfl⟩ | ⟨hgap, hno⟩
      · obtain ⟨e0, e1⟩ := hends s hs j hj m
        refine ⟨?_, fun v hv => ?_⟩
        · rw [e0, e1, realLink, edgeList_map_intPoint]
          exact List.mem_map.2 ⟨_, h.mem_new s.comp s.edge (hu.strand_mem s hs).2 _
            (by rw [hslidS s hs]; exact (mem_zip_tail (hlen s hs)).2 ⟨j, hj, rfl⟩), rfl⟩
        · rw [e0, e1, ← hseg s hs j hj m v hv]
          congr 1
          ring
      · have hx := hkeep i x hgap.1
        have hy := hkeep i y hgap.2.1
        refine ⟨?_, fun v hv => ?_⟩
        · have hm := hq.mem_edge i.succ x y hgap
          rw [realLink, edgeList_map_intPoint, List.mem_map] at hm
          obtain ⟨e, he, hee⟩ := hm
          obtain ⟨ee1, ee2⟩ := Prod.mk.inj hee
          rw [hx, hy, realLink, edgeList_map_intPoint]
          refine List.mem_map.2 ⟨e, h.mem_new i e he e ?_, hee⟩
          rw [hslid i e (hnot i x y e.1 hgap hno ee1.symm)]
          exact List.mem_singleton_self e
        · rw [hx, hy, ← aff _ x y hgap v hv]
          refine hg.substitute_of_notMem hq hFA fun s hs hc m hm => ?_
          have hs' := (hg.isGap s hs).shift (hq.breaks _) m
          rw [hc] at hs'
          have hIcc : (1 - v) * x + v * y ∈ Set.Icc x y := (convex_Icc x y)
            (Set.left_mem_Icc.2 hgap.2.2.1.le) (Set.right_mem_Icc.2 hgap.2.2.1.le)
            (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
          rcases hgap.eq_or_eq hs' hIcc ⟨by linarith [hm.1], by linarith [hm.2]⟩ with
            ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
          · exact hno s hs hc m e
          · linarith [hm.1]
          · linarith [hm.2]
  have hbk := hg.isBreakSet_cut hq.breaks
  refine ⟨by linarith [hq.lt_pi], hbk, fun i => ⟨(hbk i).gap, fun c d hcd hfree t ht => ?_⟩,
    fun i => StrandGaps.periodic_substitute hq (hq.periodic 0) i, fun i e he => ?_,
    fun i x y hxy => (hmem i x y hxy).1, fun i x y _ _ e => (hinj i i x y e).2⟩
  · -- a free interval lies in one gap
    obtain ⟨x, y, hxy, hxc, hdy⟩ := (hbk i).exists_gap_of_inter_eq_empty hfree
    have hd : 0 < y - x := sub_pos.2 hxy.2.2.1
    have val : ∀ r ∈ Set.Icc c d,
        q' i r = q' i x + ((r - x) / (y - x)) • (q' i y - q' i x) := fun r hr => by
      have hv : (r - x) / (y - x) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩
      conv_lhs => rw [show r = (1 - (r - x) / (y - x)) * x + (r - x) / (y - x) * y by
        field_simp; ring]
      rw [(hmem i x y hxy).2 _ hv]
      module
    have e : (t - x) / (y - x) =
        (c - x) / (y - x) + (t - c) / (d - c) * ((d - x) / (y - x) - (c - x) / (y - x)) := by
      field_simp [sub_ne_zero.2 hcd.ne', hd.ne']
      ring
    rw [val t ht, val c (Set.left_mem_Icc.2 hcd.le), val d (Set.right_mem_Icc.2 hcd.le), e]
    module
  · induction i using Fin.cases with
    | zero =>
      rw [hu0] at he
      exact hq.edge_mem 0 e he
    | succ i =>
      rw [realLink, edgeList_map_intPoint, List.mem_map] at he
      obtain ⟨f, hf, rfl⟩ := he
      obtain ⟨e, he, hfe⟩ := h.mem_old i f hf
      by_cases hS : ∃ s ∈ strands, s.comp = i ∧ s.edge = e
      · obtain ⟨s, hs, rfl, rfl⟩ := hS
        rw [hslidS s hs, mem_zip_tail (hlen s hs)] at hfe
        obtain ⟨j, hj, rfl⟩ := hfe
        obtain ⟨e0, e1⟩ := hends s hs j hj 0
        simp only [Int.cast_zero, zero_mul, add_zero] at e0 e1
        exact ⟨_, _, hg.isGap_cutTime hq.breaks hs hj, e0, e1⟩
      · obtain ⟨x, y, hxy, hqx, hqy⟩ := hq.edge_mem i.succ (intPoint e.1, intPoint e.2) (by
          rw [realLink, edgeList_map_intPoint]
          exact List.mem_map_of_mem he)
        have hfe' : f = e := by
          rw [replaceEdges, List.find?_eq_none.2 fun s hs => by
            simp only [decide_eq_true_eq]
            exact fun hcs => hS ⟨s, hs, hcs.1, hcs.2⟩] at hfe
          exact List.mem_singleton.1 hfe
        subst hfe'
        refine ⟨x, y, ?_, (hkeep i x hxy.1).trans hqx, (hkeep i y hxy.2.1).trans hqy⟩
        refine ⟨?_, ?_, hxy.2.2.1, Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_⟩
        · simp only [cutBreaks, Fin.cases_succ]
          exact Or.inl hxy.1
        · simp only [cutBreaks, Fin.cases_succ]
          exact Or.inl hxy.2.1
        obtain ⟨hzI, hzB⟩ := hz
        obtain ⟨s, hs, rfl, m, hx', hy'⟩ := hg.exists_of_mem_cut hq.breaks hxy hzB hzI
        simp only at hqx hqy
        refine hS ⟨s, hs, rfl, Prod.ext (intPoint_injective ?_) (intPoint_injective ?_)⟩
        · rw [← hqx, hx', (hq.periodic _).int_mul m (a s),
            hg.apply_eq s hs _ ⟨le_rfl, (hg.isGap s hs).2.2.1.le⟩, (intPoint_edge s).1]
          simp [strandLevel]
        · rw [← hqy, hy', (hq.periodic _).int_mul m (b s),
            hg.apply_eq s hs _ ⟨(hg.isGap s hs).2.2.1.le, le_rfl⟩, (intPoint_edge s).2]
          have hd : b s - a s ≠ 0 := (sub_pos.2 (hg.isGap s hs).2.2.1).ne'
          simp [strandLevel, hd]
          norm_num

/-- **The paths around the slid polygon.** -/
theorem IsSlide.realises_substitute {u u' : Fin (n + 1) → List IntPoint}
    {strands : List (Strand n)} {ccw : Bool} (h : IsSlide u u' strands ccw)
    {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}
    (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hinj : ∀ i j s t,
      substitute q strands a b (fun s σ => handR3 ccw (s.polyArc σ)) (q 0) i s =
        substitute q strands a b (fun s σ => handR3 ccw (s.polyArc σ)) (q 0) j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    Realises (realLink u') (cutBreaks B strands a b) (γ / 32)
      (substitute q strands a b (fun s σ => handR3 ccw (s.polyArc σ)) (q 0)) :=
  IsReplaced.realises_substitute (V := fun s => s.orient (s.helix ccw))
    ⟨h.alpha.trans h.normal.alpha.symm, h.mem_new, h.mem_old⟩ h.normal
    (fun s _ => length_orient_helix ccw s) (h.normal.strandArcs_poly.hand ccw)
    (fun s _ _ hj _ hv => turn_segment ccw s hj hv) hg hq hinj

end Kirby.DualHandles

end
