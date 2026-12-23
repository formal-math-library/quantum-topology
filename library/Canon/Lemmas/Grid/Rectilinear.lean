/-
Links in rectilinear position for arbitrary positions of the vertical and horizontal lines, and
the grid diagrams presenting them.
-/
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.Retiming

/-!
# Links in rectilinear position

A closed curve in `ℝ³` is in *rectilinear position* along a component of a planar grid diagram,
drawn with its columns at the real positions `α` and its rows at the real positions `β`, if it
passes through the decorations of the component in the order in which the link of the diagram
does, if between an `X` and the `O` of the same column it stays above the plane and nearer to the
vertical line of its column than to that of any other column, its second coordinate moving
monotonically, and if between an `O` and the `X` of the same row it stays below the plane and
nearer to the horizontal line of its row than to that of any other row, its first coordinate
moving monotonically.  For the standard positions `j + 1 / 2` this is the notion of a curve near
grid position of `Canon.Lemmas.Grid.NearGrid`.

Rectilinear position is a convex condition, jointly in the curve and in the positions, as long as
the order of the positions is kept.  Hence a link in rectilinear position for increasing positions
is isotopic to the standard link of the diagram, by the segment between them.  The last section
starts from the picture alone: a link that runs alternately above vertical lines and below
horizontal lines at pairwise different positions, through corners met at arbitrary times, is
isotopic to a link in grid position for the grid diagram given by the order of the positions.

## Main definitions and results

* `Grid.Diagram.IsRectCurve`: the curves in rectilinear position.
* `Grid.Diagram.injective_of_isRectCurve`: they are embedded and pairwise disjoint.
* `Grid.Diagram.IsRectCurve.convex`: convex combinations stay in rectilinear position.
* `Grid.Diagram.isotopic_gridLink_of_isRectCurve`: a link in rectilinear position is isotopic to
  the standard link of the diagram.
* `Grid.Diagram.exists_diagram_of_positions`: the grid diagram of a family of vertical and
  horizontal lines.
* `Grid.Diagram.exists_isGridLink_isotopic_of_rectilinear`: a link in rectilinear position is
  isotopic to a link in grid position.
-/

open scoped Manifold ContDiff

namespace Grid

/-! ### Convex combinations -/

/-- A real number `x` is closer to `u` than to `v` exactly when it lies on the side of `u` of
the midpoint of `u` and `v`. -/
theorem abs_sub_lt_abs_sub_iff {x u v : ℝ} :
    |x - u| < |x - v| ↔ 0 < (v - u) * (v + u - 2 * x) := by
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

/-- The product of convex combinations of two pairs of numbers with positive products is
positive, if the first numbers of the two pairs have the same sign. -/
theorem convexCombo_mul_pos {a A A' B B' : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hAA' : 0 < A ↔ 0 < A') (h : 0 < A * B) (h' : 0 < A' * B') :
    0 < ((1 - a) * A + a * A') * ((1 - a) * B + a * B') := by
  by_cases hA : 0 < A
  · have hB := (pos_iff_pos_of_mul_pos h).1 hA
    have hA' := hAA'.1 hA
    have hB' := (pos_iff_pos_of_mul_pos h').1 hA'
    exact mul_pos (Diagram.convexCombo_pos ha0 ha1 hA hA') (Diagram.convexCombo_pos ha0 ha1 hB hB')
  · have hA0 : A < 0 := lt_of_le_of_ne (not_lt.1 hA) fun h0 => by simp [h0] at h
    have hB : B < 0 := by nlinarith
    have hA' : A' < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h0 => hA (hAA'.2 h0)) fun h0 => by simp [h0] at h'
    have hB' : B' < 0 := by nlinarith
    have e1 := Diagram.convexCombo_pos ha0 ha1 (neg_pos.2 hA0) (neg_pos.2 hA')
    have e2 := Diagram.convexCombo_pos ha0 ha1 (neg_pos.2 hB) (neg_pos.2 hB')
    have e3 := mul_pos e1 e2
    linarith

namespace Diagram

variable {n l : ℕ} {G : Diagram n}

/-! ### Curves in rectilinear position -/

/-- The conditions on the parts number `2q` and `2q + 1` of a curve in rectilinear position
along the component of the column `i` (see `Grid.Diagram.IsRectCurve`), writing `j` for the
`q`-th column after `i` along the link: the curve is at the points `(α j, β (X j), 0)` and
`(α j, β (O j), 0)` at the beginning and at the end of the part number `2q`; in the interior of
that part it is above the plane, its first coordinate is closer to `α j` than to the position of
any other column, and its second coordinate moves with nonzero velocity from the side of the `X`
to the side of the `O`; in the interior of the part number `2q + 1` it is below the plane, its
second coordinate is closer to `β (O j)` than to the position of any other row, and its first
coordinate moves with nonzero velocity from the side of column `j` to the side of the next
column. -/
def IsRectCurveAt (G : Diagram n) (α β : Fin n → ℝ) (i : Fin n)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) : Prop :=
  (c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 0 = α ((G.next ^ q) i) ∧
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 1 = β (G.X ((G.next ^ q) i)) ∧
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0) ∧
  (c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 0 = α ((G.next ^ q) i) ∧
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 1 =
      β (G.O ((G.next ^ q) i)) ∧
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0) ∧
  (∀ s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
    (∀ j, j ≠ (G.next ^ q) i → |c s 0 - α ((G.next ^ q) i)| < |c s 0 - α j|) ∧
      0 < (β (G.O ((G.next ^ q) i)) - β (G.X ((G.next ^ q) i))) * deriv (fun t => c t 1) s ∧
      0 < c s 2) ∧
  (∀ s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
    (∀ j, j ≠ G.O ((G.next ^ q) i) → |c s 1 - β (G.O ((G.next ^ q) i))| < |c s 1 - β j|) ∧
      0 < (α ((G.next ^ (q + 1)) i) - α ((G.next ^ q) i)) * deriv (fun t => c t 0) s ∧
      c s 2 < 0)

/-- The closed curve `c` in `ℝ³` is in rectilinear position along the component of the column
`i` of the grid diagram `G`, drawn with its columns at the positions `α` and its rows at the
positions `β`.  With `p` the number of columns of the component, the parameter interval of
length `2π` is cut into `2p` parts of length `π / p`, and the conditions of
`Grid.Diagram.IsRectCurveAt` hold on the parts number `2q` and `2q + 1`, for every integer `q`:
the curve passes through the decorations of the component in the order `X`, `O`, `X`, `O`, …, it
runs above the plane and nearer to its column than to any other column from an `X` to the `O` of
the same column, and below the plane and nearer to its row than to any other row from an `O` to
the `X` of the same row.  For the positions `j + 1 / 2` these are the curves near grid position
of `Grid.Diagram.IsNearGridCurve`. -/
def IsRectCurve (G : Diagram n) (α β : Fin n → ℝ) (i : Fin n)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ q : ℤ, G.IsRectCurveAt α β i c q

variable {α β α' β' : Fin n → ℝ} {i : Fin n} {c c' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A curve near grid position is in rectilinear position for the columns and rows at their
standard positions. -/
theorem IsNearGridCurve.isRectCurve (h : G.IsNearGridCurve i c) :
    G.IsRectCurve (fun j => (j : ℕ) + 1 / 2) (fun j => (j : ℕ) + 1 / 2) i c := by
  have key : ∀ (x : ℝ) (j₀ j : Fin n), j ≠ j₀ → |x - ((j₀ : ℕ) + 1 / 2)| < 1 / 2 →
      |x - ((j₀ : ℕ) + 1 / 2)| < |x - ((j : ℕ) + 1 / 2)| := by
    intro x j₀ j hj hx
    refine lt_of_lt_of_le hx ?_
    rw [abs_lt] at hx
    rw [le_abs]
    rcases Nat.lt_or_gt_of_ne (fun h0 => hj (Fin.ext h0)) with h1 | h1
    · left
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ (j₀ : ℕ) := by exact_mod_cast h1
      linarith [hx.1]
    · right
      have h2 : ((j₀ : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h1
      linarith [hx.2]
  intro q
  refine ⟨(h q).1, (h q).2.1, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (h q).2.2.1 s hs
    exact ⟨fun j hj => key _ _ j hj h1, by simpa only [add_sub_add_right_eq_sub] using h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (h q).2.2.2 s hs
    exact ⟨fun j hj => key _ _ j hj h1, by simpa only [add_sub_add_right_eq_sub] using h2, h3⟩

namespace IsRectCurve

/-- A point of positive height of a curve in rectilinear position lies in the interior of a part
of even number. -/
theorem exists_of_pos (h : G.IsRectCurve α β i c) {s : ℝ} (hs : 0 < c s 2) :
    ∃ q : ℤ, s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G i) s
  · rw [(h q).1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact ⟨q, hq⟩
  · rw [(h q).2.1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (not_lt.2 ((h q).2.2.2 s hq).2.2.le)

/-- A point of negative height of a curve in rectilinear position lies in the interior of a part
of odd number. -/
theorem exists_of_neg (h : G.IsRectCurve α β i c) {s : ℝ} (hs : c s 2 < 0) :
    ∃ q : ℤ, s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)) := by
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G i) s
  · rw [(h q).1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (not_lt.2 ((h q).2.2.1 s hq).2.2.le)
  · rw [(h q).2.1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact ⟨q, hq⟩

/-- A point of height zero of a curve in rectilinear position is a corner: its parameter is a
multiple of the length of a part. -/
theorem exists_of_eq_zero (h : G.IsRectCurve α β i c) {s : ℝ} (hs : c s 2 = 0) :
    ∃ q : ℤ, s = 2 * q * (Real.pi / Function.minimalPeriod G.next i) ∨
      s = (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i) := by
  obtain ⟨q, hq | hq | hq | hq⟩ := exists_part (partLength_pos G i) s
  · exact ⟨q, Or.inl hq⟩
  · exact absurd hs ((h q).2.2.1 s hq).2.2.ne'
  · exact ⟨q, Or.inr hq⟩
  · exact absurd hs ((h q).2.2.2 s hq).2.2.ne

end IsRectCurve

variable {start : Fin l → Fin n} {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Curves in rectilinear position are embedded.**  Continuous `2π`-periodic curves in
rectilinear position for a grid diagram drawn with its columns and its rows at pairwise
different positions, through columns on different components, take the same value at two
parameters only if these lie on the same curve and differ by a multiple of `2π`. -/
theorem injective_of_isRectCurve (hα : Function.Injective α) (hβ : Function.Injective β)
    (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsRectCurve α β (start k) (γ k)) (hc : ∀ k, Continuous (γ k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) {k k' : Fin l} {s s' : ℝ}
    (hss : γ k s = γ k' s') : k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi) := by
  have hx : γ k s 0 = γ k' s' 0 := by rw [hss]
  have hy : γ k s 1 = γ k' s' 1 := by rw [hss]
  have hz : γ k s 2 = γ k' s' 2 := by rw [hss]
  rcases lt_trichotomy (γ k s 2) 0 with hneg | hzero | hpos
  · -- both points lie below horizontal segments
    obtain ⟨q, hq⟩ := (h k).exists_of_neg hneg
    obtain ⟨q', hq'⟩ := (h k').exists_of_neg (hz ▸ hneg)
    have h1 := ((h k q).2.2.2 s hq).1
    have h2 := ((h k' q').2.2.2 s' hq').1
    have h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
      apply G.O.injective
      by_contra hne
      have e1 := h1 _ (Ne.symm hne)
      have e2 := h2 _ hne
      rw [hy] at e1
      exact lt_irrefl _ (e1.trans e2)
    obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart h3
    refine ⟨rfl, j, ?_⟩
    have h8 := two_mul_sub_mul_partLength G (start k) hj
    set e := Real.pi / (Function.minimalPeriod G.next (start k) : ℝ) with hedef
    have h5 : γ k (s' + j * (2 * Real.pi)) = γ k s' := (hper k).int_mul j s'
    have h6 : Set.InjOn (fun t => γ k t 0) (Set.Icc ((2 * q + 1) * e) ((2 * q + 2) * e)) :=
      injOn_of_mul_deriv_pos (continuous_coord (hc k) 0).continuousOn
        (fun t ht => ((h k q).2.2.2 t ht).2.1)
    have h7 : s' + j * (2 * Real.pi) ∈ Set.Ioo ((2 * q + 1) * e) ((2 * q + 2) * e) := by
      rw [← h8]
      constructor
      · have := hq'.1; linarith
      · have := hq'.2; linarith
    have h9 : s = s' + j * (2 * Real.pi) :=
      h6 (Set.Ioo_subset_Icc_self hq) (Set.Ioo_subset_Icc_self h7)
        (by show γ k s 0 = γ k (s' + j * (2 * Real.pi)) 0; rw [h5, hss])
    linarith
  · -- both points are corners
    obtain ⟨q, hq⟩ := (h k).exists_of_eq_zero hzero
    obtain ⟨q', hq'⟩ := (h k').exists_of_eq_zero (hz ▸ hzero)
    have key : ∀ (a a' : ℤ), γ k s 0 = α ((G.next ^ a) (start k)) →
        γ k' s' 0 = α ((G.next ^ a') (start k')) →
        (G.next ^ a) (start k) = (G.next ^ a') (start k') := by
      intro a a' h1 h2
      apply hα
      rw [← h1, ← h2, hx]
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart (key q q' (h k q).1.1 (h k' q').1.1)
      refine ⟨rfl, j, ?_⟩
      have h8 := two_mul_sub_mul_partLength G (start k) hj
      linarith
    · exfalso
      have h3 := key q q' (h k q).1.1 (h k' q').2.1.1
      have h1 := (h k q).1.2.1
      have h2 := (h k' q').2.1.2.1
      rw [h3, hy, h2] at h1
      exact G.O_ne_X _ (hβ h1)
    · exfalso
      have h3 := key q q' (h k q).2.1.1 (h k' q').1.1
      have h1 := (h k q).2.1.2.1
      have h2 := (h k' q').1.2.1
      rw [h3, hy, h2] at h1
      exact G.O_ne_X _ (hβ h1.symm)
    · obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart (key q q' (h k q).2.1.1 (h k' q').2.1.1)
      refine ⟨rfl, j, ?_⟩
      have h8 := two_mul_sub_mul_partLength G (start k) hj
      linarith
  · -- both points lie above vertical segments
    obtain ⟨q, hq⟩ := (h k).exists_of_pos hpos
    obtain ⟨q', hq'⟩ := (h k').exists_of_pos (hz ▸ hpos)
    have h1 := ((h k q).2.2.1 s hq).1
    have h2 := ((h k' q').2.2.1 s' hq').1
    have h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
      by_contra hne
      have e1 := h1 _ (Ne.symm hne)
      have e2 := h2 _ hne
      rw [hx] at e1
      exact lt_irrefl _ (e1.trans e2)
    obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart h3
    refine ⟨rfl, j, ?_⟩
    have h8 := two_mul_sub_mul_partLength G (start k) hj
    set e := Real.pi / (Function.minimalPeriod G.next (start k) : ℝ) with hedef
    have h5 : γ k (s' + j * (2 * Real.pi)) = γ k s' := (hper k).int_mul j s'
    have h6 : Set.InjOn (fun t => γ k t 1) (Set.Icc (2 * q * e) ((2 * q + 1) * e)) :=
      injOn_of_mul_deriv_pos (continuous_coord (hc k) 1).continuousOn
        (fun t ht => ((h k q).2.2.1 t ht).2.1)
    have h7 : s' + j * (2 * Real.pi) ∈ Set.Ioo (2 * q * e) ((2 * q + 1) * e) := by
      rw [← h8]
      constructor
      · have := hq'.1; linarith
      · have := hq'.2; linarith
    have h9 : s = s' + j * (2 * Real.pi) :=
      h6 (Set.Ioo_subset_Icc_self hq) (Set.Ioo_subset_Icc_self h7)
        (by show γ k s 1 = γ k (s' + j * (2 * Real.pi)) 1; rw [h5, hss])
    linarith

namespace IsRectCurve

/-- **Rectilinear position is a convex condition.**  A convex combination of two curves in
rectilinear position along the same component of a grid diagram, drawn with its columns and its
rows at two families of positions in the same order, is in rectilinear position for the diagram
drawn with its columns and rows at the convex combinations of the positions. -/
theorem convex (hα : ∀ j j', α j < α j' ↔ α' j < α' j') (hβ : ∀ j j', β j < β j' ↔ β' j < β' j')
    (h : G.IsRectCurve α β i c) (h' : G.IsRectCurve α' β' i c') {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    G.IsRectCurve (fun j => (1 - a) * α j + a * α' j) (fun j => (1 - a) * β j + a * β' j) i
      fun s => (1 - a) • c s + a • c' s := by
  refine fun q => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.1, (h' q).1.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.2.1, (h' q).1.2.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.2.2, (h' q).1.2.2]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).2.1.1, (h' q).2.1.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).2.1.2.1, (h' q).2.1.2.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).2.1.2.2, (h' q).2.1.2.2]
    ring
  · intro s hs
    obtain ⟨h1x, h1, h1z⟩ := (h q).2.2.1 s hs
    obtain ⟨h2x, h2, h2z⟩ := (h' q).2.2.1 s hs
    have d1 : DifferentiableAt ℝ (fun t => c t 1) s :=
      differentiableAt_of_deriv_ne_zero fun h0 => by rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
    have d2 : DifferentiableAt ℝ (fun t => c' t 1) s :=
      differentiableAt_of_deriv_ne_zero fun h0 => by rw [h0, mul_zero] at h2; exact lt_irrefl _ h2
    have h3 : deriv (fun t => ((1 - a) • c t + a • c' t) 1) s =
        (1 - a) * deriv (fun t => c t 1) s + a * deriv (fun t => c' t 1) s :=
      ((d1.hasDerivAt.const_mul (1 - a)).add (d2.hasDerivAt.const_mul a)).deriv
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have e1 := h1x j hj
      have e2 := h2x j hj
      rw [abs_sub_lt_abs_sub_iff] at e1 e2 ⊢
      have e3 := convexCombo_mul_pos ha0 ha1 (sub_pos.trans ((hα _ _).trans sub_pos.symm)) e1 e2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · rw [h3]
      have e3 := convexCombo_mul_pos ha0 ha1 (sub_pos.trans ((hβ _ _).trans sub_pos.symm)) h1 h2
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact convexCombo_pos ha0 ha1 h1z h2z
  · intro s hs
    obtain ⟨h1y, h1, h1z⟩ := (h q).2.2.2 s hs
    obtain ⟨h2y, h2, h2z⟩ := (h' q).2.2.2 s hs
    have d1 : DifferentiableAt ℝ (fun t => c t 0) s :=
      differentiableAt_of_deriv_ne_zero fun h0 => by rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
    have d2 : DifferentiableAt ℝ (fun t => c' t 0) s :=
      differentiableAt_of_deriv_ne_zero fun h0 => by rw [h0, mul_zero] at h2; exact lt_irrefl _ h2
    have h3 : deriv (fun t => ((1 - a) • c t + a • c' t) 0) s =
        (1 - a) * deriv (fun t => c t 0) s + a * deriv (fun t => c' t 0) s :=
      ((d1.hasDerivAt.const_mul (1 - a)).add (d2.hasDerivAt.const_mul a)).deriv
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have e1 := h1y j hj
      have e2 := h2y j hj
      rw [abs_sub_lt_abs_sub_iff] at e1 e2 ⊢
      have e3 := convexCombo_mul_pos ha0 ha1 (sub_pos.trans ((hβ _ _).trans sub_pos.symm)) e1 e2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · rw [h3]
      have e3 := convexCombo_mul_pos ha0 ha1 (sub_pos.trans ((hα _ _).trans sub_pos.symm)) h1 h2
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h4 := convexCombo_pos ha0 ha1 (neg_pos.2 h1z) (neg_pos.2 h2z)
      linarith

/-- The height of a curve in rectilinear position does not decrease through an `X`, where the
curve leaves the part below the plane for the part above it. -/
theorem deriv_two_even_nonneg (h : G.IsRectCurve α β i c) (q : ℤ)
    (hd : DifferentiableAt ℝ c (2 * q * (Real.pi / Function.minimalPeriod G.next i))) :
    0 ≤ deriv (fun t => c t 2) (2 * q * (Real.pi / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  exact deriv_nonneg_of_pos_right
    (b := (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) (by nlinarith)
    (differentiableAt_coord hd 2) (h q).1.2.2 (fun t ht => ((h q).2.2.1 t ht).2.2)

/-- The height of a curve in rectilinear position does not increase through an `O`, where the
curve leaves the part above the plane for the part below it. -/
theorem deriv_two_odd_nonpos (h : G.IsRectCurve α β i c) (q : ℤ)
    (hd : DifferentiableAt ℝ c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) :
    deriv (fun t => c t 2) ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) ≤ 0 := by
  have he := partLength_pos G i
  exact deriv_nonpos_of_pos_left
    (a := 2 * q * (Real.pi / Function.minimalPeriod G.next i)) (by nlinarith)
    (differentiableAt_coord hd 2) (h q).2.1.2.2 (fun t ht => ((h q).2.2.1 t ht).2.2)

end IsRectCurve

/-- **Links in rectilinear position are isotopic.**  Two links whose components are in
rectilinear position along different components of a grid diagram, through the same columns, for
two increasing families of positions of the columns and of the rows, are isotopic as soon as the
heights of the components of the second link have nonzero derivative at the corners: the segment
between them consists of links in rectilinear position. -/
theorem isotopic_of_isRectCurve
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hα : StrictMono α) (hβ : StrictMono β) (hα' : StrictMono α') (hβ' : StrictMono β')
    (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsRectCurve α β (start k) (L k)) (h' : ∀ k, G.IsRectCurve α' β' (start k) (L' k))
    (hz' : ∀ k (m : ℤ), deriv (fun t => L' k t 2)
      (m * (Real.pi / Function.minimalPeriod G.next (start k))) ≠ 0) : L.IsotopicB L' := by
  have hdL : ∀ k, Differentiable ℝ (L k) := fun k => (L.contDiff k).differentiable (by simp)
  have hdL' : ∀ k, Differentiable ℝ (L' k) := fun k => (L'.contDiff k).differentiable (by simp)
  have hαα' : ∀ j j', α j < α j' ↔ α' j < α' j' := fun j j' =>
    hα.lt_iff_lt.trans hα'.lt_iff_lt.symm
  have hββ' : ∀ j j', β j < β j' ↔ β' j < β' j' := fun j j' =>
    hβ.lt_iff_lt.trans hβ'.lt_iff_lt.symm
  have hmono : ∀ {f f' : Fin n → ℝ}, StrictMono f → StrictMono f' → ∀ a ∈ Set.Icc (0 : ℝ) 1,
      StrictMono fun j => (1 - a) * f j + a * f' j := by
    intro f f' hf hf' a ha j j' hjj'
    have := convexCombo_pos ha.1 ha.2 (sub_pos.2 (hf hjj')) (sub_pos.2 (hf' hjj'))
    show (1 - a) * f j + a * f' j < (1 - a) * f j' + a * f' j'
    linarith
  apply Knot.Link.isotopic_of_segment
  · intro a ha k t h0
    have hj : ∀ j, (1 - a) * deriv (fun t => L k t j) t + a * deriv (fun t => L' k t j) t = 0 := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rw [deriv_euclidean_apply (hdL k t) j, deriv_euclidean_apply (hdL' k t) j] at h1
      exact h1
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact L.deriv_ne_zero k t h0
    obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G (start k)) t
    · have e1 := (h k).deriv_two_even_nonneg q (hdL k _)
      have e2 := (h' k).deriv_two_even_nonneg q (hdL' k _)
      have e4 := hz' k (2 * q)
      push_cast at e4
      have h3 := mul_pos ha0 (lt_of_le_of_ne e2 (Ne.symm e4))
      have h4 := mul_nonneg (sub_nonneg.2 ha.2) e1
      have h5 := hj 2
      linarith
    · have h3 := convexCombo_mul_pos ha.1 ha.2 (sub_pos.trans ((hββ' _ _).trans sub_pos.symm))
        ((h k q).2.2.1 t hq).2.1 ((h' k q).2.2.1 t hq).2.1
      rw [hj 1, mul_zero] at h3
      exact lt_irrefl _ h3
    · have e1 := (h k).deriv_two_odd_nonpos q (hdL k _)
      have e2 := (h' k).deriv_two_odd_nonpos q (hdL' k _)
      have e4 := hz' k (2 * q + 1)
      push_cast at e4
      have h3 := mul_pos ha0 (neg_pos.2 (lt_of_le_of_ne e2 e4))
      have h4 := mul_nonneg (sub_nonneg.2 ha.2) (neg_nonneg.2 e1)
      have h5 := hj 2
      linarith
    · have h3 := convexCombo_mul_pos ha.1 ha.2 (sub_pos.trans ((hαα' _ _).trans sub_pos.symm))
        ((h k q).2.2.2 t hq).2.1 ((h' k q).2.2.2 t hq).2.1
      rw [hj 0, mul_zero] at h3
      exact lt_irrefl _ h3
  · intro a ha k k' s t hst
    exact injective_of_isRectCurve (hmono hα hα' a ha).injective (hmono hβ hβ' a ha).injective
      hstart (fun k => (h k).convex hαα' hββ' (h' k) ha.1 ha.2)
      (fun k => ((L.contDiff k).continuous.const_smul (1 - a)).add
        ((L'.contDiff k).continuous.const_smul a))
      (fun k t => by
        show (1 - a) • L k (t + 2 * Real.pi) + a • L' k (t + 2 * Real.pi) = _
        rw [L.periodic k t, L'.periodic k t]) hst

/-- **A link in rectilinear position is isotopic to the standard link of the diagram.**  A link
whose components are in rectilinear position along different components of a grid diagram, drawn
with its columns and its rows at increasing positions, is isotopic to the standard link of the
diagram through the same columns. -/
theorem isotopic_gridLink_of_isRectCurve
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hα : StrictMono α) (hβ : StrictMono β) (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsRectCurve α β (start k) (L k)) : L.IsotopicB (G.gridLink start hstart) := by
  have hmono : StrictMono fun j : Fin n => ((j : ℕ) : ℝ) + 1 / 2 := fun j j' hjj' => by
    have : ((j : ℕ) : ℝ) < (j' : ℕ) := by exact_mod_cast hjj'
    show ((j : ℕ) : ℝ) + 1 / 2 < (j' : ℕ) + 1 / 2
    linarith
  exact isotopic_of_isRectCurve hα hβ hmono hmono hstart h
    (fun k => (isNearGridCurve_gridLink G start hstart k).isRectCurve)
    (deriv_gridLink_two_ne_zero G start hstart)

end Diagram

/-! ### The grid diagram of a family of columns and rows -/

/-- The points of a finite type on which an injective real function is given can be numbered so
that the function becomes increasing. -/
theorem exists_equiv_fin_lt_iff {J : Type*} [Fintype J] {f : J → ℝ}
    (hf : Function.Injective f) :
    ∃ e : J ≃ Fin (Fintype.card J), ∀ j j', e j < e j' ↔ f j < f j' := by
  let _ : LinearOrder J := LinearOrder.lift' f hf
  exact ⟨(Fintype.orderIsoFinOfCardEq J rfl).symm.toEquiv, fun j j' =>
    (Fintype.orderIsoFinOfCardEq J rfl).symm.lt_iff_lt.trans Iff.rfl⟩

namespace Diagram

variable {n l : ℕ}

/-- If a sequence of columns indexed by the integers follows the link of a grid diagram, then the
`q`-th column after its term number `0` is its term number `q`. -/
theorem zpow_next_apply_of_forall {G : Diagram n} {f : ℤ → Fin n}
    (h : ∀ q, G.next (f q) = f (q + 1)) (q : ℤ) : (G.next ^ q) (f 0) = f q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [next_zpow_add_one, ih, h]
  | pred k ih =>
    have h1 := next_zpow_add_one G (-(k : ℤ) - 1) (f 0)
    rw [sub_add_cancel, ih] at h1
    have h2 := h (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h2
    exact G.next.injective (h1.symm.trans h2.symm)

/-- **The grid diagram of a rectilinear picture.**  Let `l` closed polygons with horizontal and
vertical edges be given by the positions of their vertical edges `a c q` and of their horizontal
edges `b c q`, where the polygon number `c` has `p c` vertical edges, met in the order of the
index `q` taken modulo `p c`, the horizontal edge `b c q` joining the vertical edges `a c q` and
`a c (q + 1)`.  If the positions of all vertical edges are different, and those of all horizontal
edges as well, then there is a grid diagram `G`, together with increasing positions `α` of its
columns and `β` of its rows, whose columns correspond to the vertical edges, `col c q` being the
column of the edge `a c q`, such that the `O` of that column lies in the row at `b c q` and its
`X` in the row at `b c (q - 1)`. -/
theorem exists_diagram_of_positions (p : Fin l → ℕ) (hp : ∀ c, 0 < p c) (a b : Fin l → ℤ → ℝ)
    (ha : ∀ c c' q q', a c q = a c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q')
    (hb : ∀ c c' q q', b c q = b c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q')
    (hbne : ∀ c q, b c q ≠ b c (q - 1)) :
    ∃ (n : ℕ) (G : Diagram n) (α β : Fin n → ℝ) (col : Fin l → ℤ → Fin n),
      (0 < l → 0 < n) ∧ StrictMono α ∧ StrictMono β ∧
      (∀ c q, α (col c q) = a c q) ∧ (∀ c q, β (G.O (col c q)) = b c q) ∧
      (∀ c q, β (G.X (col c q)) = b c (q - 1)) ∧ (∀ c q, G.next (col c q) = col c (q + 1)) ∧
      (∀ c c' q q', col c q = col c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q') ∧
      ∀ i, ∃ c q, col c q = i := by
  classical
  have : ∀ c, NeZero (p c) := fun c => ⟨(hp c).ne'⟩
  let J := Σ c : Fin l, ZMod (p c)
  let idx : (c : Fin l) → ℤ → J := fun c q => ⟨c, (q : ZMod (p c))⟩
  have hidx : ∀ c c' q q', idx c q = idx c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q' := by
    intro c c' q q'
    constructor
    · intro h
      obtain rfl : c = c' := congrArg Sigma.fst h
      refine ⟨rfl, ?_⟩
      have h2 : (q : ZMod (p c)) = q' := eq_of_heq (Sigma.mk.inj h).2
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub q' q (p c)).1 h2.symm
    · rintro ⟨rfl, h⟩
      have h2 : (q : ZMod (p c)) = q' :=
        ((ZMod.intCast_eq_intCast_iff_dvd_sub q' q (p c)).2 h).symm
      show (⟨c, (q : ZMod (p c))⟩ : J) = ⟨c, (q' : ZMod (p c))⟩
      rw [h2]
  have hidx_surj : ∀ j : J, ∃ c q, idx c q = j := fun j =>
    ⟨j.1, (j.2.cast : ℤ), by
      show (⟨j.1, (((j.2.cast : ℤ)) : ZMod (p j.1))⟩ : J) = j
      rw [ZMod.intCast_zmod_cast]⟩
  -- the positions as functions on the index type
  have hmod : ∀ c (q : ℤ), (p c : ℤ) ∣ q % (p c) - q := fun c q => by
    have := (Int.mod_modEq q (p c)).dvd
    exact (dvd_sub_comm).1 this
  let A : J → ℝ := fun j => a j.1 (j.2.cast : ℤ)
  let B : J → ℝ := fun j => b j.1 (j.2.cast : ℤ)
  have hA : ∀ c q, A (idx c q) = a c q := by
    intro c q
    show a c (((q : ZMod (p c)).cast : ℤ)) = a c q
    rw [ZMod.coe_intCast]
    exact (ha c c _ _).2 ⟨rfl, hmod c q⟩
  have hB : ∀ c q, B (idx c q) = b c q := by
    intro c q
    show b c (((q : ZMod (p c)).cast : ℤ)) = b c q
    rw [ZMod.coe_intCast]
    exact (hb c c _ _).2 ⟨rfl, hmod c q⟩
  have hAinj : Function.Injective A := by
    intro j j' h
    obtain ⟨c, q, rfl⟩ := hidx_surj j
    obtain ⟨c', q', rfl⟩ := hidx_surj j'
    rw [hA, hA] at h
    exact (hidx c c' q q').2 ((ha c c' q q').1 h)
  have hBinj : Function.Injective B := by
    intro j j' h
    obtain ⟨c, q, rfl⟩ := hidx_surj j
    obtain ⟨c', q', rfl⟩ := hidx_surj j'
    rw [hB, hB] at h
    exact (hidx c c' q q').2 ((hb c c' q q').1 h)
  obtain ⟨eA, heA⟩ := exists_equiv_fin_lt_iff hAinj
  obtain ⟨eB, heB⟩ := exists_equiv_fin_lt_iff hBinj
  -- the step along the polygons
  let σ : J ≃ J := Equiv.sigmaCongrRight fun c => Equiv.addRight (1 : ZMod (p c))
  have hσ : ∀ c q, σ (idx c q) = idx c (q + 1) := by
    intro c q
    show (⟨c, (q : ZMod (p c)) + 1⟩ : J) = ⟨c, ((q + 1 : ℤ) : ZMod (p c))⟩
    rw [Int.cast_add, Int.cast_one]
  have hσ' : ∀ c q, σ.symm (idx c q) = idx c (q - 1) := by
    intro c q
    rw [Equiv.symm_apply_eq, hσ, sub_add_cancel]
  have hne : ∀ j : J, σ.symm j ≠ j := by
    intro j h
    obtain ⟨c, q, rfl⟩ := hidx_surj j
    rw [hσ'] at h
    have h2 := congrArg B h
    rw [hB, hB] at h2
    exact hbne c q h2.symm
  let G : Diagram (Fintype.card J) :=
    { O := eA.symm.trans eB
      X := eA.symm.trans (σ.symm.trans eB)
      O_ne_X := fun i h => hne (eA.symm i) (eB.injective h).symm }
  have hO : ∀ j, G.O (eA j) = eB j := fun j => by
    show eB (eA.symm (eA j)) = eB j
    rw [Equiv.symm_apply_apply]
  have hX : ∀ j, G.X (eA j) = eB (σ.symm j) := fun j => by
    show eB (σ.symm (eA.symm (eA j))) = eB (σ.symm j)
    rw [Equiv.symm_apply_apply]
  refine ⟨Fintype.card J, G, fun i => A (eA.symm i), fun i => B (eB.symm i),
    fun c q => eA (idx c q), fun h => Fintype.card_pos_iff.2 ⟨idx ⟨0, h⟩ 0⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i i' h
    exact (heA _ _).1 (by simpa using h)
  · intro i i' h
    exact (heB _ _).1 (by simpa using h)
  · intro c q
    show A (eA.symm (eA (idx c q))) = a c q
    rw [Equiv.symm_apply_apply, hA]
  · intro c q
    show B (eB.symm (G.O (eA (idx c q)))) = b c q
    rw [hO, Equiv.symm_apply_apply, hB]
  · intro c q
    show B (eB.symm (G.X (eA (idx c q)))) = b c (q - 1)
    rw [hX, Equiv.symm_apply_apply, hσ', hB]
  · intro c q
    rw [next_apply, Equiv.symm_apply_eq, hO, hX, ← hσ, Equiv.symm_apply_apply]
  · intro c c' q q'
    rw [← hidx]
    exact eA.apply_eq_iff_eq
  · intro i
    obtain ⟨c, q, h⟩ := hidx_surj (eA.symm i)
    exact ⟨c, q, by
      show eA (idx c q) = i
      rw [h, Equiv.apply_symm_apply]⟩

/-- If the columns `col c q` follow the link of a grid diagram, are the same exactly when the
indices `c` agree and the numbers `q` differ by a multiple of `p c`, and exhaust all columns, then
the component through `col c 0` has `p c` columns and there is exactly one of these columns on
each component. -/
theorem minimalPeriod_and_bijective_of_forall {G : Diagram n} {p : Fin l → ℕ}
    {col : Fin l → ℤ → Fin n} (hnext : ∀ c q, G.next (col c q) = col c (q + 1))
    (hcol : ∀ c c' q q', col c q = col c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q')
    (hsurj : ∀ i, ∃ c q, col c q = i) :
    (∀ c, Function.minimalPeriod G.next (col c 0) = p c) ∧
      Function.Bijective (G.comp ∘ fun c => col c 0) := by
  have hzpow : ∀ c (q : ℤ), (G.next ^ q) (col c 0) = col c q := fun c q =>
    zpow_next_apply_of_forall (f := col c) (hnext c) q
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have key : ∀ d : ℤ, (Function.minimalPeriod G.next (col c 0) : ℤ) ∣ d ↔ (p c : ℤ) ∣ d := by
      intro d
      have h1 := zpow_apply_eq_iff G.next (col c 0) d 0
      rw [hzpow, hzpow, sub_zero, hcol c c d 0, sub_zero] at h1
      exact h1.symm.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    apply Nat.dvd_antisymm
    · exact Int.natCast_dvd_natCast.1 ((key _).2 dvd_rfl)
    · exact Int.natCast_dvd_natCast.1 ((key _).1 dvd_rfl)
  · intro c c' h
    obtain ⟨k, hk⟩ := G.comp_eq_comp_iff.1 h
    rw [hzpow] at hk
    exact ((hcol c c' k 0).1 hk).1
  · intro x
    obtain ⟨i, rfl⟩ := G.comp_surjective x
    obtain ⟨c, q, rfl⟩ := hsurj i
    exact ⟨c, by
      show G.comp (col c 0) = G.comp (col c q)
      rw [← hzpow c q, comp_zpow]⟩

/-- **A link in rectilinear position has a grid presentation.**  Let `L` be a link in `ℝ³` whose
component number `c` runs, for increasing times `τ c k` that advance by `2π` every `2 * p c`
terms, alternately above and below the plane of the first two coordinates: between the times
number `2q` and `2q + 1` it lies above the plane, joins the points `(a c q, b c (q - 1), 0)` and
`(a c q, b c q, 0)`, its first coordinate stays closer to `a c q` than to any other of the numbers
`a c' q'`, and its second coordinate moves with nonzero velocity; between the times number
`2q + 1` and `2q + 2` it lies below the plane, joins `(a c q, b c q, 0)` and
`(a c (q + 1), b c q, 0)`, its second coordinate stays closer to `b c q` than to any other of the
numbers `b c' q'`, and its first coordinate moves with nonzero velocity.  If the positions
`a c q` of the vertical parts, with `q` taken modulo `p c`, are pairwise different, and the
positions `b c q` of the horizontal parts as well, then `L` is isotopic to a link in grid
position for a grid diagram: the diagram whose columns and rows are the vertical and horizontal
parts in the order of their positions. -/
theorem exists_isGridLink_isotopic_of_rectilinear
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (p : Fin l → ℕ) (τ a b : Fin l → ℤ → ℝ)
    (hp : ∀ c, 0 < p c) (hτ : ∀ c, StrictMono (τ c))
    (hτper : ∀ c k, τ c (k + 2 * p c) = τ c k + 2 * Real.pi)
    (haper : ∀ c q, a c (q + p c) = a c q) (hbper : ∀ c q, b c (q + p c) = b c q)
    (hainj : ∀ c c' q q', a c q = a c' q' → c = c' ∧ (p c : ℤ) ∣ q - q')
    (hbinj : ∀ c c' q q', b c q = b c' q' → c = c' ∧ (p c : ℤ) ∣ q - q')
    (hX : ∀ c q, L c (τ c (2 * q)) 0 = a c q ∧ L c (τ c (2 * q)) 1 = b c (q - 1) ∧
      L c (τ c (2 * q)) 2 = 0)
    (hO : ∀ c q, L c (τ c (2 * q + 1)) 0 = a c q ∧ L c (τ c (2 * q + 1)) 1 = b c q ∧
      L c (τ c (2 * q + 1)) 2 = 0)
    (hV : ∀ c q, ∀ s ∈ Set.Ioo (τ c (2 * q)) (τ c (2 * q + 1)),
      (∀ c' q', a c' q' ≠ a c q → |L c s 0 - a c q| < |L c s 0 - a c' q'|) ∧
        0 < (b c q - b c (q - 1)) * deriv (fun t => L c t 1) s ∧ 0 < L c s 2)
    (hH : ∀ c q, ∀ s ∈ Set.Ioo (τ c (2 * q + 1)) (τ c (2 * q + 2)),
      (∀ c' q', b c' q' ≠ b c q → |L c s 1 - b c q| < |L c s 1 - b c' q'|) ∧
        0 < (a c (q + 1) - a c q) * deriv (fun t => L c t 0) s ∧ L c s 2 < 0) :
    ∃ (n : ℕ) (G : Diagram n) (start : Fin l → Fin n)
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      (0 < l → 0 < n) ∧ G.IsGridLink L' start ∧ L'.IsotopicB L := by
  -- the positions depend on the index modulo the number of vertical parts only
  have hper_int : ∀ (f : ℤ → ℝ) (N : ℕ), (∀ q, f (q + N) = f q) → ∀ q q' : ℤ,
      (N : ℤ) ∣ q - q' → f q = f q' := by
    rintro f N hf q q' ⟨m, hm⟩
    have h1 : Function.Periodic f (N : ℤ) := hf
    have h2 := (h1.int_mul m) q'
    rw [Int.cast_id] at h2
    rw [← h2]
    congr 1
    linarith [mul_comm m (N : ℤ)]
  have ha : ∀ c c' q q', a c q = a c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q' := fun c c' q q' =>
    ⟨hainj c c' q q', by rintro ⟨rfl, h⟩; exact hper_int _ _ (haper c) q q' h⟩
  have hb : ∀ c c' q q', b c q = b c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q' := fun c c' q q' =>
    ⟨hbinj c c' q q', by rintro ⟨rfl, h⟩; exact hper_int _ _ (hbper c) q q' h⟩
  have hbne : ∀ c q, b c q ≠ b c (q - 1) := by
    intro c q h0
    have hlt : τ c (2 * q) < τ c (2 * q + 1) := hτ c (by omega)
    have h1 := (hV c q ((τ c (2 * q) + τ c (2 * q + 1)) / 2) ⟨by linarith, by linarith⟩).2.1
    rw [h0, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1
  -- the grid diagram
  obtain ⟨n, G, α, β, col, hn, hα, hβ, hαcol, hβO, hβX, hnext, hcol, hsurj⟩ :=
    exists_diagram_of_positions p hp a b ha hb hbne
  have hzpow : ∀ c (q : ℤ), (G.next ^ q) (col c 0) = col c q := fun c q =>
    zpow_next_apply_of_forall (f := col c) (hnext c) q
  obtain ⟨hmp, hstart⟩ := minimalPeriod_and_bijective_of_forall hnext hcol hsurj
  -- the corners are moved to the multiples of `π / p c`
  choose φ hφ hφpos hφper hφval using fun c => exists_retiming (hp c) (hτ c) (hτper c)
  have hL1 := Knot.Link.isotopic_reparam L φ hφ hφpos hφper
  have hrect : ∀ c, G.IsRectCurve α β (col c 0) (L.reparam φ hφ hφpos hφper c) := by
    intro c q
    have hmono : StrictMono (φ c) := strictMono_of_deriv_pos (hφpos c)
    have t0 : φ c (2 * q * (Real.pi / p c)) = τ c (2 * q) := by
      have := hφval c (2 * q)
      push_cast at this
      exact this
    have t1 : φ c ((2 * q + 1) * (Real.pi / p c)) = τ c (2 * q + 1) := by
      have := hφval c (2 * q + 1)
      push_cast at this
      exact this
    have t2 : φ c ((2 * q + 2) * (Real.pi / p c)) = τ c (2 * q + 2) := by
      have := hφval c (2 * q + 2)
      push_cast at this
      exact this
    have hdc : ∀ (j : Fin 3) (s : ℝ), HasDerivAt (fun t => L.reparam φ hφ hφpos hφper c t j)
        (deriv (fun t => L c t j) (φ c s) * deriv (φ c) s) s := by
      intro j s
      have h1 : HasDerivAt (fun t => L c t j) (deriv (fun t => L c t j) (φ c s)) (φ c s) :=
        (differentiableAt_coord (((L.contDiff c).differentiable (by simp)) _) j).hasDerivAt
      have h2 : HasDerivAt (φ c) (deriv (φ c) s) s :=
        (((hφ c).differentiable (by simp)) s).hasDerivAt
      exact HasDerivAt.comp s h1 h2
    unfold IsRectCurveAt
    rw [hmp c, hzpow, hzpow]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Knot.Link.reparam_apply, t0, (hX c q).1, hαcol]
    · rw [Knot.Link.reparam_apply, t0, (hX c q).2.1, hβX]
    · rw [Knot.Link.reparam_apply, t0, (hX c q).2.2]
    · rw [Knot.Link.reparam_apply, t1, (hO c q).1, hαcol]
    · rw [Knot.Link.reparam_apply, t1, (hO c q).2.1, hβO]
    · rw [Knot.Link.reparam_apply, t1, (hO c q).2.2]
    · intro s hs
      have hs' : φ c s ∈ Set.Ioo (τ c (2 * q)) (τ c (2 * q + 1)) :=
        ⟨by rw [← t0]; exact hmono hs.1, by rw [← t1]; exact hmono hs.2⟩
      obtain ⟨h1, h2, h3⟩ := hV c q _ hs'
      refine ⟨fun j hj => ?_, ?_, h3⟩
      · obtain ⟨c', q', rfl⟩ := hsurj j
        rw [Knot.Link.reparam_apply, hαcol, hαcol]
        exact h1 c' q' fun h0 => hj ((hcol c' c q' q).2 ((ha c' c q' q).1 h0))
      · rw [(hdc 1 s).deriv, hβO, hβX, ← mul_assoc]
        exact mul_pos h2 (hφpos c s)
    · intro s hs
      have hs' : φ c s ∈ Set.Ioo (τ c (2 * q + 1)) (τ c (2 * q + 2)) :=
        ⟨by rw [← t1]; exact hmono hs.1, by rw [← t2]; exact hmono hs.2⟩
      obtain ⟨h1, h2, h3⟩ := hH c q _ hs'
      refine ⟨fun j hj => ?_, ?_, h3⟩
      · obtain ⟨c', q', hj'⟩ := hsurj (G.O.symm j)
        obtain rfl : j = G.O (col c' q') := by rw [hj', Equiv.apply_symm_apply]
        rw [Knot.Link.reparam_apply, hβO, hβO]
        exact h1 c' q' fun h0 => hj (by rw [(hcol c' c q' q).2 ((hb c' c q' q).1 h0)])
      · rw [(hdc 0 s).deriv, hαcol, hαcol, ← mul_assoc]
        exact mul_pos h2 (hφpos c s)
  have hiso := isotopic_gridLink_of_isRectCurve hα hβ hstart.1 hrect
  exact ⟨n, G, fun c => col c 0, G.gridLink _ hstart.1, hn,
    ⟨hstart, fun k => isGridCurve_gridLink G _ hstart.1 k⟩, (hL1.trans hiso).symm⟩

end Diagram

end Grid
