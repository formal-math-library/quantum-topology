/-
Curves near grid position for a planar grid diagram, and the standard link of a grid diagram.
-/
import Canon.Lemmas.Grid.StandardCurve
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Curves near grid position

A closed curve in `ℝ³` is *near grid position* along a component of a planar grid diagram if it
passes through the centres of the decorated squares of the component in the order in which the
link of the diagram does, if between an `X` and the `O` of the same column it stays above the
plane, within half a unit of the vertical line through the two centres, its second coordinate
moving monotonically, and if between an `O` and the `X` of the same row it stays below the plane,
within half a unit of the horizontal line through the two centres, its first coordinate moving
monotonically.  Curves in grid position are of this kind, and so are rounder curves.

The conditions are convex and force curves on different components to be embedded and disjoint.
Hence two links whose components are near grid position, through the same columns, are isotopic
by the segment between them.

## Main definitions and results

* `Grid.Diagram.IsNearGridCurve`: the curves near grid position.
* `Grid.Diagram.injective_of_isNearGridCurve`: they are embedded and pairwise disjoint.
* `Grid.Diagram.IsNearGridCurve.convex`: convex combinations stay near grid position.
* `Grid.Diagram.isotopic_of_isNearGridCurve`: two links near grid position are isotopic.
* `Grid.Diagram.isNearGridCurve_of_periodic`: for a closed curve the conditions need only be
  checked once around the component.
* `Grid.Diagram.gridLink`: the standard link of a grid diagram, made of the standard curves.
* `Grid.Diagram.isotopic_gridLink_of_isNearGridCurve`: every link near grid position is isotopic
  to the standard link.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

/-! ### Auxiliary facts on real functions -/

/-- A real function on an interval whose derivative, multiplied by a fixed number, is positive in
the interior of the interval is injective on the interval. -/
theorem injOn_of_mul_deriv_pos {f : ℝ → ℝ} {a b m : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ t ∈ Set.Ioo a b, 0 < m * deriv f t) : Set.InjOn f (Set.Icc a b) := by
  have hg : StrictMonoOn (fun t => m * f t) (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_const.mul hf)
    intro t ht
    rw [interior_Icc] at ht
    have h1 : deriv (fun y => m * f y) t = m * deriv f t := deriv_const_mul_field m
    have h2 := h t ht
    rw [← h1] at h2
    exact h2
  intro s hs t ht hst
  exact hg.injOn hs ht (by simp only [hst])

/-- Every real number is a multiple of `e`, or lies strictly between two consecutive multiples of
`e`; the multiples are sorted by parity. -/
theorem exists_part {e : ℝ} (he : 0 < e) (s : ℝ) :
    ∃ q : ℤ, s = 2 * q * e ∨ s ∈ Set.Ioo (2 * q * e) ((2 * q + 1) * e) ∨
      s = (2 * q + 1) * e ∨ s ∈ Set.Ioo ((2 * q + 1) * e) ((2 * q + 2) * e) := by
  have h1 : (⌊s / e⌋ : ℝ) ≤ s / e := Int.floor_le _
  have h2 : s / e < ⌊s / e⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ he] at h1
  rw [div_lt_iff₀ he] at h2
  refine ⟨⌊s / e⌋ / 2, ?_⟩
  rcases Int.emod_two_eq_zero_or_one ⌊s / e⌋ with h | h
  · have h3 : ⌊s / e⌋ = 2 * (⌊s / e⌋ / 2) := by omega
    have h4 : (⌊s / e⌋ : ℝ) = 2 * ((⌊s / e⌋ / 2 : ℤ) : ℝ) := by exact_mod_cast h3
    rw [h4] at h1 h2
    rcases h1.eq_or_lt with h5 | h5
    · exact Or.inl h5.symm
    · exact Or.inr (Or.inl ⟨h5, h2⟩)
  · have h3 : ⌊s / e⌋ = 2 * (⌊s / e⌋ / 2) + 1 := by omega
    have h4 : (⌊s / e⌋ : ℝ) = 2 * ((⌊s / e⌋ / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
    rw [h4] at h1 h2
    rcases h1.eq_or_lt with h5 | h5
    · exact Or.inr (Or.inr (Or.inl h5.symm))
    · refine Or.inr (Or.inr (Or.inr ⟨h5, ?_⟩))
      linarith

/-- Each coordinate of a continuous curve in `ℝ³` is continuous. -/
theorem continuous_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (j : Fin 3) :
    Continuous fun t => f t j :=
  (EuclideanSpace.proj j).continuous.comp hf

/-- A continuous function that is positive on an open interval is nonnegative at its ends. -/
theorem nonneg_of_pos_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, 0 < f t) : ∀ t ∈ Set.Icc a b, 0 ≤ f t := by
  intro t ht
  have h1 : closure (Set.Ioo a b) ⊆ {t | 0 ≤ f t} :=
    closure_minimal (fun t ht => (h t ht).le) (isClosed_le continuous_const hf)
  rw [closure_Ioo hab.ne] at h1
  exact h1 ht

/-- A continuous function that is negative on an open interval is nonpositive at its ends. -/
theorem nonpos_of_neg_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, f t < 0) : ∀ t ∈ Set.Icc a b, f t ≤ 0 := by
  intro t ht
  have h1 : closure (Set.Ioo a b) ⊆ {t | f t ≤ 0} :=
    closure_minimal (fun t ht => (h t ht).le) (isClosed_le hf continuous_const)
  rw [closure_Ioo hab.ne] at h1
  exact h1 ht

/-- A convex combination of two positive numbers is positive. -/
theorem convexCombo_pos {a A B : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    0 < (1 - a) * A + a * B := by
  rcases ha0.eq_or_lt with rfl | ha
  · simpa using hA
  · have h1 : 0 ≤ (1 - a) * A := mul_nonneg (sub_nonneg.2 ha1) hA.le
    have h2 : 0 < a * B := mul_pos ha hB
    linarith

/-- A function that is constant on an interval has derivative zero at the left end of the
interval, if it is differentiable there. -/
theorem deriv_eq_zero_of_const_right {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f a) (h : ∀ t ∈ Set.Icc a b, f t = m) : deriv f a = 0 := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab.le
  rw [← hf.derivWithin (uniqueDiffOn_Icc hab a ha),
    derivWithin_congr (f := fun _ => m) (fun t ht => h t ht) (h a ha)]
  exact congrFun (derivWithin_const (Set.Icc a b) m) a

/-- A function that is constant on an interval has derivative zero at the right end of the
interval, if it is differentiable there. -/
theorem deriv_eq_zero_of_const_left {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f b) (h : ∀ t ∈ Set.Icc a b, f t = m) : deriv f b = 0 := by
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab.le
  rw [← hf.derivWithin (uniqueDiffOn_Icc hab b hb),
    derivWithin_congr (f := fun _ => m) (fun t ht => h t ht) (h b hb)]
  exact congrFun (derivWithin_const (Set.Icc a b) m) b

/-- A function that vanishes at `a` and is positive right of `a` has nonnegative derivative at
`a`, if it is differentiable there. -/
theorem deriv_nonneg_of_pos_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f a) (ha : f a = 0) (h : ∀ t ∈ Set.Ioo a b, 0 < f t) :
    0 ≤ deriv f a := by
  have h1 : Filter.Tendsto (slope f a) (nhdsWithin a (Set.Ioi a)) (nhds (deriv f a)) :=
    (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt).mono_left (nhdsGT_le_nhdsNE a)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field, ha, sub_zero]
  exact (div_pos (h t ht) (sub_pos.2 ht.1)).le

/-- A function that vanishes at `b` and is positive left of `b` has nonpositive derivative at
`b`, if it is differentiable there. -/
theorem deriv_nonpos_of_pos_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f b) (hb : f b = 0) (h : ∀ t ∈ Set.Ioo a b, 0 < f t) :
    deriv f b ≤ 0 := by
  have h1 : Filter.Tendsto (slope f b) (nhdsWithin b (Set.Iio b)) (nhds (deriv f b)) :=
    (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt).mono_left (nhdsLT_le_nhdsNE b)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, hb, sub_zero]
  exact (div_neg_of_pos_of_neg (h t ht) (sub_neg.2 ht.2)).le

/-- Each coordinate of a curve in `ℝ³` is differentiable where the curve is. -/
theorem differentiableAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (j : Fin 3) : DifferentiableAt ℝ (fun s => f s j) t :=
  ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt).differentiableAt

/-- Two natural numbers whose difference, as a real number, is less than one in absolute value
are equal. -/
theorem natCast_eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have h1 : |((a : ℤ) - (b : ℤ) : ℤ)| < 1 := by
    have h2 : (((|((a : ℤ) - (b : ℤ) : ℤ)| : ℤ)) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact h
    exact_mod_cast h2
  have h3 := Int.abs_lt_one_iff.1 h1
  omega

variable {n l : ℕ} {G : Diagram n}

/-- Two of the chosen columns, one on each component, reach the same column along the link only
if they are the same chosen column and the numbers of steps differ by a multiple of the number
of columns of the component. -/
theorem eq_of_zpow_eq {start : Fin l → Fin n} (hstart : Function.Injective (G.comp ∘ start))
    {k k' : Fin l} {q q' : ℤ} (hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k')) :
    k = k' ∧ ∃ j : ℤ, q - q' = Function.minimalPeriod G.next (start k) * j := by
  have hk : k = k' := by
    apply hstart
    show G.comp (start k) = G.comp (start k')
    rw [← comp_zpow G q, hcol, comp_zpow]
  subst hk
  exact ⟨rfl, (zpow_apply_eq_iff G.next (start k) q q').1 hcol⟩

/-! ### Curves near grid position -/

/-- The conditions on the parts number `2q` and `2q + 1` of a curve near grid position along the
component of the column `i` (see `Grid.Diagram.IsNearGridCurve`), writing `j` for the `q`-th
column after `i` along the link: the curve is at the centres of the squares of the `X` and of the
`O` of column `j` at the beginning and at the end of the part number `2q`; in the interior of that
part it is above the plane, less than half a unit away from the vertical line through these
centres, and its second coordinate moves with nonzero velocity from the side of the `X` to the
side of the `O`; in the interior of the part number `2q + 1` it is below the plane, less than half
a unit away from the horizontal line through the centre of the square of that `O`, and its first
coordinate moves with nonzero velocity from the side of column `j` to the side of the next
column. -/
def IsNearGridCurveAt (G : Diagram n) (i : Fin n) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) :
    Prop :=
  (c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 1 =
      (G.X ((G.next ^ q) i) : ℕ) + 1 / 2 ∧
    c (2 * q * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0) ∧
  (c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 0 =
      ((G.next ^ q) i : ℕ) + 1 / 2 ∧
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 1 =
      (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 ∧
    c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) 2 = 0) ∧
  (∀ s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
    |c s 0 - (((G.next ^ q) i : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (fun t => c t 1) s ∧ 0 < c s 2) ∧
  (∀ s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
    |c s 1 - ((G.O ((G.next ^ q) i) : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
        deriv (fun t => c t 0) s ∧ c s 2 < 0)

/-- The closed curve `c` in `ℝ³` is near grid position along the component of the column `i` of
the grid diagram `G`.  With `p` the number of columns of the component, the parameter interval of
length `2π` is cut into `2p` parts of length `π / p`, and the conditions of
`Grid.Diagram.IsNearGridCurveAt` hold on the parts number `2q` and `2q + 1`, for every integer
`q`: the curve passes through the centres of the decorated squares of the component in the order
`X`, `O`, `X`, `O`, …, it runs above the plane and near a vertical line from an `X` to the `O` of
the same column, and below the plane and near a horizontal line from an `O` to the `X` of the
same row. -/
def IsNearGridCurve (G : Diagram n) (i : Fin n) (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ q : ℤ, G.IsNearGridCurveAt i c q

variable {i : Fin n} {c c' : ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsNearGridCurve

/-- A point of positive height of a curve near grid position lies in the interior of a part of
even number. -/
theorem exists_of_pos (h : G.IsNearGridCurve i c) {s : ℝ} (hs : 0 < c s 2) :
    ∃ q : ℤ, s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G i) s
  · rw [(h q).1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact ⟨q, hq⟩
  · rw [(h q).2.1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (not_lt.2 ((h q).2.2.2 s hq).2.2.le)

/-- A point of negative height of a curve near grid position lies in the interior of a part of
odd number. -/
theorem exists_of_neg (h : G.IsNearGridCurve i c) {s : ℝ} (hs : c s 2 < 0) :
    ∃ q : ℤ, s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)) := by
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G i) s
  · rw [(h q).1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact absurd hs (not_lt.2 ((h q).2.2.1 s hq).2.2.le)
  · rw [(h q).2.1.2.2] at hs
    exact absurd hs (lt_irrefl _)
  · exact ⟨q, hq⟩

/-- A point of height zero of a curve near grid position is a corner: its parameter is a multiple
of the length of a part. -/
theorem exists_of_eq_zero (h : G.IsNearGridCurve i c) {s : ℝ} (hs : c s 2 = 0) :
    ∃ q : ℤ, s = 2 * q * (Real.pi / Function.minimalPeriod G.next i) ∨
      s = (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i) := by
  obtain ⟨q, hq | hq | hq | hq⟩ := exists_part (partLength_pos G i) s
  · exact ⟨q, Or.inl hq⟩
  · exact absurd hs ((h q).2.2.1 s hq).2.2.ne'
  · exact ⟨q, Or.inr hq⟩
  · exact absurd hs ((h q).2.2.2 s hq).2.2.ne

end IsNearGridCurve

variable {start : Fin l → Fin n} {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Curves near grid position are embedded.**  Continuous `2π`-periodic curves near grid
position for a grid diagram, through columns on different components, take the same value at two
parameters only if these lie on the same curve and differ by a multiple of `2π`. -/
theorem injective_of_isNearGridCurve (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsNearGridCurve (start k) (γ k)) (hc : ∀ k, Continuous (γ k))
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
      apply Fin.ext
      apply natCast_eq_of_abs_sub_lt_one
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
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
    have key : ∀ (a a' : ℤ), γ k s 0 = ((G.next ^ a) (start k) : ℕ) + 1 / 2 →
        γ k' s' 0 = ((G.next ^ a') (start k') : ℕ) + 1 / 2 →
        (G.next ^ a) (start k) = (G.next ^ a') (start k') := by
      intro a a' h1 h2
      apply Fin.ext
      have h4 : (((G.next ^ a) (start k) : ℕ) : ℝ) = ((G.next ^ a') (start k') : ℕ) := by
        linarith
      exact_mod_cast h4
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart (key q q' (h k q).1.1 (h k' q').1.1)
      refine ⟨rfl, j, ?_⟩
      have h8 := two_mul_sub_mul_partLength G (start k) hj
      linarith
    · exfalso
      have h3 := key q q' (h k q).1.1 (h k' q').2.1.1
      have h1 := (h k q).1.2.1
      have h2 := (h k' q').2.1.2.1
      rw [h3] at h1
      apply G.O_ne_X ((G.next ^ q') (start k'))
      apply Fin.ext
      have h4 : ((G.O ((G.next ^ q') (start k')) : ℕ) : ℝ) =
          (G.X ((G.next ^ q') (start k')) : ℕ) := by linarith
      exact_mod_cast h4
    · exfalso
      have h3 := key q q' (h k q).2.1.1 (h k' q').1.1
      have h1 := (h k q).2.1.2.1
      have h2 := (h k' q').1.2.1
      rw [h3] at h1
      apply G.O_ne_X ((G.next ^ q') (start k'))
      apply Fin.ext
      have h4 : ((G.O ((G.next ^ q') (start k')) : ℕ) : ℝ) =
          (G.X ((G.next ^ q') (start k')) : ℕ) := by linarith
      exact_mod_cast h4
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
      apply Fin.ext
      apply natCast_eq_of_abs_sub_lt_one
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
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

namespace IsNearGridCurve

/-- **Being near grid position is a convex condition.**  A convex combination of two curves near
grid position along the same component, through the same column, is near grid position. -/
theorem convex (h : G.IsNearGridCurve i c) (h' : G.IsNearGridCurve i c') {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : G.IsNearGridCurve i fun s => (1 - a) • c s + a • c' s := by
  refine fun q => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.1, (h' q).1.1]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.2.1, (h' q).1.2.1]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).1.2.2, (h' q).1.2.2]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).2.1.1, (h' q).2.1.1]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h q).2.1.2.1, (h' q).2.1.2.1]
    ring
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
    rw [abs_lt] at h1x h2x
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have e1 := convexCombo_pos ha0 ha1 (sub_pos.2 h1x.1) (sub_pos.2 h2x.1)
      have e2 := convexCombo_pos ha0 ha1 (sub_pos.2 h1x.2) (sub_pos.2 h2x.2)
      rw [abs_lt]
      constructor <;> linarith
    · rw [h3]
      have h4 := convexCombo_pos ha0 ha1 h1 h2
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
    rw [abs_lt] at h1y h2y
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have e1 := convexCombo_pos ha0 ha1 (sub_pos.2 h1y.1) (sub_pos.2 h2y.1)
      have e2 := convexCombo_pos ha0 ha1 (sub_pos.2 h1y.2) (sub_pos.2 h2y.2)
      rw [abs_lt]
      constructor <;> linarith
    · rw [h3]
      have h4 := convexCombo_pos ha0 ha1 h1 h2
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h4 := convexCombo_pos ha0 ha1 (neg_pos.2 h1z) (neg_pos.2 h2z)
      linarith

/-- The height of a curve near grid position does not decrease through an `X`, where the curve
leaves the part below the plane for the part above it. -/
theorem deriv_two_even_nonneg (h : G.IsNearGridCurve i c) (q : ℤ)
    (hd : DifferentiableAt ℝ c (2 * q * (Real.pi / Function.minimalPeriod G.next i))) :
    0 ≤ deriv (fun t => c t 2) (2 * q * (Real.pi / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  exact deriv_nonneg_of_pos_right
    (b := (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) (by nlinarith)
    (differentiableAt_coord hd 2) (h q).1.2.2 (fun t ht => ((h q).2.2.1 t ht).2.2)

/-- The height of a curve near grid position does not increase through an `O`, where the curve
leaves the part above the plane for the part below it. -/
theorem deriv_two_odd_nonpos (h : G.IsNearGridCurve i c) (q : ℤ)
    (hd : DifferentiableAt ℝ c ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) :
    deriv (fun t => c t 2) ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) ≤ 0 := by
  have he := partLength_pos G i
  exact deriv_nonpos_of_pos_left
    (a := 2 * q * (Real.pi / Function.minimalPeriod G.next i)) (by nlinarith)
    (differentiableAt_coord hd 2) (h q).2.1.2.2 (fun t ht => ((h q).2.2.1 t ht).2.2)

/-- **Regularity of curves near grid position.**  A differentiable curve near grid position has
nowhere vanishing velocity as soon as the derivative of its height does not vanish at the corners,
the multiples of the length of a part. -/
theorem deriv_ne_zero (h : G.IsNearGridCurve i c) (hd : Differentiable ℝ c)
    (hcorner : ∀ m : ℤ, deriv (fun t => c t 2)
      (m * (Real.pi / Function.minimalPeriod G.next i)) ≠ 0) (s : ℝ) : deriv c s ≠ 0 := by
  intro h0
  have hj : ∀ j, deriv (fun t => c t j) s = 0 := fun j => by
    rw [← deriv_euclidean_apply (hd s) j, h0]
    rfl
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G i) s
  · exact hcorner (2 * q) (by push_cast; exact hj 2)
  · have h1 := ((h q).2.2.1 s hq).2.1
    rw [hj 1, mul_zero] at h1
    exact lt_irrefl _ h1
  · exact hcorner (2 * q + 1) (by push_cast; exact hj 2)
  · have h1 := ((h q).2.2.2 s hq).2.1
    rw [hj 0, mul_zero] at h1
    exact lt_irrefl _ h1

end IsNearGridCurve

/-- **Links near grid position are isotopic.**  Two links whose components are near grid position
along different components of a grid diagram, through the same columns, are isotopic as soon as
the height of one of them has nonzero derivative at the corners: the segment between them consists
of links near grid position. -/
theorem isotopic_of_isNearGridCurve
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsNearGridCurve (start k) (L k)) (h' : ∀ k, G.IsNearGridCurve (start k) (L' k))
    (hz' : ∀ k (m : ℤ), deriv (fun t => L' k t 2)
      (m * (Real.pi / Function.minimalPeriod G.next (start k))) ≠ 0) : L.IsotopicB L' := by
  have hdL : ∀ k, Differentiable ℝ (L k) := fun k => (L.contDiff k).differentiable (by simp)
  have hdL' : ∀ k, Differentiable ℝ (L' k) := fun k => (L'.contDiff k).differentiable (by simp)
  apply Knot.Link.isotopic_of_segment
  · intro a ha k t h0
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact L.deriv_ne_zero k t h0
    have hj : ∀ j, (1 - a) * deriv (fun t => L k t j) t + a * deriv (fun t => L' k t j) t = 0 := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rw [deriv_euclidean_apply (hdL k t) j, deriv_euclidean_apply (hdL' k t) j] at h1
      exact h1
    obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G (start k)) t
    · have e1 := (h k).deriv_two_even_nonneg q (hdL k _)
      have e2 := (h' k).deriv_two_even_nonneg q (hdL' k _)
      have e4 := hz' k (2 * q)
      push_cast at e4
      have h3 := mul_nonneg (sub_nonneg.2 ha.2) e1
      have h4 := mul_pos ha0 (lt_of_le_of_ne e2 (Ne.symm e4))
      have h5 := hj 2
      linarith
    · have h3 := convexCombo_pos ha.1 ha.2 ((h k q).2.2.1 t hq).2.1 ((h' k q).2.2.1 t hq).2.1
      have h4 := hj 1
      have h5 : (1 - a) * ((((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) -
          (G.X ((G.next ^ q) (start k)) : ℕ)) * deriv (fun t => L k t 1) t) +
          a * ((((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) -
          (G.X ((G.next ^ q) (start k)) : ℕ)) * deriv (fun t => L' k t 1) t) =
          (((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) - (G.X ((G.next ^ q) (start k)) : ℕ)) *
          ((1 - a) * deriv (fun t => L k t 1) t + a * deriv (fun t => L' k t 1) t) := by ring
      rw [h5, h4, mul_zero] at h3
      exact lt_irrefl _ h3
    · have e1 := (h k).deriv_two_odd_nonpos q (hdL k _)
      have e2 := (h' k).deriv_two_odd_nonpos q (hdL' k _)
      have e4 := hz' k (2 * q + 1)
      push_cast at e4
      have h3 := mul_nonneg (sub_nonneg.2 ha.2) (neg_nonneg.2 e1)
      have h4 := mul_pos ha0 (neg_pos.2 (lt_of_le_of_ne e2 e4))
      have h5 := hj 2
      linarith
    · have h3 := convexCombo_pos ha.1 ha.2 ((h k q).2.2.2 t hq).2.1 ((h' k q).2.2.2 t hq).2.1
      have h4 := hj 0
      have h5 : (1 - a) * (((((G.next ^ (q + 1)) (start k) : ℕ) : ℝ) -
          ((G.next ^ q) (start k) : ℕ)) * deriv (fun t => L k t 0) t) +
          a * (((((G.next ^ (q + 1)) (start k) : ℕ) : ℝ) -
          ((G.next ^ q) (start k) : ℕ)) * deriv (fun t => L' k t 0) t) =
          ((((G.next ^ (q + 1)) (start k) : ℕ) : ℝ) - ((G.next ^ q) (start k) : ℕ)) *
          ((1 - a) * deriv (fun t => L k t 0) t + a * deriv (fun t => L' k t 0) t) := by ring
      rw [h5, h4, mul_zero] at h3
      exact lt_irrefl _ h3
  · intro a ha k k' s t hst
    exact injective_of_isNearGridCurve hstart (fun k => (h k).convex (h' k) ha.1 ha.2)
      (fun k => ((L.contDiff k).continuous.const_smul (1 - a)).add
        ((L'.contDiff k).continuous.const_smul a))
      (fun k t => by
        show (1 - a) • L k (t + 2 * Real.pi) + a • L' k (t + 2 * Real.pi) = _
        rw [L.periodic k t, L'.periodic k t]) hst

/-- **The conditions need only be checked once around the component.**  A `2π`-periodic curve is
near grid position along the component of a column as soon as the conditions hold on the parts
number `0` to `2p - 1`, where `p` is the number of columns of the component. -/
theorem isNearGridCurve_of_periodic (hper : Function.Periodic c (2 * Real.pi))
    (h : ∀ q : ℤ, 0 ≤ q → q < Function.minimalPeriod G.next i → G.IsNearGridCurveAt i c q) :
    G.IsNearGridCurve i c := by
  intro q
  have hp : (0 : ℤ) < Function.minimalPeriod G.next i := by
    exact_mod_cast minimalPeriod_pos G.next i
  have h0 := h (q % Function.minimalPeriod G.next i) (Int.emod_nonneg q hp.ne')
    (Int.emod_lt_of_pos q hp)
  set q0 : ℤ := q % Function.minimalPeriod G.next i with hq0
  set m : ℤ := q / Function.minimalPeriod G.next i with hm
  have hqm : q - q0 = Function.minimalPeriod G.next i * m := by
    have := Int.emod_add_mul_ediv q (Function.minimalPeriod G.next i)
    rw [hq0, hm]
    linarith
  have hcol : (G.next ^ q) i = (G.next ^ q0) i := (zpow_apply_eq_iff G.next i q q0).2 ⟨m, hqm⟩
  have hcol1 : (G.next ^ (q + 1)) i = (G.next ^ (q0 + 1)) i :=
    (zpow_apply_eq_iff G.next i (q + 1) (q0 + 1)).2 ⟨m, by linarith⟩
  have hT := two_mul_sub_mul_partLength G i hqm
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have hc : ∀ s, c s = c (s - m * (2 * Real.pi)) := fun s => (hper.sub_int_mul_eq m).symm
  have hd : ∀ (j : Fin 3) (s : ℝ), deriv (fun t => c t j) s =
      deriv (fun t => c t j) (s - m * (2 * Real.pi)) := by
    intro j s
    have h1 : (fun t => c t j) = fun t => (fun u => c u j) (t - m * (2 * Real.pi)) := by
      funext t
      rw [hc t]
    conv_lhs => rw [h1]
    exact deriv_comp_sub_const (f := fun u => c u j) (m * (2 * Real.pi)) s
  have e0 : 2 * (q : ℝ) * e - m * (2 * Real.pi) = 2 * q0 * e := by linarith
  have e1 : (2 * (q : ℝ) + 1) * e - m * (2 * Real.pi) = (2 * q0 + 1) * e := by linarith
  have e2 : (2 * (q : ℝ) + 2) * e - m * (2 * Real.pi) = (2 * q0 + 2) * e := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hc, e0, hcol]
    exact h0.1.1
  · rw [hc, e0, hcol]
    exact h0.1.2.1
  · rw [hc, e0]
    exact h0.1.2.2
  · rw [hc, e1, hcol]
    exact h0.2.1.1
  · rw [hc, e1, hcol]
    exact h0.2.1.2.1
  · rw [hc, e1]
    exact h0.2.1.2.2
  · intro s hs
    have hs' : s - m * (2 * Real.pi) ∈ Set.Ioo (2 * q0 * e) ((2 * q0 + 1) * e) := by
      rw [← e0, ← e1]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hc s, hd 1 s, hcol]
    exact h0.2.2.1 _ hs'
  · intro s hs
    have hs' : s - m * (2 * Real.pi) ∈ Set.Ioo ((2 * q0 + 1) * e) ((2 * q0 + 2) * e) := by
      rw [← e1, ← e2]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hc s, hd 0 s, hcol, hcol1]
    exact h0.2.2.2 _ hs'

/-! ### The standard link -/

/-- The standard curve through the component of a column is near grid position. -/
theorem isNearGridCurve_gridCurve (G : Diagram n) (i : Fin n) :
    G.IsNearGridCurve i (G.gridCurve i) := by
  intro q
  have he := partLength_pos G i
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact gridCurve_apply_zero G i q ⟨le_rfl, by nlinarith⟩
  · have h1 := gridCurve_apply_one G i (q - 1)
      (s := 2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
    rw [h1, X_zpow]
  · rw [gridCurve_apply_two, minimalPeriod_mul, mul_div_assoc, div_self he.ne', mul_one,
      show (2 : ℝ) * q * Real.pi = ((2 * q : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  · exact gridCurve_apply_zero G i q ⟨by nlinarith, le_rfl⟩
  · exact gridCurve_apply_one G i q ⟨le_rfl, by nlinarith⟩
  · rw [gridCurve_apply_two, minimalPeriod_mul, mul_div_assoc, div_self he.ne', mul_one,
      show (2 * (q : ℝ) + 1) * Real.pi = ((2 * q + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  · intro s hs
    refine ⟨?_, gridCurve_deriv_one_pos G i q hs, gridCurve_apply_two_pos G i q hs⟩
    rw [gridCurve_apply_zero G i q (Set.Ioo_subset_Icc_self hs), sub_self, abs_zero]
    norm_num
  · intro s hs
    refine ⟨?_, gridCurve_deriv_zero_pos G i q hs, gridCurve_apply_two_neg G i q hs⟩
    rw [gridCurve_apply_one G i q (Set.Ioo_subset_Icc_self hs), sub_self, abs_zero]
    norm_num

/-- The velocity of the standard curve vanishes nowhere. -/
theorem deriv_gridCurve_ne_zero (G : Diagram n) (i : Fin n) (s : ℝ) :
    deriv (G.gridCurve i) s ≠ 0 :=
  (isNearGridCurve_gridCurve G i).deriv_ne_zero
    ((contDiff_gridCurve G i).differentiable (by simp)) (deriv_gridCurve_two_ne_zero G i) s

/-- The standard link of the grid diagram `G`, made of the standard curves, with its `k`-th
component through the column `start k`; the columns `start k` lie on different components of
`G`. -/
noncomputable def gridLink (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l :=
  Knot.Link.ofContDiff (fun k => G.gridCurve (start k)) (fun k => contDiff_gridCurve G (start k))
    (fun k => periodic_gridCurve G (start k)) (fun k s => deriv_gridCurve_ne_zero G (start k) s)
    (fun _ _ _ _ h => injective_of_isNearGridCurve hstart
      (fun k => isNearGridCurve_gridCurve G (start k))
      (fun k => (contDiff_gridCurve G (start k)).continuous)
      (fun k => periodic_gridCurve G (start k)) h)

/-- The components of the standard link are the standard curves. -/
theorem gridLink_apply (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) (k : Fin l) :
    G.gridLink start hstart k = G.gridCurve (start k) := rfl

/-- The components of the standard link are near grid position. -/
theorem isNearGridCurve_gridLink (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) (k : Fin l) :
    G.IsNearGridCurve (start k) (G.gridLink start hstart k) :=
  isNearGridCurve_gridCurve G (start k)

/-- The heights of the components of the standard link have nonzero derivative at the corners. -/
theorem deriv_gridLink_two_ne_zero (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start)) (k : Fin l) (m : ℤ) :
    deriv (fun t => G.gridLink start hstart k t 2)
      (m * (Real.pi / Function.minimalPeriod G.next (start k))) ≠ 0 :=
  deriv_gridCurve_two_ne_zero G (start k) m

/-- **Every link near grid position is isotopic to the standard link**, through the same
columns. -/
theorem isotopic_gridLink_of_isNearGridCurve
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, G.IsNearGridCurve (start k) (L k)) : L.IsotopicB (G.gridLink start hstart) :=
  isotopic_of_isNearGridCurve hstart h (isNearGridCurve_gridLink G start hstart)
    (deriv_gridLink_two_ne_zero G start hstart)

/-- The standard links of a grid diagram through two choices of columns on the same components
are isotopic: each standard curve of the one is a standard curve of the other, run from a later
time. -/
theorem isotopic_gridLink_of_comp_eq (G : Diagram n) {start start' : Fin l → Fin n}
    (hstart : Function.Injective (G.comp ∘ start))
    (hstart' : Function.Injective (G.comp ∘ start'))
    (h : ∀ k, G.comp (start k) = G.comp (start' k)) :
    (G.gridLink start hstart).IsotopicB (G.gridLink start' hstart') := by
  have hm : ∀ k, ∃ m : ℤ, (G.next ^ m) (start k) = start' k := fun k =>
    G.comp_eq_comp_iff.1 (h k)
  choose m hm using hm
  refine Knot.Link.isotopic_shift
    (fun k => 2 * m k * (Real.pi / Function.minimalPeriod G.next (start k))) (fun k t => ?_)
  rw [gridLink_apply, gridLink_apply, ← hm k, gridCurve_zpow]

/-! ### Round curves along components with two columns -/

/-- Two positive numbers whose squares add up to one have a sum between `1` and `3 / 2`. -/
theorem one_lt_add_of_sq_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 + b ^ 2 = 1) :
    1 < a + b ∧ a + b < 3 / 2 := by
  constructor
  · nlinarith [mul_pos ha hb]
  · nlinarith [sq_nonneg (a - b)]

/-- The round curve along a component with two columns of the grid diagram `G`, through the
column `i`: the ellipse through the centres of the four decorated squares of the component whose
axes are parallel to the sides of the grid, run from the `X` of column `i` to its `O` first, at
the height `sin 2s`. -/
noncomputable def roundCurve (G : Diagram n) (i : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(((i : ℕ) : ℝ) + (G.next i : ℕ)) / 2 + 1 / 2 +
      (((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2 * (-Real.cos s - Real.sin s),
    (((G.X i : ℕ) : ℝ) + (G.O i : ℕ)) / 2 + 1 / 2 +
      (((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2 * (Real.cos s - Real.sin s),
    Real.sin (2 * s)]

theorem roundCurve_apply_zero (G : Diagram n) (i : Fin n) (s : ℝ) :
    G.roundCurve i s 0 = (((i : ℕ) : ℝ) + (G.next i : ℕ)) / 2 + 1 / 2 +
      (((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2 * (-Real.cos s - Real.sin s) := rfl

theorem roundCurve_apply_one (G : Diagram n) (i : Fin n) (s : ℝ) :
    G.roundCurve i s 1 = (((G.X i : ℕ) : ℝ) + (G.O i : ℕ)) / 2 + 1 / 2 +
      (((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2 * (Real.cos s - Real.sin s) := rfl

theorem roundCurve_apply_two (G : Diagram n) (i : Fin n) (s : ℝ) :
    G.roundCurve i s 2 = Real.sin (2 * s) := rfl

/-- The round curve is smooth. -/
theorem contDiff_roundCurve (G : Diagram n) (i : Fin n) : ContDiff ℝ ∞ (G.roundCurve i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cos.neg.sub Real.contDiff_sin))
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.sub Real.contDiff_sin))
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The round curve has period `2π`. -/
theorem periodic_roundCurve (G : Diagram n) (i : Fin n) :
    Function.Periodic (G.roundCurve i) (2 * Real.pi) := by
  intro s
  simp only [roundCurve]
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi,
    show 2 * (s + 2 * Real.pi) = 2 * s + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi]

theorem hasDerivAt_roundCurve_zero (G : Diagram n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t => G.roundCurve i t 0)
      ((((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2 * (Real.sin s - Real.cos s)) s := by
  have h := (((Real.hasDerivAt_cos s).neg.sub (Real.hasDerivAt_sin s)).const_mul
    ((((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2)).const_add
    ((((i : ℕ) : ℝ) + (G.next i : ℕ)) / 2 + 1 / 2)
  have h2 : HasDerivAt (fun t => G.roundCurve i t 0)
      ((((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2 * (- -Real.sin s - Real.cos s)) s := h
  exact h2.congr_deriv (by ring)

theorem hasDerivAt_roundCurve_one (G : Diagram n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t => G.roundCurve i t 1)
      ((((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2 * (-Real.sin s - Real.cos s)) s :=
  (((Real.hasDerivAt_cos s).sub (Real.hasDerivAt_sin s)).const_mul
    ((((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2)).const_add
    ((((G.X i : ℕ) : ℝ) + (G.O i : ℕ)) / 2 + 1 / 2)

theorem hasDerivAt_roundCurve_two (G : Diagram n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t => G.roundCurve i t 2) (2 * Real.cos (2 * s)) s := by
  have h := (Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id s).const_mul (2 : ℝ))
  rw [mul_one, mul_comm] at h
  exact h

/-- The round curve on the first quarter of the parameter interval: above the plane, near the
vertical line of column `i`, from the side of the `X` to the side of the `O`. -/
theorem roundCurve_quarter_zero (G : Diagram n) (i : Fin n)
    (hw : |((G.next i : ℕ) : ℝ) - (i : ℕ)| ≤ 2) {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    |G.roundCurve i s 0 - ((i : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < (((G.O i : ℕ) : ℝ) - (G.X i : ℕ)) * deriv (fun t => G.roundCurve i t 1) s ∧
      0 < G.roundCurve i s 2 := by
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have hsn : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  obtain ⟨b1, b2⟩ := one_lt_add_of_sq_add_sq hc hsn (Real.cos_sq_add_sin_sq s)
  have hOX : ((G.O i : ℕ) : ℝ) - (G.X i : ℕ) ≠ 0 := by
    intro h0
    apply G.O_ne_X i
    apply Fin.ext
    exact_mod_cast sub_eq_zero.1 h0
  rw [abs_le] at hw
  refine ⟨?_, ?_, ?_⟩
  · have key : G.roundCurve i s 0 - ((i : ℕ) + 1 / 2) =
        -((((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2) * (Real.cos s + Real.sin s - 1) := by
      rw [roundCurve_apply_zero]
      ring
    have h1 := mul_nonneg (sub_nonneg.2 hw.1) (sub_pos.2 b1).le
    have h2 := mul_nonneg (sub_nonneg.2 hw.2) (sub_pos.2 b1).le
    rw [key, abs_lt]
    constructor <;> linarith
  · rw [(hasDerivAt_roundCurve_one G i s).deriv]
    have h1 := mul_pos (mul_self_pos.2 hOX) (add_pos hsn hc)
    linarith
  · rw [roundCurve_apply_two, Real.sin_two_mul]
    positivity

/-- The round curve on the second quarter of the parameter interval: below the plane, near the
horizontal line of the row of the `O` of column `i`, from the side of column `i` to the side of
the next column. -/
theorem roundCurve_quarter_one (G : Diagram n) (i : Fin n)
    (hh : |((G.X i : ℕ) : ℝ) - (G.O i : ℕ)| ≤ 2) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    |G.roundCurve i s 1 - ((G.O i : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < (((G.next i : ℕ) : ℝ) - (i : ℕ)) * deriv (fun t => G.roundCurve i t 0) s ∧
      G.roundCurve i s 2 < 0 := by
  have hc : Real.cos s < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hs.1 (by linarith [hs.2, Real.pi_pos])
  have hsn : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1, Real.pi_pos]) hs.2
  obtain ⟨b1, b2⟩ := one_lt_add_of_sq_add_sq (neg_pos.2 hc) hsn
    (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq s)
  have hne : ((G.next i : ℕ) : ℝ) - (i : ℕ) ≠ 0 := by
    intro h0
    apply G.next_ne i
    apply Fin.ext
    exact_mod_cast sub_eq_zero.1 h0
  rw [abs_le] at hh
  refine ⟨?_, ?_, ?_⟩
  · have key : G.roundCurve i s 1 - ((G.O i : ℕ) + 1 / 2) =
        -((((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2) * (-Real.cos s + Real.sin s - 1) := by
      rw [roundCurve_apply_one]
      ring
    have h1 := mul_nonneg (sub_nonneg.2 hh.1) (sub_pos.2 b1).le
    have h2 := mul_nonneg (sub_nonneg.2 hh.2) (sub_pos.2 b1).le
    rw [key, abs_lt]
    constructor <;> linarith
  · rw [(hasDerivAt_roundCurve_zero G i s).deriv]
    have h1 := mul_pos (mul_self_pos.2 hne) (add_pos (neg_pos.2 hc) hsn)
    linarith
  · rw [roundCurve_apply_two, Real.sin_two_mul]
    have := mul_pos hsn (neg_pos.2 hc)
    linarith

/-- The round curve on the third quarter of the parameter interval: above the plane, near the
vertical line of the column after `i`, from the side of the `O` of column `i` to the side of its
`X`. -/
theorem roundCurve_quarter_two (G : Diagram n) (i : Fin n)
    (hw : |((G.next i : ℕ) : ℝ) - (i : ℕ)| ≤ 2) {s : ℝ}
    (hs : s ∈ Set.Ioo Real.pi (3 * Real.pi / 2)) :
    |G.roundCurve i s 0 - ((G.next i : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < (((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) * deriv (fun t => G.roundCurve i t 1) s ∧
      0 < G.roundCurve i s 2 := by
  have hc : Real.cos s < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2])
  have hsn : Real.sin s < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2, Real.pi_pos]) (by linarith [hs.1])
  obtain ⟨b1, b2⟩ := one_lt_add_of_sq_add_sq (neg_pos.2 hc) (neg_pos.2 hsn)
    (by rw [neg_sq, neg_sq]; exact Real.cos_sq_add_sin_sq s)
  have hOX : ((G.X i : ℕ) : ℝ) - (G.O i : ℕ) ≠ 0 := by
    intro h0
    apply G.O_ne_X i
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.1 h0).symm
  rw [abs_le] at hw
  refine ⟨?_, ?_, ?_⟩
  · have key : G.roundCurve i s 0 - ((G.next i : ℕ) + 1 / 2) =
        (((G.next i : ℕ) : ℝ) - (i : ℕ)) / 2 * (-Real.cos s + -Real.sin s - 1) := by
      rw [roundCurve_apply_zero]
      ring
    have h1 := mul_nonneg (sub_nonneg.2 hw.1) (sub_pos.2 b1).le
    have h2 := mul_nonneg (sub_nonneg.2 hw.2) (sub_pos.2 b1).le
    rw [key, abs_lt]
    constructor <;> linarith
  · rw [(hasDerivAt_roundCurve_one G i s).deriv]
    have h1 := mul_pos (mul_self_pos.2 hOX) (add_pos (neg_pos.2 hsn) (neg_pos.2 hc))
    linarith
  · rw [roundCurve_apply_two, Real.sin_two_mul]
    have := mul_pos (neg_pos.2 hsn) (neg_pos.2 hc)
    linarith

/-- The round curve on the last quarter of the parameter interval: below the plane, near the
horizontal line of the row of the `X` of column `i`, from the side of the column after `i` to the
side of column `i`. -/
theorem roundCurve_quarter_three (G : Diagram n) (i : Fin n)
    (hh : |((G.X i : ℕ) : ℝ) - (G.O i : ℕ)| ≤ 2) {s : ℝ}
    (hs : s ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    |G.roundCurve i s 1 - ((G.X i : ℕ) + 1 / 2)| < 1 / 2 ∧
      0 < (((i : ℕ) : ℝ) - (G.next i : ℕ)) * deriv (fun t => G.roundCurve i t 0) s ∧
      G.roundCurve i s 2 < 0 := by
  have hc : 0 < Real.cos s := by
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩
  have hsn : Real.sin s < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs.1, Real.pi_pos])
  obtain ⟨b1, b2⟩ := one_lt_add_of_sq_add_sq hc (neg_pos.2 hsn)
    (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq s)
  have hne : ((i : ℕ) : ℝ) - (G.next i : ℕ) ≠ 0 := by
    intro h0
    apply G.next_ne i
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.1 h0).symm
  rw [abs_le] at hh
  refine ⟨?_, ?_, ?_⟩
  · have key : G.roundCurve i s 1 - ((G.X i : ℕ) + 1 / 2) =
        (((G.X i : ℕ) : ℝ) - (G.O i : ℕ)) / 2 * (Real.cos s + -Real.sin s - 1) := by
      rw [roundCurve_apply_one]
      ring
    have h1 := mul_nonneg (sub_nonneg.2 hh.1) (sub_pos.2 b1).le
    have h2 := mul_nonneg (sub_nonneg.2 hh.2) (sub_pos.2 b1).le
    rw [key, abs_lt]
    constructor <;> linarith
  · rw [(hasDerivAt_roundCurve_zero G i s).deriv]
    have h1 := mul_pos (mul_self_pos.2 hne) (add_pos hc (neg_pos.2 hsn))
    linarith
  · rw [roundCurve_apply_two, Real.sin_two_mul]
    have := mul_pos (neg_pos.2 hsn) hc
    linarith

/-- **The round curve is near grid position.**  Along a component with two columns, whose four
decorated squares are at most two columns and two rows apart, the round curve is near grid
position. -/
theorem isNearGridCurve_roundCurve (G : Diagram n) (i : Fin n)
    (hp : Function.minimalPeriod G.next i = 2)
    (hw : |((G.next i : ℕ) : ℝ) - (i : ℕ)| ≤ 2) (hh : |((G.X i : ℕ) : ℝ) - (G.O i : ℕ)| ≤ 2) :
    G.IsNearGridCurve i (G.roundCurve i) := by
  have hnn : G.next (G.next i) = i := by
    have h := Function.isPeriodicPt_minimalPeriod G.next i
    rw [hp] at h
    exact h
  have hO : G.O (G.next i) = G.X i := by
    have h := X_next G (G.next i)
    rw [hnn] at h
    exact h.symm
  have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  apply isNearGridCurve_of_periodic (periodic_roundCurve G i)
  intro q hq0 hq1
  rw [hp] at hq1
  have hq : q = 0 ∨ q = 1 := by
    have : q < 2 := by exact_mod_cast hq1
    omega
  have he : Real.pi / ((Function.minimalPeriod G.next i : ℕ) : ℝ) = Real.pi / 2 := by
    rw [hp]
    norm_num
  unfold IsNearGridCurveAt
  rw [he]
  rcases hq with rfl | rfl
  · have c0 : (G.next ^ (0 : ℤ)) i = i := by simp
    have c1 : (G.next ^ ((0 : ℤ) + 1)) i = G.next i := by simp
    have t0 : 2 * ((0 : ℤ) : ℝ) * (Real.pi / 2) = 0 := by push_cast; ring
    have t1 : (2 * ((0 : ℤ) : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 := by push_cast; ring
    have t2 : (2 * ((0 : ℤ) : ℝ) + 2) * (Real.pi / 2) = Real.pi := by push_cast; ring
    rw [c0, c1, t0, t1, t2]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [roundCurve_apply_zero, Real.cos_zero, Real.sin_zero]
      ring
    · rw [roundCurve_apply_one, Real.cos_zero, Real.sin_zero]
      ring
    · rw [roundCurve_apply_two, mul_zero, Real.sin_zero]
    · rw [roundCurve_apply_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · rw [roundCurve_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · rw [roundCurve_apply_two, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sin_pi]
    · exact fun s hs => roundCurve_quarter_zero G i hw hs
    · exact fun s hs => roundCurve_quarter_one G i hh hs
  · have c0 : (G.next ^ (1 : ℤ)) i = G.next i := by simp
    have c1 : (G.next ^ ((1 : ℤ) + 1)) i = i := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num, zpow_two, Equiv.Perm.mul_apply, hnn]
    have t0 : 2 * ((1 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
    have t1 : (2 * ((1 : ℤ) : ℝ) + 1) * (Real.pi / 2) = 3 * Real.pi / 2 := by push_cast; ring
    have t2 : (2 * ((1 : ℤ) : ℝ) + 2) * (Real.pi / 2) = 2 * Real.pi := by push_cast; ring
    rw [c0, c1, t0, t1, t2, X_next, hO]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [roundCurve_apply_zero, Real.cos_pi, Real.sin_pi]
      ring
    · rw [roundCurve_apply_one, Real.cos_pi, Real.sin_pi]
      ring
    · rw [roundCurve_apply_two, Real.sin_two_pi]
    · rw [roundCurve_apply_zero, h32, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    · rw [roundCurve_apply_one, h32, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    · rw [roundCurve_apply_two, show 2 * (3 * Real.pi / 2) = ((3 : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_nat_mul_pi]
    · exact fun s hs => roundCurve_quarter_two G i hw hs
    · exact fun s hs => roundCurve_quarter_three G i hh hs

/-- The height of the round curve has nonzero derivative at the multiples of `π / 2`. -/
theorem deriv_roundCurve_two_ne_zero (G : Diagram n) (i : Fin n) (m : ℤ) :
    deriv (fun t => G.roundCurve i t 2) (m * (Real.pi / 2)) ≠ 0 := by
  rw [(hasDerivAt_roundCurve_two G i _).deriv,
    show 2 * ((m : ℝ) * (Real.pi / 2)) = m * Real.pi by ring, Real.cos_int_mul_pi]
  exact mul_ne_zero two_ne_zero (zpow_ne_zero _ (by norm_num))

/-- The length of a part of the parameter interval along a component with two columns. -/
theorem partLength_eq_of_minimalPeriod_eq_two {G : Diagram n} {i : Fin n}
    (hp : Function.minimalPeriod G.next i = 2) :
    Real.pi / ((Function.minimalPeriod G.next i : ℕ) : ℝ) = Real.pi / 2 := by
  rw [hp]
  norm_num

/-- A column that the link reaches again after two steps lies on a component with two
columns. -/
theorem minimalPeriod_eq_two (G : Diagram n) {i : Fin n} (h : G.next (G.next i) = i) :
    Function.minimalPeriod G.next i = 2 :=
  Function.minimalPeriod_eq_prime (p := 2) h (G.next_ne i)

/-- The round link of a grid diagram all of whose components have two columns, the four decorated
squares of each component being at most two columns and two rows apart: its `k`-th component is
the round curve through the column `start k`. -/
noncomputable def roundLink (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start))
    (hp : ∀ k, Function.minimalPeriod G.next (start k) = 2)
    (hw : ∀ k, |((G.next (start k) : ℕ) : ℝ) - (start k : ℕ)| ≤ 2)
    (hh : ∀ k, |((G.X (start k) : ℕ) : ℝ) - (G.O (start k) : ℕ)| ≤ 2) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l :=
  Knot.Link.ofContDiff (fun k => G.roundCurve (start k))
    (fun k => contDiff_roundCurve G (start k)) (fun k => periodic_roundCurve G (start k))
    (fun k s => (isNearGridCurve_roundCurve G (start k) (hp k) (hw k) (hh k)).deriv_ne_zero
      ((contDiff_roundCurve G (start k)).differentiable (by simp))
      (fun m => by
        rw [partLength_eq_of_minimalPeriod_eq_two (hp k)]
        exact deriv_roundCurve_two_ne_zero G (start k) m) s)
    (fun _ _ _ _ h => injective_of_isNearGridCurve hstart
      (fun k => isNearGridCurve_roundCurve G (start k) (hp k) (hw k) (hh k))
      (fun k => (contDiff_roundCurve G (start k)).continuous)
      (fun k => periodic_roundCurve G (start k)) h)

/-- **The standard link of a grid diagram with components of two columns is isotopic to its round
link**: the segment between them consists of links near grid position. -/
theorem isotopic_gridLink_roundLink (G : Diagram n) (start : Fin l → Fin n)
    (hstart : Function.Injective (G.comp ∘ start))
    (hp : ∀ k, Function.minimalPeriod G.next (start k) = 2)
    (hw : ∀ k, |((G.next (start k) : ℕ) : ℝ) - (start k : ℕ)| ≤ 2)
    (hh : ∀ k, |((G.X (start k) : ℕ) : ℝ) - (G.O (start k) : ℕ)| ≤ 2) :
    (G.gridLink start hstart).IsotopicB (G.roundLink start hstart hp hw hh) :=
  isotopic_of_isNearGridCurve hstart (isNearGridCurve_gridLink G start hstart)
    (fun k => isNearGridCurve_roundCurve G (start k) (hp k) (hw k) (hh k))
    (fun k m => by
      rw [partLength_eq_of_minimalPeriod_eq_two (hp k)]
      exact deriv_roundCurve_two_ne_zero G (start k) m)

end Diagram

end Grid
