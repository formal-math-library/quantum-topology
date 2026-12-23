/-
The columns met along a component of a planar grid diagram, and the standard closed curve along
the component.
-/
import Canon.Grid.Diagram
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Columns along a component of a grid diagram, and the standard curve

The oriented link drawn by a planar grid diagram `G` passes from the decorations of the column `i`
to those of the column `G.next i`.  The first part of this file collects the elementary facts
about the sequence `q ↦ (G.next ^ q) i` of the columns met from a column `i`: it is periodic, its
period is the number of columns on the component of `i`, and consecutive columns are joined by a
horizontal segment.

The second part defines, for every column `i`, an explicit smooth closed curve
`Grid.Diagram.gridCurve G i` that runs through the component of `i` in the picture of `G`: its
first two coordinates are staircase functions that stop at the centres of the decorated squares,
and its height is a sine with one arch over each vertical segment and one arch under each
horizontal one.  The parameter interval of length `2π` is cut into `2p` parts of length `π / p`,
where `p` is the number of columns of the component; the results describe the curve on each part.

## Main definitions and results

* `Grid.Diagram.zpow_apply_eq_iff`: two steps reach the same column exactly when they differ by a
  multiple of the period.
* `Grid.Diagram.X_zpow`: the `X` of a column lies in the row of the `O` of the previous column.
* `Grid.Diagram.exists_start`: one column may be chosen on each component.
* `Grid.Diagram.gridCurve`: the standard curve through the component of a column.
* `Grid.Diagram.contDiff_gridCurve`, `Grid.Diagram.periodic_gridCurve`: it is smooth and closed.
* `Grid.Diagram.gridCurve_apply_zero`, `Grid.Diagram.gridCurve_deriv_one_pos`,
  `Grid.Diagram.gridCurve_apply_two_pos`: on the parts of even number it runs above a vertical
  segment, from the `X` to the `O`.
* `Grid.Diagram.gridCurve_apply_one`, `Grid.Diagram.gridCurve_deriv_zero_pos`,
  `Grid.Diagram.gridCurve_apply_two_neg`: on the parts of odd number it runs below a horizontal
  segment, from the `O` to the `X`.
-/

open scoped ContDiff

namespace Grid

namespace Diagram

variable {n : ℕ}

/-! ### The columns met along a component -/

/-- Every point of a finite set has a positive period under a permutation. -/
theorem minimalPeriod_pos (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    0 < Function.minimalPeriod σ i :=
  Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts σ.injective i)

/-- Two integer powers of a permutation agree at a point exactly when the exponents differ by a
multiple of the period of the point. -/
theorem zpow_apply_eq_iff (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : ℤ) :
    (σ ^ a) i = (σ ^ b) i ↔ (Function.minimalPeriod σ i : ℤ) ∣ a - b := by
  have h1 : (σ ^ (a - b)) i = i ↔ (Function.minimalPeriod σ i : ℤ) ∣ a - b :=
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := i) (n := a - b)
  rw [← h1, zpow_sub, Equiv.Perm.mul_apply]
  constructor
  · intro h
    have h2 : (σ ^ b)⁻¹ ((σ ^ b) i) = i := by simp
    rw [← h] at h2
    have h3 : (σ ^ b)⁻¹ ((σ ^ a) i) = (σ ^ a) ((σ ^ b)⁻¹ i) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
      congr 1
      rw [← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
    rw [← h3]
    exact h2
  · intro h
    have h3 : (σ ^ a) ((σ ^ b)⁻¹ i) = (σ ^ b)⁻¹ ((σ ^ a) i) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
      congr 1
      rw [← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
    rw [h3] at h
    have h4 := congrArg (σ ^ b) h
    simpa using h4

/-- The `X` of the column that follows column `i` along the link lies in the row of the `O` of
column `i`. -/
theorem X_next (G : Diagram n) (i : Fin n) : G.X (G.next i) = G.O i := by
  simp [next]

/-- The column reached after `q + 1` steps along the link is the one that follows the column
reached after `q` steps. -/
theorem next_zpow_add_one (G : Diagram n) (q : ℤ) (i : Fin n) :
    (G.next ^ (q + 1)) i = G.next ((G.next ^ q) i) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Consecutive columns along the link are different. -/
theorem zpow_add_one_ne (G : Diagram n) (q : ℤ) (i : Fin n) :
    (G.next ^ (q + 1)) i ≠ (G.next ^ q) i := by
  rw [next_zpow_add_one]
  exact G.next_ne _

/-- The row of the `X` of the column reached after `q` steps is the row of the `O` of the column
reached after `q - 1` steps. -/
theorem X_zpow (G : Diagram n) (q : ℤ) (i : Fin n) :
    G.X ((G.next ^ q) i) = G.O ((G.next ^ (q - 1)) i) := by
  have h := next_zpow_add_one G (q - 1) i
  rw [sub_add_cancel] at h
  rw [h, X_next]

/-- All the columns reached from column `i` along the link lie on the component of column `i`. -/
theorem comp_zpow (G : Diagram n) (q : ℤ) (i : Fin n) : G.comp ((G.next ^ q) i) = G.comp i :=
  G.comp_eq_comp_iff.2 (Equiv.Perm.SameCycle.symm ⟨q, rfl⟩)

/-- The columns met along a component repeat after as many steps as the component has columns. -/
theorem zpow_add_minimalPeriod (G : Diagram n) (i : Fin n) (q : ℤ) :
    (G.next ^ (q + (Function.minimalPeriod G.next i : ℤ))) i = (G.next ^ q) i :=
  (zpow_apply_eq_iff G.next i _ _).2 ⟨1, by ring⟩

/-- The length `π / p` of a part of the parameter interval is positive. -/
theorem partLength_pos (G : Diagram n) (i : Fin n) :
    0 < Real.pi / (Function.minimalPeriod G.next i : ℝ) :=
  div_pos Real.pi_pos (Nat.cast_pos.2 (minimalPeriod_pos G.next i))

/-- As many steps as the component has columns make up the whole parameter interval. -/
theorem two_mul_sub_mul_partLength (G : Diagram n) (i : Fin n) {q q' j : ℤ}
    (hj : q - q' = Function.minimalPeriod G.next i * j) :
    2 * ((q : ℝ) - q') * (Real.pi / Function.minimalPeriod G.next i) = j * (2 * Real.pi) := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have hj' : (q : ℝ) - q' = Function.minimalPeriod G.next i * j := by exact_mod_cast hj
  rw [hj']
  field_simp

/-- Columns of the same component have the same period. -/
theorem minimalPeriod_zpow (G : Diagram n) (q : ℤ) (i : Fin n) :
    Function.minimalPeriod G.next ((G.next ^ q) i) = Function.minimalPeriod G.next i := by
  have key : ∀ (q : ℤ) (m : ℕ) (j : Fin n), Function.IsPeriodicPt G.next m j →
      Function.IsPeriodicPt G.next m ((G.next ^ q) j) := by
    intro q m j hj
    have h1 : ∀ x, G.next^[m] x = (G.next ^ (m : ℤ)) x := by
      intro x
      rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]
    show G.next^[m] ((G.next ^ q) j) = (G.next ^ q) j
    rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply, ← h1]
    exact congrArg _ hj
  apply Nat.dvd_antisymm
  · exact (key q _ i (Function.isPeriodicPt_minimalPeriod G.next i)).minimalPeriod_dvd
  · have h2 := key (-q) _ _ (Function.isPeriodicPt_minimalPeriod G.next ((G.next ^ q) i))
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at h2
    exact h2.minimalPeriod_dvd

/-- Every grid diagram admits a choice of one starting column on each of its components. -/
theorem exists_start (G : Diagram n) :
    ∃ start : Fin (Fintype.card G.Component) → Fin n, Function.Bijective (G.comp ∘ start) := by
  refine ⟨fun k => Function.surjInv G.comp_surjective ((Fintype.equivFin G.Component).symm k), ?_⟩
  have h : G.comp ∘ (fun k => Function.surjInv G.comp_surjective
      ((Fintype.equivFin G.Component).symm k)) = (Fintype.equivFin G.Component).symm := by
    funext k
    exact Function.surjInv_eq G.comp_surjective _
  rw [h]
  exact (Fintype.equivFin G.Component).symm.bijective

/-! ### The standard curve -/

/-- The standard closed curve in `ℝ³` that runs through the component of the column `i` in the
picture of the grid diagram `G`, starting at the `X` of column `i`: its projection to the plane
moves along the vertical and horizontal segments, stopping at the centres of the decorated
squares, and its height is `sin (p s)`, where `p` is the number of columns of the component. -/
noncomputable def gridCurve (G : Diagram n) (i : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + Real.stair (fun q => (((G.next ^ q) i : ℕ) : ℝ))
      (s / (Real.pi / Function.minimalPeriod G.next i)),
    1 / 2 + Real.stair (fun q => ((G.X ((G.next ^ q) i) : ℕ) : ℝ))
      (s / (Real.pi / Function.minimalPeriod G.next i) + 1),
    Real.sin (Function.minimalPeriod G.next i * s)]

/-- The standard curve is smooth. -/
theorem contDiff_gridCurve (G : Diagram n) (i : Fin n) : ContDiff ℝ ∞ (G.gridCurve i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add ((Real.contDiff_stair _).comp (contDiff_id.div_const _))
  · exact contDiff_const.add
      ((Real.contDiff_stair _).comp ((contDiff_id.div_const _).add contDiff_const))
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The standard curve has period `2π`. -/
theorem periodic_gridCurve (G : Diagram n) (i : Fin n) :
    Function.Periodic (G.gridCurve i) (2 * Real.pi) := by
  intro s
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have h1 : (s + 2 * Real.pi) / (Real.pi / Function.minimalPeriod G.next i) =
      s / (Real.pi / Function.minimalPeriod G.next i) +
        2 * ((Function.minimalPeriod G.next i : ℤ) : ℝ) := by
    push_cast
    field_simp
  have h2 : s / (Real.pi / Function.minimalPeriod G.next i) +
      2 * ((Function.minimalPeriod G.next i : ℤ) : ℝ) + 1 =
      s / (Real.pi / Function.minimalPeriod G.next i) + 1 +
        2 * ((Function.minimalPeriod G.next i : ℤ) : ℝ) := by
    ring
  have h3 : (Function.minimalPeriod G.next i : ℝ) * (s + 2 * Real.pi) =
      Function.minimalPeriod G.next i * s + Function.minimalPeriod G.next i * (2 * Real.pi) := by
    ring
  simp only [gridCurve]
  rw [h1, h2, h3, Real.sin_add_nat_mul_two_pi,
    Real.stair_add _ (fun q => by rw [zpow_add_minimalPeriod]),
    Real.stair_add _ (fun q => by rw [zpow_add_minimalPeriod])]

/-- The standard curve through the `m`-th column after `i` along the link is the standard curve
through `i`, run from `2m` parts later. -/
theorem gridCurve_zpow (G : Diagram n) (m : ℤ) (i : Fin n) (s : ℝ) :
    G.gridCurve ((G.next ^ m) i) s =
      G.gridCurve i (s + 2 * m * (Real.pi / Function.minimalPeriod G.next i)) := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have h1 : (s + 2 * m * (Real.pi / Function.minimalPeriod G.next i)) /
      (Real.pi / Function.minimalPeriod G.next i) =
      s / (Real.pi / Function.minimalPeriod G.next i) + 2 * (m : ℝ) := by
    field_simp
  have h2 : s / (Real.pi / Function.minimalPeriod G.next i) + 2 * (m : ℝ) + 1 =
      s / (Real.pi / Function.minimalPeriod G.next i) + 1 + 2 * (m : ℝ) := by
    ring
  have h3 : (Function.minimalPeriod G.next i : ℝ) *
      (s + 2 * m * (Real.pi / Function.minimalPeriod G.next i)) =
      Function.minimalPeriod G.next i * s + m * (2 * Real.pi) := by
    field_simp
  have hz : ∀ q : ℤ, (G.next ^ q) ((G.next ^ m) i) = (G.next ^ (q + m)) i := fun q => by
    rw [zpow_add, Equiv.Perm.mul_apply]
  simp only [gridCurve, minimalPeriod_zpow, hz]
  rw [h1, h2, h3, Real.sin_add_int_mul_two_pi, ← Real.stair_shift, ← Real.stair_shift]

/-- The height of the standard curve is `sin (p s)`. -/
theorem gridCurve_apply_two (G : Diagram n) (i : Fin n) (s : ℝ) :
    G.gridCurve i s 2 = Real.sin (Function.minimalPeriod G.next i * s) := rfl

/-- The product of the number of columns of the component and of the parameter `s` is `π` times
the number of parts run through up to `s`. -/
theorem minimalPeriod_mul (G : Diagram n) (i : Fin n) (s : ℝ) :
    (Function.minimalPeriod G.next i : ℝ) * s =
      s / (Real.pi / Function.minimalPeriod G.next i) * Real.pi := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  field_simp

/-- On the part number `2q` the standard curve stays above the vertical line through the centres
of the squares of the `q`-th column after `i`. -/
theorem gridCurve_apply_zero (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) :
    G.gridCurve i s 0 = ((G.next ^ q) i : ℕ) + 1 / 2 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) ≤ s / e := (le_div_iff₀ he).2 hs.1
  have h2 : s / e ≤ 2 * q + 1 := (div_le_iff₀ he).2 hs.2
  show 1 / 2 + Real.stair (fun q => (((G.next ^ q) i : ℕ) : ℝ)) (s / e) = _
  rw [Real.stair_of_mem_Icc _ h1 h2]
  ring

/-- On the part number `2q + 1` the standard curve stays below the horizontal line through the
centres of the squares of the row of the `O` of the `q`-th column after `i`. -/
theorem gridCurve_apply_one (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) :
    G.gridCurve i s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) + 1 ≤ s / e := (le_div_iff₀ he).2 hs.1
  have h2 : s / e ≤ 2 * q + 2 := (div_le_iff₀ he).2 hs.2
  show 1 / 2 + Real.stair (fun q => ((G.X ((G.next ^ q) i) : ℕ) : ℝ)) (s / e + 1) = _
  rw [Real.stair_of_mem_Icc _ (q := q + 1) (by push_cast; linarith) (by push_cast; linarith),
    X_zpow G (q + 1), add_sub_cancel_right]
  ring

/-- On the part number `2q` the second coordinate of the standard curve moves with nonzero
velocity from the row of the `X` to the row of the `O` of the `q`-th column after `i`. -/
theorem gridCurve_deriv_one_pos (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) :
    0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
      deriv (fun t => G.gridCurve i t 1) s := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 1 := (div_lt_iff₀ he).2 hs.2
  have hd : HasDerivAt (fun t => G.gridCurve i t 1)
      ((((G.X ((G.next ^ (q + 1)) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv Real.smoothTransition (s / e + 1 - 2 * q - 1) * (1 / e)) s := by
    have h3 := Real.hasDerivAt_stair (fun q => ((G.X ((G.next ^ q) i) : ℕ) : ℝ))
      (q := q) (τ := s / e + 1) (by linarith) (by linarith)
    have h4 : HasDerivAt (fun t : ℝ => t / e + 1) (1 / e) s :=
      ((hasDerivAt_id s).div_const e).add_const 1
    exact (h3.comp s h4).const_add (1 / 2)
  rw [hd.deriv, X_zpow G (q + 1), add_sub_cancel_right]
  have hne : ((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ) ≠ 0 := by
    intro h0
    apply G.O_ne_X ((G.next ^ q) i)
    apply Fin.ext
    have h5 := sub_eq_zero.1 h0
    exact_mod_cast h5
  have hS : 0 < deriv Real.smoothTransition (s / e + 1 - 2 * q - 1) :=
    Real.deriv_smoothTransition_pos (by linarith) (by linarith)
  have h6 := mul_pos (mul_pos (mul_self_pos.2 hne) hS) (one_div_pos.2 he)
  linarith

/-- On the part number `2q` the standard curve is above the plane. -/
theorem gridCurve_apply_two_pos (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))) :
    0 < G.gridCurve i s 2 := by
  have he := partLength_pos G i
  rw [gridCurve_apply_two, minimalPeriod_mul]
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 1 := (div_lt_iff₀ he).2 hs.2
  rw [← Real.sin_sub_int_mul_two_pi _ q]
  apply Real.sin_pos_of_pos_of_lt_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- On the part number `2q + 1` the first coordinate of the standard curve moves with nonzero
velocity from the `q`-th column after `i` to the next one. -/
theorem gridCurve_deriv_zero_pos (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) :
    0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
      deriv (fun t => G.gridCurve i t 0) s := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) + 1 < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 2 := (div_lt_iff₀ he).2 hs.2
  have hd : HasDerivAt (fun t => G.gridCurve i t 0)
      (((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
        deriv Real.smoothTransition (s / e - 2 * q - 1) * (1 / e)) s := by
    have h3 := Real.hasDerivAt_stair (fun q => (((G.next ^ q) i : ℕ) : ℝ))
      (q := q) (τ := s / e) (by linarith) (by linarith)
    have h4 : HasDerivAt (fun t : ℝ => t / e) (1 / e) s := (hasDerivAt_id s).div_const e
    exact (h3.comp s h4).const_add (1 / 2)
  rw [hd.deriv]
  have hne : (((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ) ≠ 0 := by
    intro h0
    apply zpow_add_one_ne G q i
    apply Fin.ext
    have h5 := sub_eq_zero.1 h0
    exact_mod_cast h5
  have hS : 0 < deriv Real.smoothTransition (s / e - 2 * q - 1) :=
    Real.deriv_smoothTransition_pos (by linarith) (by linarith)
  have h6 := mul_pos (mul_pos (mul_self_pos.2 hne) hS) (one_div_pos.2 he)
  linarith

/-- On the part number `2q + 1` the standard curve is below the plane. -/
theorem gridCurve_apply_two_neg (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i))) :
    G.gridCurve i s 2 < 0 := by
  have he := partLength_pos G i
  rw [gridCurve_apply_two, minimalPeriod_mul]
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) + 1 < s / e := (lt_div_iff₀ he).2 hs.1
  have h2 : s / e < 2 * q + 2 := (div_lt_iff₀ he).2 hs.2
  rw [← Real.sin_sub_int_mul_two_pi _ (q + 1)]
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · push_cast
    nlinarith [Real.pi_pos]
  · push_cast
    nlinarith [Real.pi_pos]

/-- In the middle of the part number `2q + 1` the standard curve is below the middle of the
horizontal segment from the `q`-th column after `i` to the next one. -/
theorem gridCurve_apply_zero_mid (G : Diagram n) (i : Fin n) (q : ℤ) :
    G.gridCurve i ((2 * q + 3 / 2) * (Real.pi / Function.minimalPeriod G.next i)) 0 =
      ((((G.next ^ q) i : ℕ) : ℝ) + ((G.next ^ (q + 1)) i : ℕ)) / 2 + 1 / 2 := by
  have he := partLength_pos G i
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : (2 * (q : ℝ) + 3 / 2) * e / e = 2 * q + 3 / 2 := mul_div_cancel_right₀ _ he.ne'
  show 1 / 2 + Real.stair (fun q => (((G.next ^ q) i : ℕ) : ℝ)) ((2 * q + 3 / 2) * e / e) = _
  rw [h1, Real.stair_eq _ (q := q) (by linarith) (by linarith),
    show (2 * (q : ℝ) + 3 / 2 - 2 * q - 1) = 1 / 2 by ring, Real.smoothTransition_half]
  ring

/-- In the middle of the part number `2q` the standard curve is at height `1`. -/
theorem gridCurve_apply_two_mid (G : Diagram n) (i : Fin n) (q : ℤ) :
    G.gridCurve i ((2 * q + 1 / 2) * (Real.pi / Function.minimalPeriod G.next i)) 2 = 1 := by
  have he := partLength_pos G i
  rw [gridCurve_apply_two, minimalPeriod_mul]
  set e := Real.pi / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : (2 * (q : ℝ) + 1 / 2) * e / e = 2 * q + 1 / 2 := mul_div_cancel_right₀ _ he.ne'
  rw [h1, show (2 * (q : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + q * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

/-- The height of the standard curve has derivative `p cos (p s)`. -/
theorem hasDerivAt_gridCurve_two (G : Diagram n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t => G.gridCurve i t 2)
      (Function.minimalPeriod G.next i * Real.cos (Function.minimalPeriod G.next i * s)) s := by
  have h := (Real.hasDerivAt_sin (Function.minimalPeriod G.next i * s)).comp s
    ((hasDerivAt_id s).const_mul (Function.minimalPeriod G.next i : ℝ))
  rw [mul_one, mul_comm] at h
  exact h

/-- At the corners, the multiples of the length of a part, the height of the standard curve has
nonzero derivative. -/
theorem deriv_gridCurve_two_ne_zero (G : Diagram n) (i : Fin n) (m : ℤ) :
    deriv (fun t => G.gridCurve i t 2) (m * (Real.pi / Function.minimalPeriod G.next i)) ≠ 0 := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  have h1 : (Function.minimalPeriod G.next i : ℝ) *
      (m * (Real.pi / Function.minimalPeriod G.next i)) = m * Real.pi := by
    field_simp
  rw [(hasDerivAt_gridCurve_two G i _).deriv, h1, Real.cos_int_mul_pi]
  exact mul_ne_zero hp (zpow_ne_zero _ (by norm_num))

end Diagram

end Grid
