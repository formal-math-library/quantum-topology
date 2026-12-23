/-
The double of a proper submanifold of the ball is a locally flat submanifold of the sphere.
-/
import Canon.Lemmas.FoxMilnor.Double
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.HalfSpaceChart
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# Flat charts of the double

Let `D` be a proper `k`-dimensional submanifold of the closed unit ball `Bⁿ`: a closed subset
with submanifold charts of type (α) at its points in the open ball and of type (β) at its points
on the boundary sphere.  Its double `FoxMilnor.double n D` in the sphere `Sⁿ` has a chart of type
(α) at every point: at a point off the equator, the fold map is a homeomorphism from the open
hemisphere onto the open ball and carries a chart of `D` to a chart of the double; at a point of
the equator a chart of type (β) of `D`, with values in the closed half-space `y₀ ≥ 0`, is doubled
by the reflection `y₀ ↦ -y₀`, the two halves agreeing on the equator since boundary points go to
the bounding hyperplane.

## Main definitions and results

* `FoxMilnor.upperChart n`: the fold map on the open hemisphere `x₀ > 0`, as a chart of the sphere
  with values in the ball.
* `FoxMilnor.doubleChart Φ`: the double of a chart `Φ` of the ball with values in the closed
  half-space.
* `FoxMilnor.hasFlatChartAt_double`: the double of a proper submanifold of the ball has a chart
  of type (α) at each of its points.
-/

open Metric Set TopManifold

namespace FoxMilnor

variable {n : ℕ}

section Hemisphere

/-- The fold map on the open hemisphere `x₀ > 0`, as a partial homeomorphism from the sphere to
the ball: it maps the open hemisphere homeomorphically onto the open ball. -/
noncomputable def upperChart (n : ℕ) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun := fold n
  invFun := upper n
  source := {x | 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0}
  target := {y | ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1}
  map_source' x hx := by
    have hx0 : 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0 := hx
    have h := zero_sq_add_norm_fold_sq x
    show ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ < 1
    have h1 : ‖(fold n x : EuclideanSpace ℝ (Fin n))‖ ^ 2 < 1 ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
  map_target' y hy := by
    have hy1 : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := hy
    show 0 < (upper n y : EuclideanSpace ℝ (Fin (n + 1))) 0
    rw [upper_zero]
    apply Real.sqrt_pos.2
    nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))]
  left_inv' x hx := upper_fold (le_of_lt hx)
  right_inv' y _ := fold_upper y
  open_source := isOpen_lt continuous_const
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := continuous_fold.continuousOn
  continuousOn_invFun := continuous_upper.continuousOn

/-- The double of a set with a chart of type (α) at a point of the open ball has a chart of
type (α) at the point of the open hemisphere `x₀ > 0` over it. -/
theorem hasFlatChartAt_double_of_pos {k : ℕ} {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0) (h : HasFlatChartAt n k D (fold n x)) :
    HasFlatChartAt n k (double n D) x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine ⟨(upperChart n).trans Φ, ⟨hx, hxs⟩, image_source_inter_eq_of_mem_iff _ _ _ ?_⟩
  rintro x' ⟨-, hx'⟩
  exact mem_iff_of_image_source_inter_eq Φ hΦ hx'

end Hemisphere

section Equator

variable [NeZero n]

/-- The reflection of `ℝⁿ` in the hyperplane `y₀ = 0`. -/
noncomputable def flipZero (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  setZeroth w (-(w 0))

/-- The folding of `ℝⁿ` onto the closed half-space `y₀ ≥ 0`: the coordinate of index `0` is
replaced by its absolute value. -/
noncomputable def absZero (w : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨setZeroth w |w 0|, by rw [setZeroth_apply_zero]; exact abs_nonneg _⟩

theorem flipZero_apply_zero (w : EuclideanSpace ℝ (Fin n)) : flipZero w 0 = -(w 0) :=
  setZeroth_apply_zero _ _

/-- The reflection fixes the hyperplane `y₀ = 0`. -/
theorem flipZero_of_apply_zero_eq {w : EuclideanSpace ℝ (Fin n)} (hw : w 0 = 0) :
    flipZero w = w := by
  unfold flipZero
  rw [hw, neg_zero, ← hw, setZeroth_self]

theorem continuous_flipZero : Continuous (flipZero : EuclideanSpace ℝ (Fin n) → _) :=
  continuous_setZeroth.comp (continuous_id.prodMk
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).neg)

theorem continuous_absZero : Continuous (absZero : EuclideanSpace ℝ (Fin n) → _) :=
  Continuous.subtype_mk (continuous_setZeroth.comp (continuous_id.prodMk
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).abs)) _

/-- The folding fixes the closed half-space. -/
theorem coe_absZero_of_nonneg {w : EuclideanSpace ℝ (Fin n)} (hw : 0 ≤ w 0) :
    (absZero w).1 = w := by
  show setZeroth w |w 0| = w
  rw [abs_of_nonneg hw, setZeroth_self]

/-- The folding fixes the points of the closed half-space. -/
theorem absZero_coe (y : EuclideanHalfSpace n) : absZero y.1 = y :=
  Subtype.ext (coe_absZero_of_nonneg y.2)

/-- The folding is invariant under the reflection. -/
theorem absZero_flipZero (w : EuclideanSpace ℝ (Fin n)) : absZero (flipZero w) = absZero w := by
  apply Subtype.ext
  show setZeroth (flipZero w) |flipZero w 0| = setZeroth w |w 0|
  rw [flipZero_apply_zero, abs_neg]
  unfold flipZero
  rw [setZeroth_setZeroth]

theorem coe_absZero_apply_zero (w : EuclideanSpace ℝ (Fin n)) :
    (absZero w).1 0 = |w 0| :=
  setZeroth_apply_zero _ _

variable (Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  (EuclideanHalfSpace n))

/-- A chart of the ball with values in the closed half-space sends exactly the points of the
boundary sphere to the bounding hyperplane. -/
theorem coe_apply_zero_eq_zero_iff {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hy : y ∈ Φ.source) :
    (Φ y).1 0 = 0 ↔ ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [← mem_boundary_iff_of_mem_source Φ hy, boundary_closedBall]
  rfl

/-- **The double of a half-space chart.**  A chart `Φ` of the ball with values in the closed
half-space `y₀ ≥ 0` gives a chart of the sphere with values in `ℝⁿ`, defined on the preimage of
the domain of `Φ` under the fold map: it is `Φ ∘ fold` on the hemisphere `x₀ ≥ 0` and its
reflection in the hyperplane `y₀ = 0` on the hemisphere `x₀ ≤ 0`. -/
noncomputable def doubleChart :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n)) where
  toFun x := if 0 ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0 then
    (Φ (fold n x)).1 else flipZero (Φ (fold n x)).1
  invFun w := if 0 ≤ w 0 then upper n (Φ.symm (absZero w)) else lower n (Φ.symm (absZero w))
  source := fold n ⁻¹' Φ.source
  target := absZero ⁻¹' Φ.target
  map_source' x hx := by
    have hx' : fold n x ∈ Φ.source := hx
    show absZero _ ∈ Φ.target
    split_ifs
    · rw [absZero_coe]
      exact Φ.map_source hx'
    · rw [absZero_flipZero, absZero_coe]
      exact Φ.map_source hx'
  map_target' w hw := by
    have hw' : absZero w ∈ Φ.target := hw
    show fold n _ ∈ Φ.source
    split_ifs
    · rw [fold_upper]
      exact Φ.map_target hw'
    · rw [fold_lower]
      exact Φ.map_target hw'
  left_inv' x hx := by
    have hx' : fold n x ∈ Φ.source := hx
    by_cases h0 : 0 ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) 0
    · simp only [if_pos h0, if_pos (Φ (fold n x)).2, absZero_coe, Φ.left_inv hx']
      exact upper_fold h0
    · have hlt : (x : EuclideanSpace ℝ (Fin (n + 1))) 0 < 0 := not_le.1 h0
      have hne : (Φ (fold n x)).1 0 ≠ 0 := by
        intro h
        have h1 := (norm_fold_eq_one_iff x).1 ((coe_apply_zero_eq_zero_iff Φ hx').1 h)
        exact hlt.ne h1
      have hpos : 0 < (Φ (fold n x)).1 0 :=
        lt_of_le_of_ne (Φ (fold n x)).2 (Ne.symm hne)
      have hneg : ¬ 0 ≤ flipZero (Φ (fold n x)).1 0 := by
        rw [flipZero_apply_zero]
        linarith
      simp only [if_neg h0, if_neg hneg, absZero_flipZero, absZero_coe, Φ.left_inv hx']
      exact lower_fold hlt.le
  right_inv' w hw := by
    have hw' : absZero w ∈ Φ.target := hw
    by_cases h0 : 0 ≤ w 0
    · have hup : 0 ≤ (upper n (Φ.symm (absZero w)) : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
        rw [upper_zero]
        exact Real.sqrt_nonneg _
      simp only [if_pos h0, if_pos hup, fold_upper, Φ.right_inv hw']
      exact coe_absZero_of_nonneg h0
    · have hlt : w 0 < 0 := not_le.1 h0
      have hne : ‖(Φ.symm (absZero w) : EuclideanSpace ℝ (Fin n))‖ ≠ 1 := by
        intro h
        have h1 := (coe_apply_zero_eq_zero_iff Φ (Φ.map_target hw')).2 h
        rw [Φ.right_inv hw', coe_absZero_apply_zero, abs_eq_zero] at h1
        exact hlt.ne h1
      have hlow : ¬ 0 ≤ (lower n (Φ.symm (absZero w)) : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
        intro h
        have h1 : (lower n (Φ.symm (absZero w)) : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 := by
          refine le_antisymm ?_ h
          rw [lower_zero]
          exact neg_nonpos.2 (Real.sqrt_nonneg _)
        have h2 := (norm_fold_eq_one_iff _).2 h1
        rw [fold_lower] at h2
        exact hne h2
      simp only [if_neg h0, if_neg hlow, fold_lower, Φ.right_inv hw']
      show flipZero (setZeroth w |w 0|) = w
      unfold flipZero
      rw [setZeroth_apply_zero, setZeroth_setZeroth, abs_of_neg hlt, neg_neg, setZeroth_self]
  open_source := Φ.open_source.preimage continuous_fold
  open_target := Φ.open_target.preimage continuous_absZero
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : ↥(fold n ⁻¹' Φ.source) =>
        (Φ (fold n x)).1 :=
      continuous_subtype_val.comp (Φ.continuousOn.comp_continuous
        (continuous_fold.comp continuous_subtype_val) fun x => x.2)
    refine Continuous.if_le hc (continuous_flipZero.comp hc) continuous_const
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_subtype_val.comp continuous_subtype_val)) ?_
    intro x hx0
    have h1 : (Φ (fold n x)).1 0 = 0 :=
      (coe_apply_zero_eq_zero_iff Φ x.2).2 ((norm_fold_eq_one_iff _).2 hx0.symm)
    exact (flipZero_of_apply_zero_eq h1).symm
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : ↥(absZero ⁻¹' Φ.target) => Φ.symm (absZero (w : _)) :=
      Φ.continuousOn_symm.comp_continuous (continuous_absZero.comp continuous_subtype_val)
        fun w => w.2
    refine Continuous.if_le (continuous_upper.comp hc) (continuous_lower.comp hc) continuous_const
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val) ?_
    intro w hw0
    have hw' : absZero (w : EuclideanSpace ℝ (Fin n)) ∈ Φ.target := w.2
    have h1 : (Φ (Φ.symm (absZero (w : EuclideanSpace ℝ (Fin n))))).1 0 = 0 := by
      rw [Φ.right_inv hw', coe_absZero_apply_zero, abs_eq_zero]
      exact hw0.symm
    exact (upper_eq_lower_iff _ _).2
      ⟨rfl, (coe_apply_zero_eq_zero_iff Φ (Φ.map_target hw')).1 h1⟩

/-- The double of a set with a chart of type (β) at a point of the boundary sphere has a chart
of type (α) at the point of the equator over it. -/
theorem hasFlatChartAt_double_of_hasBoundaryChartAt {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (h : HasBoundaryChartAt n k D (fold n x)) : HasFlatChartAt n k (double n D) x := by
  obtain ⟨hk, Φ, hxs, -, hΦ⟩ := h
  refine ⟨doubleChart Φ, hxs, image_source_inter_eq_of_mem_iff _ _ _ ?_⟩
  intro x' hx'
  have hx'' : fold n x' ∈ Φ.source := hx'
  rw [mem_double, mem_iff_of_image_source_inter_eq Φ hΦ hx'']
  show (Φ (fold n x')).1 ∈ coordPlane n k ↔
    (if 0 ≤ (x' : EuclideanSpace ℝ (Fin (n + 1))) 0 then
      (Φ (fold n x')).1 else
      flipZero (Φ (fold n x')).1) ∈ coordPlane n k
  split_ifs
  · exact Iff.rfl
  · exact (setZeroth_mem_coordPlane_iff hk _ _).symm

/-- **The double of a proper submanifold is locally flat.**  If `D` is a proper `k`-dimensional
submanifold of the closed unit ball of `ℝⁿ`, then its double in the unit sphere of `ℝⁿ⁺¹` has a
submanifold chart of type (α) at each of its points. -/
theorem hasFlatChartAt_double {k : ℕ} {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsProperSubmanifold n k D) {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : x ∈ double n D) : HasFlatChartAt n k (double n D) x := by
  have key : ∀ x' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, x' ∈ double n D →
      0 < (x' : EuclideanSpace ℝ (Fin (n + 1))) 0 → HasFlatChartAt n k (double n D) x' := by
    intro x' hx' h0
    refine hasFlatChartAt_double_of_pos h0 ((hD.hasFlatChartAt_iff_notMem_boundary hx').2 ?_)
    rw [boundary_closedBall]
    intro h1
    exact h0.ne' ((norm_fold_eq_one_iff x').1 h1)
  rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin (n + 1))) 0) 0 with h | h | h
  · have h1 := (key (reflect n x) hx (by rw [reflect_zero]; linarith)).image_homeomorph (reflect n)
    have h2 : reflect n '' double n D = double n D := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact hz'
      · intro hz
        exact ⟨reflect n z, hz, reflect_reflect z⟩
    rwa [h2, reflect_reflect] at h1
  · refine hasFlatChartAt_double_of_hasBoundaryChartAt
      ((hD.hasBoundaryChartAt_iff_mem_boundary hx).2 ?_)
    rw [boundary_closedBall]
    exact (norm_fold_eq_one_iff x).2 h
  · exact key x hx h

end Equator

end FoxMilnor
