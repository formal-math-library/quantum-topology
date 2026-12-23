/-
Closed curves of the punctured plane.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Closed curves of the punctured plane

The punctured plane `ℂ ∖ {0}` retracts radially onto the closed unit disc without its centre,
which is closed in it.  Hence every closed curve of the punctured plane is freely homotopic to
one in this punctured disc.  The class of the unit circle in the fundamental group is not
trivial: the radial projection onto the unit circle sends it to a generator.
-/

open Topology Metric unitInterval

namespace FundamentalGroup

/-- The inclusion of the closed unit disc without its centre in the punctured plane. -/
def puncturedDiscToPlane (z : ↥(closedBall (0 : ℂ) 1 \ {0})) : {z : ℂ // z ≠ 0} :=
  ⟨z, z.2.2⟩

/-- The image of the punctured closed unit disc in the punctured plane: the points of norm at
most one. -/
theorem range_puncturedDiscToPlane :
    Set.range puncturedDiscToPlane = {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ ≤ 1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_closedBall_zero_iff.1 z.2.1
  · intro hx
    exact ⟨⟨x, mem_closedBall_zero_iff.2 hx, x.2⟩, rfl⟩

/-- The punctured closed unit disc is closed in the punctured plane. -/
theorem isClosedEmbedding_puncturedDiscToPlane : IsClosedEmbedding puncturedDiscToPlane := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal, ?_⟩
  rw [range_puncturedDiscToPlane]
  exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const

/-- The denominator of the radial homotopy is positive. -/
theorem shrinkPlane_den_pos (t : I) (z : ℂ) : 0 < 1 - (t : ℝ) + t * max 1 ‖z‖ := by
  have h0 := t.2.1
  have h1 := t.2.2
  have hm := le_max_left 1 ‖z‖
  nlinarith

/-- The formula of the radial homotopy is continuous. -/
theorem continuous_shrinkPlane_aux : Continuous fun p : I × {z : ℂ // z ≠ 0} =>
    (p.2 : ℂ) / ((1 - (p.1 : ℝ) + p.1 * max 1 ‖(p.2 : ℂ)‖ : ℝ) : ℂ) := by
  have h1 : Continuous fun p : I × {z : ℂ // z ≠ 0} => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous fun p : I × {z : ℂ // z ≠ 0} => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h3 : Continuous fun p : I × {z : ℂ // z ≠ 0} =>
      1 - (p.1 : ℝ) + p.1 * max 1 ‖(p.2 : ℂ)‖ :=
    (continuous_const.sub h2).add (h2.mul (continuous_const.max h1.norm))
  exact h1.div (Complex.continuous_ofReal.comp h3) fun p =>
    Complex.ofReal_ne_zero.2 (shrinkPlane_den_pos p.1 p.2).ne'

/-- The radial homotopy of the punctured plane: `(t, z) ↦ z / (1 - t + t max(1, ‖z‖))`, from the
identity to the radial retraction onto the punctured closed unit disc. -/
noncomputable def shrinkPlane : C(I × {z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0}) where
  toFun p := ⟨(p.2 : ℂ) / ((1 - (p.1 : ℝ) + p.1 * max 1 ‖(p.2 : ℂ)‖ : ℝ) : ℂ),
    div_ne_zero p.2.2 (Complex.ofReal_ne_zero.2 (shrinkPlane_den_pos p.1 p.2).ne')⟩
  continuous_toFun := continuous_shrinkPlane_aux.subtype_mk _

/-- Every closed curve of the punctured plane is freely homotopic to one in the punctured closed
unit disc. -/
theorem exists_homotopic_range_puncturedDiscToPlane (c : C(Circle, {z : ℂ // z ≠ 0})) :
    ∃ c' : C(Circle, {z : ℂ // z ≠ 0}), (∀ z, c' z ∈ Set.range puncturedDiscToPlane) ∧
      c.Homotopic c' := by
  let ρ : C({z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => shrinkPlane (1, z), shrinkPlane.continuous.comp (by fun_prop)⟩
  have hρ : (ContinuousMap.id {z : ℂ // z ≠ 0}).Homotopic ρ := by
    refine ⟨⟨shrinkPlane, fun z => Subtype.ext ?_, fun z => rfl⟩⟩
    show (z : ℂ) / ((1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * max 1 ‖(z : ℂ)‖ : ℝ) : ℂ) = z
    simp
  refine ⟨ρ.comp c, fun z => ?_, ?_⟩
  · rw [range_puncturedDiscToPlane]
    show ‖(c z : ℂ) / ((1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * max 1 ‖(c z : ℂ)‖ : ℝ) : ℂ)‖ ≤ 1
    have hpos : (0 : ℝ) < max 1 ‖(c z : ℂ)‖ := lt_max_of_lt_left one_pos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Set.Icc.coe_one, sub_self, zero_add,
      one_mul, abs_of_pos hpos]
    exact (div_le_one hpos).2 (le_max_right _ _)
  · have h := ContinuousMap.Homotopic.comp hρ (ContinuousMap.Homotopic.refl c)
    rwa [ContinuousMap.id_comp] at h

/-- The unit circle, as a closed curve of the punctured plane. -/
def unitCirclePlane : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun w => ⟨w, Circle.coe_ne_zero w⟩, by fun_prop⟩

/-- The radial projection of the punctured plane onto the unit circle. -/
noncomputable def radialPlane : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 z.2)⟩
  continuous_toFun := by
    have h1 : Continuous fun z : {z : ℂ // z ≠ 0} => (z : ℂ) := continuous_subtype_val
    exact (h1.div (Complex.continuous_ofReal.comp h1.norm) fun z =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)).subtype_mk _

/-- The radial projection restricts to the identity of the unit circle. -/
theorem radialPlane_unitCirclePlane (w : Circle) : radialPlane (unitCirclePlane w) = w := by
  refine Circle.ext ?_
  show (w : ℂ) / (‖(w : ℂ)‖ : ℂ) = w
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The class of the unit circle in the fundamental group of the punctured plane is not
trivial. -/
theorem circleClass_unitCirclePlane_ne_one : circleClass unitCirclePlane ≠ 1 := by
  intro h
  have h1 := Circle.fundamentalGroupEquiv_map_eq_ofAdd_one radialPlane
    (circleLoop unitCirclePlane) 0 (fun t => by
      rw [zero_add]
      exact radialPlane_unitCirclePlane _)
  have h2 : fromPath (Path.Homotopic.Quotient.mk (circleLoop unitCirclePlane)) = 1 := h
  rw [h2, map_one (map radialPlane _), map_one (Circle.fundamentalGroupEquiv _)] at h1
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h1).symm

end FundamentalGroup
