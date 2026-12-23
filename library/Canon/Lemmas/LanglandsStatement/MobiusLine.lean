import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Möbius line over the periodic functions

Continuous functions on the line that change sign along a period form an invertible module over
those of this period.  Its square is free, but it is not; along the double cover of the circle it
becomes free.

## Main definitions and results

* `LanglandsStatement.MobiusLine.periodic`, `mobius`: the algebra and the line.
* `LanglandsStatement.MobiusLine.square`: its square is free.
* `LanglandsStatement.MobiusLine.span_singleton_ne_top`: no element generates it.
* `LanglandsStatement.MobiusLine.unwind`: its map to the functions on the double cover.
-/

noncomputable section

open scoped TensorProduct

namespace LanglandsStatement.MobiusLine

/-- The continuous functions on the line with period one. -/
def periodic : Subalgebra ℝ C(ℝ, ℝ) where
  carrier := {f | ∀ t, f (t + 1) = f t}
  mul_mem' hf hg t := by simp [hf t, hg t]
  add_mem' hf hg t := by simp [hf t, hg t]
  algebraMap_mem' _ _ := rfl

/-- The continuous functions that change sign along a period. -/
def mobius : Submodule periodic C(ℝ, ℝ) where
  carrier := {f | ∀ t, f (t + 1) = -f t}
  zero_mem' _ := by simp
  add_mem' hf hg t := by simp [hf t, hg t, add_comm]
  smul_mem' r f hf t := by
    change r.1 (t + 1) * f (t + 1) = -(r.1 t * f t)
    rw [r.2 t, hf t, mul_neg]

/-- The cosine of half a turn along a period. -/
def cosine : mobius :=
  ⟨⟨fun t => Real.cos (Real.pi * t), by fun_prop⟩, fun t => by
    change Real.cos (Real.pi * (t + 1)) = -Real.cos (Real.pi * t)
    rw [mul_add, mul_one, Real.cos_add_pi]⟩

/-- The sine of half a turn along a period. -/
def sine : mobius :=
  ⟨⟨fun t => Real.sin (Real.pi * t), by fun_prop⟩, fun t => by
    change Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t)
    rw [mul_add, mul_one, Real.sin_add_pi]⟩

/-- The product of two functions that change sign is periodic. -/
def product : mobius →ₗ[periodic] mobius →ₗ[periodic] periodic :=
  LinearMap.mk₂ periodic (fun f g => ⟨f.1 * g.1, fun t => by
      change f.1 (t + 1) * g.1 (t + 1) = f.1 t * g.1 t
      rw [f.2 t, g.2 t, neg_mul_neg]⟩)
    (fun f f' g => Subtype.ext (add_mul f.1 f'.1 g.1))
    (fun r f g => Subtype.ext (mul_assoc r.1 f.1 g.1))
    (fun f g g' => Subtype.ext (mul_add f.1 g.1 g'.1))
    fun r f g => Subtype.ext (mul_left_comm f.1 r.1 g.1)

/-- A function times a product is a product times the last function. -/
theorem product_smul (f g h : mobius) : product f g • h = product g h • f :=
  Subtype.ext (show f.1 * g.1 * h.1 = g.1 * h.1 * f.1 by ring)

/-- The squares of the cosine and of the sine add to one. -/
theorem product_cosine_add_sine : product cosine cosine + product sine sine = 1 :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change Real.cos (Real.pi * t) * Real.cos (Real.pi * t) +
      Real.sin (Real.pi * t) * Real.sin (Real.pi * t) = 1
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq])

/-- The square of the line is free. -/
def square : mobius ⊗[periodic] mobius ≃ₗ[periodic] periodic :=
  LinearEquiv.ofLinearMap (TensorProduct.lift product)
    (LinearMap.toSpanSingleton periodic _ (cosine ⊗ₜ cosine + sine ⊗ₜ sine))
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, map_add,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, product_cosine_add_sine]
      rfl))
    (TensorProduct.ext' fun f g => by
      have key (c : mobius) : product f g • (c ⊗ₜ[periodic] c) = f ⊗ₜ (product c c • g) := by
        rw [TensorProduct.smul_tmul', product_smul, TensorProduct.smul_tmul, product_smul]
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.toSpanSingleton_apply, smul_add,
        key, key, ← TensorProduct.tmul_add, ← add_smul, product_cosine_add_sine, one_smul]
      rfl)

instance : Module.Invertible periodic mobius :=
  .left square

/-- A function that changes sign along a period has a zero. -/
theorem exists_eq_zero (f : mobius) : ∃ t, f.1 t = 0 := by
  have h := f.2 0
  rw [zero_add] at h
  obtain h0 | h0 := le_total (f.1 0) 0
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (f := f.1) zero_le_one f.1.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f.1 0) (f.1 1) from ⟨h0, by rw [h]; exact neg_nonneg.2 h0⟩)
    exact ⟨t, ht⟩
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (f := f.1) zero_le_one f.1.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f.1 1) (f.1 0) from ⟨by rw [h]; exact neg_nonpos.2 h0, h0⟩)
    exact ⟨t, ht⟩

/-- No element generates the line. -/
theorem span_singleton_ne_top (f : mobius) : Submodule.span periodic {f} ≠ ⊤ := fun h => by
  obtain ⟨t, ht⟩ := exists_eq_zero f
  have key (g : mobius) : g.1 t = 0 := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h.ge (Submodule.mem_top (x := g)))
    change r.1 t * f.1 t = 0
    rw [ht, mul_zero]
  have hc : Real.cos (Real.pi * t) = 0 := key cosine
  have hs : Real.sin (Real.pi * t) = 0 := key sine
  have := Real.cos_sq_add_sin_sq (Real.pi * t)
  rw [hc, hs] at this
  norm_num at this

/-- So it is not free. -/
theorem not_free : ¬ Module.Free periodic mobius := fun h => by
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 h
  refine span_singleton_ne_top (e.symm 1) (top_unique fun f _ => ?_)
  exact Submodule.mem_span_singleton.2
    ⟨e f, by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]⟩

/-- The functions on the circle, read on its double cover. -/
def doubling : periodic →ₐ[ℝ] periodic :=
  ((ContinuousMap.compRightAlgHom ℝ ℝ ⟨fun t => 2 * t, by fun_prop⟩).comp periodic.val).codRestrict
    periodic fun f t => by
      change f.1 (2 * (t + 1)) = f.1 (2 * t)
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, f.2, f.2]

/-- The functions on the circle after half a turn. -/
def halfTurn : periodic →ₐ[ℝ] periodic :=
  ((ContinuousMap.compRightAlgHom ℝ ℝ ⟨fun t => t + 1 / 2, by fun_prop⟩).comp
    periodic.val).codRestrict periodic fun f t => by
      change f.1 (t + 1 + 1 / 2) = f.1 (t + 1 / 2)
      rw [add_right_comm, f.2]

/-- Two half turns are a turn. -/
theorem halfTurn_halfTurn (f : periodic) : halfTurn (halfTurn f) = f :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change f.1 (t + 1 / 2 + 1 / 2) = f.1 t
    rw [add_assoc, add_halves, f.2])

/-- Half a turn of the double cover changes no function on the circle. -/
theorem halfTurn_doubling (f : periodic) : halfTurn (doubling f) = doubling f :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change f.1 (2 * (t + 1 / 2)) = f.1 (2 * t)
    rw [mul_add, mul_one_div_cancel two_ne_zero, f.2])

/-- The line on the double cover is free: its elements are functions there. -/
def unwind : mobius →ₛₗ[doubling.toRingHom] periodic where
  toFun f := ⟨f.1.comp ⟨fun t => 2 * t, by fun_prop⟩, fun t => by
    change f.1 (2 * (t + 1)) = f.1 (2 * t)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, f.2, f.2, neg_neg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The product of two elements is that of the functions. -/
theorem unwind_mul (f g : mobius) : unwind f * unwind g = doubling (product f g) :=
  rfl

/-- Half a turn of the double cover changes the sign of the functions of the line. -/
theorem halfTurn_unwind (f : mobius) : halfTurn (unwind f) = -unwind f :=
  Subtype.ext (ContinuousMap.ext fun t => by
    change f.1 (2 * (t + 1 / 2)) = -f.1 (2 * t)
    rw [mul_add, mul_one_div_cancel two_ne_zero, f.2])

/-- This sign is seen on the cosine. -/
theorem neg_unwind_cosine_ne : -unwind cosine ≠ unwind cosine := fun h => by
  have h0 : -Real.cos (Real.pi * (2 * 0)) = Real.cos (Real.pi * (2 * 0)) :=
    congrArg (fun f : periodic => f.1 0) h
  norm_num at h0

/-- So not every function on the double cover is one on the circle. -/
theorem not_surjective_doubling : ¬ Function.Surjective doubling := fun h => by
  obtain ⟨f, hf⟩ := h (unwind cosine)
  exact neg_unwind_cosine_ne ((halfTurn_unwind cosine).symm.trans ((congrArg halfTurn hf.symm).trans
    ((halfTurn_doubling f).trans hf)))

/-- These functions generate all. -/
theorem span_range_unwind : Submodule.span periodic (Set.range unwind) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (x := 1) ?_ isUnit_one
  have h := congrArg doubling product_cosine_add_sine
  rw [map_add, ← unwind_mul, ← unwind_mul, map_one] at h
  rw [← h]
  exact add_mem (Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨_, rfl⟩))

end LanglandsStatement.MobiusLine

end
