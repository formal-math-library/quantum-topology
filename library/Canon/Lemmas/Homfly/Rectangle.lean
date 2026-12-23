/-
The standard boxes of planar algebras are planar surfaces with their marked points on the boundary.
-/
import Canon.Knot.SurfaceWiring
import Canon.Lemmas.Knot.PlaneCurves
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The standard boxes as planar surfaces

A bounded convex subset of the plane with interior points is carried onto the unit disc by a
homeomorphism of the plane, so its frontier is one simple closed curve.
-/

noncomputable section

namespace PlanarAlgebra

open Set Metric

/-- A convex compact subset of the plane with interior points is a planar surface. -/
theorem isPlanarSurface_of_convex {s : Set ℂ} (hc : Convex ℝ s) (hk : IsCompact s)
    (hne : (interior s).Nonempty) : Knot.IsPlanarSurface s := by
  obtain ⟨h, hi, hcl, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hk.isBounded
  refine ⟨hk, ?_, 1, fun _ t => h.symm (Knot.PlaneCurve.roundCircle 0 1 t),
    fun _ => h.symm.continuous.comp (Knot.PlaneCurve.contDiff_roundCircle 0 1).continuous,
    fun _ t => congrArg h.symm (Knot.PlaneCurve.roundCircle_periodic 0 1 t),
    fun k k' t ht t' ht' e => ⟨Subsingleton.elim k k',
      Knot.PlaneCurve.roundCircle_injOn 0 one_ne_zero ht ht' (h.symm.injective e)⟩, ?_⟩
  · refine h.injective.image_injective ?_
    rw [h.image_closure, hi, closure_ball _ one_ne_zero, ← hk.isClosed.closure_eq, hcl]
  · rw [iUnion_const]
    change frontier s = range (h.symm ∘ Knot.PlaneCurve.roundCircle 0 1)
    rw [range_comp, Knot.PlaneCurve.range_roundCircle, abs_one, ← hf, image_image]
    simp

/-- The standard `k`-box is a product of two intervals. -/
theorem standardBox_eq (k : ℕ) :
    standardBox k = Icc (0 : ℝ) ((k : ℝ) + 1) ×ℂ Icc (0 : ℝ) 1 := by
  ext z; simp [standardBox, Complex.mem_reProdIm]

/-- The standard boxes are planar surfaces. -/
theorem isPlanarSurface_standardBox (k : ℕ) : Knot.IsPlanarSurface (standardBox k) := by
  rw [standardBox_eq]
  refine isPlanarSurface_of_convex
    (((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm))
    (Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
      ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _)))
    ⟨⟨((k : ℝ) + 1) / 2, 1 / 2⟩, ?_⟩
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- The marked points of a box lie on its frontier. -/
theorem standardBoxMark_mem_frontier (k : ℕ) (i : Fin (2 * k)) :
    standardBoxMark k i ∈ frontier (standardBox k) := by
  rw [standardBox_eq, Complex.frontier_reProdIm, closure_Icc, closure_Icc,
    frontier_Icc zero_le_one]
  refine Or.inl ?_
  unfold standardBoxMark
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast i.2
  split_ifs with h
  · have h' : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    exact ⟨⟨by positivity, by simp only; linarith⟩, Or.inr rfl⟩
  · have h3 : ((2 * k - (i : ℕ) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 * k - (i : ℕ) ≤ k)
    exact ⟨⟨by positivity, by simp only; linarith⟩, Or.inl rfl⟩

/-- Different numbers give different marked points of a box. -/
theorem standardBoxMark_injective (k : ℕ) : Function.Injective (standardBoxMark k) := by
  intro i j h
  rw [Complex.ext_iff] at h
  unfold standardBoxMark at h
  apply Fin.ext
  split_ifs at h with hi hj hj <;> simp only at h
  · have : ((i : ℕ) : ℝ) = j := by linarith [h.1]
    exact_mod_cast this
  · exact absurd h.2 one_ne_zero
  · exact absurd h.2 zero_ne_one
  · have h1 : 2 * k - (i : ℕ) = 2 * k - (j : ℕ) := by exact_mod_cast h.1
    omega

/-- The marked points of even number and those of odd number lie on the frontier. -/
theorem standardBoxMark_parity_subset (k : ℕ) :
    standardBoxMark k '' {i | Odd (i : ℕ)} ∪ standardBoxMark k '' {i | Even (i : ℕ)} ⊆
      frontier (standardBox k) := by
  rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact standardBoxMark_mem_frontier k i

/-- The marked points of odd number differ from those of even number. -/
theorem standardBoxMark_parity_disjoint (k : ℕ) :
    Disjoint (standardBoxMark k '' {i | Odd (i : ℕ)})
      (standardBoxMark k '' {i | Even (i : ℕ)}) := by
  rw [disjoint_image_iff (standardBoxMark_injective k)]
  exact disjoint_left.2 fun i hi he => Nat.not_even_iff_odd.2 hi he

end PlanarAlgebra

end
