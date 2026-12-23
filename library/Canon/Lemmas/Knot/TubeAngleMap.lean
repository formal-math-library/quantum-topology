/-
A smooth circle-valued map on the complement of a knot that is twice the angle of a tube, up to
an integer factor, on the unit tube.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Knot.TubeCoordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gluing the angle of a tube into a circle-valued map

Let `T` be a tube around a knot `K` in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, and let `ψ₀` be a map to
the circle `ℝ / 4π` that is smooth on the complement of the knot
(`AddCircle.HasSmoothLiftsOn`).  Suppose that at every point `T 0 (t, w)`, `w ≠ 0`, the value of
`ψ₀` is the class of `2 σ arg w + u (T 0 (t, w))`, for an integer `σ` and a real function `u`
that is smooth on the tube off its core.  Then `ψ₀` can be changed inside the tube of radius `2`
to a map `ψ`, still smooth on the complement of the knot, whose value at `T 0 (t, w)` is the
class of `2 σ arg w` whenever `0 < ‖w‖ ≤ 1` (`Knot.Tube.exists_angleMap_of_eq_arg_add`).

The new map is `ψ = ψ₀ - χ u`, where `χ` is a smooth function of the squared norm of the disc
coordinate on the tube of radius `3 / 2`, equal to `1` on the tube of radius `1`, and `χ = 0` off
the tube of radius `3 / 2`.  The complement of the knot is covered by two open sets: the tube
off its core, on which `ψ₀`, the disc coordinate and `u` are smooth, and the complement of the
compact tube of radius `3 / 2`, on which `ψ = ψ₀`.
-/

open scoped Manifold ContDiff Topology
open Set AddCircle

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A smooth circle-valued map on the complement of a knot which, in a tube, is a multiple of
twice the angle plus a smooth function can be changed inside the tube of radius `2` so as to be
that multiple of twice the angle on the tube of radius `1`. -/
theorem exists_angleMap_of_eq_arg_add (T : Tube K) {σ : ℤ}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ₀ : HasSmoothLiftsOn ψ₀ K.carrierᶜ)
    (hu : ContDiffOn ℝ ∞ u (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})))
    (h : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ψ₀ (T 0 (t, w)) =
      ((2 * σ * Complex.arg w + u (T 0 (t, w)) : ℝ) : AddCircle (4 * Real.pi))) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi),
      HasSmoothLiftsOn ψ K.carrierᶜ ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
        ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi))) ∧
      ∀ x, x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) → ψ x = ψ₀ x := by
  classical
  have hCc : IsClosed (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2))) :=
    (T.isCompact_image_prod 0 (isCompact_closedBall _ _)).isClosed
  have hP : IsOpen (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) := T.isOpen_image_prod 0 isOpen_ne
  -- the cut-off function of the squared radius
  have hb : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((9 - 4 * s) / 5) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const 5)
  have hb1 : ∀ s : ℝ, s ≤ 1 → Real.smoothTransition ((9 - 4 * s) / 5) = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hb0 : ∀ s : ℝ, 9 / 4 ≤ s → Real.smoothTransition ((9 - 4 * s) / 5) = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  -- the cut-off function on the space
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if x ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) then
      Real.smoothTransition ((9 - 4 * ‖T.discCoordE 0 x‖ ^ 2) / 5) else 0 with hχ
  have hχin : ∀ x ∈ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}),
      χ x = Real.smoothTransition ((9 - 4 * ‖T.discCoordE 0 x‖ ^ 2) / 5) := by
    intro x hx
    by_cases hxC : x ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2))
    · exact if_pos hxC
    · obtain ⟨⟨t, w⟩, -, rfl⟩ := hx
      have hw : 3 / 2 < ‖w‖ := by
        by_contra hle
        exact hxC ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, rfl⟩
      rw [hχ]
      simp only [if_neg hxC]
      rw [T.discCoordE_apply, hb0 _ (by nlinarith)]
  have hχout : ∀ x, x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) → χ x = 0 :=
    fun x hx => if_neg hx
  refine ⟨fun x => ψ₀ x - ((χ x * u x : ℝ) : AddCircle (4 * Real.pi)), fun x hx => ?_,
    fun t w hw hw1 => ?_, fun x hx => ?_⟩
  · obtain ⟨U₀, hU₀, hxU₀, f₀, hf₀, hfψ₀⟩ := hψ₀ x hx
    by_cases hxC : x ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2))
    · obtain ⟨⟨t, w⟩, -, rfl⟩ := hxC
      have hw0 : w ≠ 0 := by
        rintro rfl
        refine hx ?_
        rw [T.core]
        exact mem_iUnion.2 ⟨0, mem_range_self t⟩
      refine ⟨U₀ ∩ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}), hU₀.inter hP,
        ⟨hxU₀, ⟨(t, w), ⟨mem_univ _, hw0⟩, rfl⟩⟩,
        fun y => f₀ y - Real.smoothTransition ((9 - 4 * ‖T.discCoordE 0 y‖ ^ 2) / 5) * u y,
        ?_, ?_⟩
      · have hW : ContDiffOn ℝ ∞ (T.discCoordE 0)
            (U₀ ∩ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) :=
          (T.contDiffOn_discCoordE 0).mono
            (inter_subset_right.trans (image_subset_range _ _))
        have hN : ContDiffOn ℝ ∞ (fun y => ‖T.discCoordE 0 y‖ ^ 2)
            (U₀ ∩ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) :=
          (contDiff_norm_sq ℝ).comp_contDiffOn hW
        exact (hf₀.mono inter_subset_left).sub
          ((hb.comp_contDiffOn hN).mul (hu.mono inter_subset_right))
      · rintro y ⟨hyU, hyP⟩
        show ((f₀ y - Real.smoothTransition ((9 - 4 * ‖T.discCoordE 0 y‖ ^ 2) / 5) * u y : ℝ) :
          AddCircle (4 * Real.pi)) = ψ₀ y - ((χ y * u y : ℝ) : AddCircle (4 * Real.pi))
        rw [hχin y hyP, AddCircle.coe_sub, hfψ₀ y hyU]
    · refine ⟨U₀ ∩ (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)))ᶜ,
        hU₀.inter hCc.isOpen_compl, ⟨hxU₀, hxC⟩, f₀, hf₀.mono inter_subset_left, ?_⟩
      rintro y ⟨hyU, hyC⟩
      show (f₀ y : AddCircle (4 * Real.pi)) =
        ψ₀ y - ((χ y * u y : ℝ) : AddCircle (4 * Real.pi))
      rw [hχout y hyC, zero_mul, AddCircle.coe_zero, sub_zero, hfψ₀ y hyU]
  · have hmem : T 0 (t, w) ∈ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}) :=
      ⟨(t, w), ⟨mem_univ _, hw⟩, rfl⟩
    show ψ₀ (T 0 (t, w)) - ((χ (T 0 (t, w)) * u (T 0 (t, w)) : ℝ) : AddCircle (4 * Real.pi)) =
      ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi))
    rw [hχin _ hmem, T.discCoordE_apply, hb1 _ (by nlinarith [norm_nonneg w]), one_mul, h t w hw,
      AddCircle.coe_add, add_sub_cancel_right]
  · have hxC : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) := fun hxC =>
      hx (image_mono (prod_mono Subset.rfl
        (Metric.closedBall_subset_closedBall (by norm_num))) hxC)
    show ψ₀ x - ((χ x * u x : ℝ) : AddCircle (4 * Real.pi)) = ψ₀ x
    rw [hχout x hxC, zero_mul, AddCircle.coe_zero, sub_zero]

end Knot.Tube
