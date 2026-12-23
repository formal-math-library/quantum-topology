import Canon.Knot.Framed
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.MovingLoop

/-!
# Framed loops of space are framed knots

The proofs about skein modules use framed loops `Canon.Skein.PlanePicture.IsFramedLoop`: pairs of a
closed curve of period `1` in three-space and a vector along it that is nowhere tangent.  The
official framed links `Knot.FramedLink` have components of period `2π`.

## Main results

* `isFramedLoop_iff`: the framed loops are the official framed knots, read in the time `2π t`.
-/

open scoped Manifold ContDiff Real

namespace Published2.Links.FramedLoop

/-- Two vectors, the first of which is not zero, are independent exactly when the second is no
multiple of the first. -/
theorem linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {u w : V} :
    LinearIndependent ℝ ![u, w] ↔ u ≠ 0 ∧ ∀ c : ℝ, w ≠ c • u := by
  constructor
  · intro h
    have hu : u ≠ 0 := h.ne_zero 0
    exact ⟨hu, fun c hc => (LinearIndependent.pair_iff' hu).1 h c hc.symm⟩
  · exact fun h => (LinearIndependent.pair_iff' h.1).2 fun c hc => h.2 c hc.symm

/-- A pair of a curve and a vector along it in three-space is a framed loop exactly when it is an
official framed knot, with its framing, read in the time `2π t`. -/
theorem isFramedLoop_iff {x v : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.Skein.PlanePicture.IsFramedLoop x v ↔
      ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ t, x t = L.toFun 0 (2 * π * t) ∧ v t = L.framing 0 (2 * π * t) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hmf : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y t ≠ 0 ↔ deriv y t ≠ 0 := fun y t => by
    rw [mfderiv_eq_fderiv]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rw [← fderiv_apply_one_eq_deriv, h]
      rfl
    · ext1
      exact (fderiv_apply_one_eq_deriv).trans h
  constructor
  · intro h
    have hd : ∀ t, deriv (fun t => x ((2 * π)⁻¹ * t)) t = (2 * π)⁻¹ • deriv x ((2 * π)⁻¹ * t) :=
      fun t => deriv_comp_mul_left _ x t
    refine ⟨
      { toFun := fun _ t => x ((2 * π)⁻¹ * t)
        framing := fun _ t => v ((2 * π)⁻¹ * t)
        contMDiff' := fun _ => (h.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff
        periodic' := fun _ t => ?_
        mfderiv_ne_zero' := fun _ t => ?_
        injective' := fun i j s t e => ?_
        contDiff_framing' := fun _ => h.contDiff_frame.comp (contDiff_const.mul contDiff_id)
        periodic_framing' := fun _ t => ?_
        not_tangent' := fun _ t c e => ?_ }, fun t => ?_⟩
    · simp only [mul_add, inv_mul_cancel₀ hπ]
      exact h.periodic _
    · rw [hmf, hd]
      exact smul_ne_zero (inv_ne_zero hπ) (linearIndependent_pair_iff.1 (h.independent _)).1
    · obtain ⟨k, hk⟩ := h.inj _ _ e.symm
      refine ⟨Subsingleton.elim i j, k, ?_⟩
      field_simp at hk
      linarith
    · simp only [mul_add, inv_mul_cancel₀ hπ]
      exact h.periodic_frame _
    · rw [hd, smul_smul] at e
      exact (linearIndependent_pair_iff.1 (h.independent _)).2 _ e
    · simp only [← mul_assoc, inv_mul_cancel₀ hπ, one_mul, and_self]
  · rintro ⟨L, hL⟩
    obtain rfl : x = fun t => L.toFun 0 (2 * π * t) := funext fun t => (hL t).1
    obtain rfl : v = fun t => L.framing 0 (2 * π * t) := funext fun t => (hL t).2
    have hd : ∀ t, deriv (fun t => L.toFun 0 (2 * π * t)) t =
        (2 * π) • deriv (L.toFun 0) (2 * π * t) :=
      fun t => deriv_comp_mul_left _ (L.toFun 0) t
    refine ⟨(L.contMDiff' 0).contDiff.comp (contDiff_const.mul contDiff_id),
      (L.contDiff_framing' 0).comp (contDiff_const.mul contDiff_id), fun t => ?_, fun t => ?_,
      fun s t e => ?_, fun t => ?_⟩
    · simp only [mul_add, mul_one]
      exact L.periodic' 0 _
    · simp only [mul_add, mul_one]
      exact L.periodic_framing' 0 _
    · obtain ⟨-, k, hk⟩ := L.injective' 0 0 _ _ e.symm
      exact ⟨k, mul_left_cancel₀ hπ (by linarith)⟩
    · rw [linearIndependent_pair_iff, hd]
      refine ⟨smul_ne_zero hπ ((hmf _ _).1 (L.mfderiv_ne_zero' 0 _)), fun c e => ?_⟩
      rw [smul_smul] at e
      exact L.not_tangent' 0 _ _ e

end Published2.Links.FramedLoop
