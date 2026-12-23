/-
Joining changes of the ball to the identity away from a compact set.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Flatten
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Moebius

/-!
# Joining changes of the ball

A change of the ball that fixes a point `q` of the sphere is joined by a path of changes fixing
`q` to one that is the identity near a given closed subset of the ball missing another point of the
sphere.

## Main definitions and results

* `Lasagna.GlTwo.BallChange.exists_join_id`: the path.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace BallChange

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Joining away from a compact set.**  A change that fixes `q` is the start of a path of changes
that fix `q` whose end is the identity near `C`. -/
theorem exists_join_id (A : BallChange P) (p : P) {q q' : S3} (hne : q' ≠ q)
    (hq : A.coord (p, (q : E4)) = q) {C : Set E4} (hC : IsClosed C) (hC1 : C ⊆ closedBall 0 1)
    (hq' : (q' : E4) ∉ C) :
    ∃ B : BallChange ℝ, (∀ y, B.coord (0, y) = A.coord (p, y)) ∧
      (∀ s, B.coord (s, (q : E4)) = q) ∧
      ∃ U, IsOpen U ∧ C ⊆ U ∧ ∀ y ∈ U, B.coord (1, y) = y := by
  have hqe : (q : E4) ≠ q' := fun h => hne (Subtype.ext h.symm)
  have he : ‖(q' : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 q'.2
  have hw := inner_dilAxis he (mem_sphere_zero_iff_norm.1 q.2) hqe
  set w := dilAxis (q' : E4) q
  obtain ⟨Γ, hΓu, hΓ0, hΓq, hΓ1⟩ := A.exists_path_germ p (e := q') (q := q) hne.symm hq
  have hsrc : ∀ s y, (s, y) ∈ Γ.chart.source := fun s y => hΓu.symm ▸ mem_univ _
  obtain ⟨U₀, hU₀, hU₀o, hqU₀⟩ := _root_.mem_nhds_iff.1 hΓ1
  have hCc : IsCompact C := (isCompact_closedBall (0 : E4) 1).of_isClosed_subset hC hC1
  obtain ⟨t, ht, ht0⟩ := ((eventually_dilMap_mem hqe hCc hq' (hU₀o.mem_nhds hqU₀)
    ).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
  set l := Real.log t
  set D := dilation he hw
  have hDq : ∀ s, dilMap (q' : E4) w (Real.exp s) q = q := fun s => dilMap_axis hqe _
  refine ⟨(D.comap (fun s => s * l) (contDiff_id.mul contDiff_const)).trans
      ((A.comap (fun _ => p) contDiff_const).trans (Γ.symm.trans
        (D.comap (fun s => -(s * l)) (contDiff_id.mul contDiff_const).neg))),
    fun y => ?_, fun s => ?_, ?_⟩
  · show dilMap (q' : E4) w (Real.exp (-(0 * l))) (Γ.coordInv (0, A.coord (p,
        dilMap (q' : E4) w (Real.exp (0 * l)) y))) = _
    rw [show (0 * l : ℝ) = 0 from zero_mul l, Real.exp_zero, dilMap_one]
    have h := Γ.chart.left_inv (hsrc 0 (A.coord (p, y)))
    rw [Γ.chart_eq (hsrc _ _), hΓ0] at h
    rw [show Γ.coordInv (0, A.coord (p, y)) = A.coord (p, y) from congrArg Prod.snd h]
    simp [dilMap_one]
  · show dilMap (q' : E4) w (Real.exp (-(s * l))) (Γ.coordInv (s, A.coord (p,
        dilMap (q' : E4) w (Real.exp (s * l)) q))) = _
    have h := Γ.chart.left_inv (hsrc s q)
    rw [Γ.chart_eq (hsrc _ _), hΓq] at h
    rw [hDq, hq, show Γ.coordInv (s, (q : E4)) = q from congrArg Prod.snd h, hDq]
  · set V := {y : E4 | dilDenom w (Real.exp l) (y - q') ≠ 0}
    have hV : IsOpen V := isOpen_ne_fun ((contDiff_dilDenom_exp (q' : E4) w).continuous.comp
      (continuous_const (y := l).prodMk continuous_id)) continuous_const
    have hc : ContinuousOn (fun y => dilMap (q' : E4) w (Real.exp l) y) V := fun y hy =>
      ((contDiffAt_dilMap_exp (x := (l, y)) hy).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
    refine ⟨_, hc.isOpen_inter_preimage hV hU₀o, fun y hy => ?_, fun y hy => ?_⟩
    · refine ⟨(dilDenom_pos he hw (Real.exp_pos l) (mem_closedBall_zero_iff.1 (hC1 hy))).ne', ?_⟩
      show dilMap (q' : E4) w (Real.exp (Real.log t)) y ∈ U₀
      rw [Real.exp_log ht0]
      exact ht y hy
    · show dilMap (q' : E4) w (Real.exp (-(1 * l))) (Γ.coordInv (1, A.coord (p,
          dilMap (q' : E4) w (Real.exp (1 * l)) y))) = y
      rw [show (1 * l : ℝ) = l from one_mul l]
      set z := dilMap (q' : E4) w (Real.exp l) y
      have hz : Γ.coord (1, z) = A.coord (p, z) := hU₀ hy.2
      have h := Γ.chart.left_inv (hsrc 1 z)
      rw [Γ.chart_eq (hsrc _ _), hz] at h
      rw [show Γ.coordInv (1, A.coord (p, z)) = z from congrArg Prod.snd h]
      exact (dilMap_exp_neg hy.1).2

end BallChange

end Lasagna.GlTwo

end
