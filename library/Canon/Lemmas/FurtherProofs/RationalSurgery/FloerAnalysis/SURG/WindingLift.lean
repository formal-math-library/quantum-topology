/-
Lifts of a map to the circle along the winding curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel

/-!
# Lifts along the winding curve

Let `f` be a map of the surface to the circle that has degree one along the core of the band, with
lift `L` there.  The lift along the winding curve starts as that along the longitude.  At a
crossing with a radius on which `f` is `1` it is `L` of the level plus a constant that does not
depend on the number of turns, and after the band it is that along the longitude less
`2 π (a + b + 1)`.  These are the labels of the generators of a surgery.

## Main results

* `FloerAnalysis.Surgery.exists_bandLift`: the lift on the plane of the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S]

/-- A map of the plane of the band to the circle has a continuous argument that extends a given
one on the core and grows with it under the period. -/
theorem exists_bandLift (f : C(S, Circle)) {G : ℝ × ℝ → S} (hG : Continuous G)
    (hper : ∀ s t, G (s + 2 * π, t) = G (s, t)) {L : ℝ → ℝ} (hL : Continuous L)
    (hLG : ∀ s, Circle.exp (L s) = f (G (s, 0))) {n : ℤ}
    (hn : ∀ s, L (s + 2 * π) = L s + n * (2 * π)) :
    ∃ M : ℝ × ℝ → ℝ, Continuous M ∧ (∀ p, Circle.exp (M p) = f (G p)) ∧
      (∀ s, M (s, 0) = L s) ∧ ∀ s t, M (s + 2 * π, t) = M (s, t) + n * (2 * π) := by
  obtain ⟨M, ⟨hM0, hM⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨G, hG⟩) ((0, 0) : ℝ × ℝ) (L 0) (hLG 0)
  have hMG : ∀ p, Circle.exp (M p) = f (G p) := congrFun hM
  refine ⟨M, M.continuous, hMG, fun s => ?_, fun s t => ?_⟩
  · have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (u, 0)) (Q := L)
      (M.continuous.comp (by fun_prop)).continuousOn hL.continuousOn
      (fun u _ => (hMG (u, 0)).trans (hLG u).symm) (mem_univ 0) (mem_univ s)
    linarith
  · have h1 := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (s + 2 * π, u))
      (Q := fun u => M (s, u) + n * (2 * π)) (M.continuous.comp (by fun_prop)).continuousOn
      ((M.continuous.comp (by fun_prop)).add continuous_const).continuousOn
      (fun u _ => by rw [hMG, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hMG, hper])
      (mem_univ 0) (mem_univ t)
    have h2 : ∀ u, M (u, 0) = L u := fun u => by
      have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (u, 0)) (Q := L)
        (M.continuous.comp (by fun_prop)).continuousOn hL.continuousOn
        (fun u _ => (hMG (u, 0)).trans (hLG u).symm) (mem_univ 0) (mem_univ u)
      linarith
    rw [h2, h2, hn s] at h1
    linarith

/-- On a radius on which the map is `1` the lift does not depend on the height. -/
theorem bandLift_eq_core {f : C(S, Circle)} {G : ℝ × ℝ → S} {M : ℝ × ℝ → ℝ} (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = f (G p)) {s : ℝ} (hs : ∀ t, |t| < 1 → f (G (s, t)) = 1) {t : ℝ}
    (ht : |t| < 1) : M (s, t) = M (s, 0) := by
  have := sub_eq_sub_of_exp_eq isPreconnected_Ioo (a := (0 : ℝ)) (b := t) (s := Ioo (-1 : ℝ) 1)
    (P := fun u => M (s, u)) (Q := fun _ => (0 : ℝ)) (hM.comp (by fun_prop)).continuousOn
    continuousOn_const (fun u hu => by rw [hMG, hs u (abs_lt.2 hu), Circle.exp_zero])
    (by norm_num) (abs_lt.1 ht)
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
