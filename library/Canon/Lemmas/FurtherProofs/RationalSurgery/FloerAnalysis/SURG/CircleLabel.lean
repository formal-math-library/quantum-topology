/-
Lifts of a circle-valued map along the edges of a polygon in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.ClassExistence
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.TorusDisk

/-!
# Labels of generators from a map to the circle

A map `f` of a surface to the circle has real lifts along closed curves.  A polygon in the
symmetric product has its edges on tori of families of curves, and along an edge the angles of
its tuple move on the curves.  The sum of the increases of the lifts over all entries and all
edges is zero, as the product of `f` over the tuple has a lift on the whole disc.  When `f` is `1`
on one family, the lifts there are constant and that edge contributes nothing: the sums of the
lifts at the two ends of a disc differ only by degrees of the other family.

## Main definitions

* `FloerAnalysis.Surgery.IsCircleLift f c H`: `H` is a lift of `f` along the closed curve `c`.

## Main results

* `FloerAnalysis.Surgery.exists_isCircleLift`, `IsCircleLift.exists_degree`: lifts exist and grow
  by an integral number of turns.
* `FloerAnalysis.Surgery.sum_circleLift_increase_eq_zero`: the identity for a polygon.
-/

open Set Metric Topology HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The continuous function `H` is a lift to the angles of the map `f` along the closed curve
`c`. -/
def IsCircleLift (f : C(S, Circle)) (c : Circle → S) (H : ℝ → ℝ) : Prop :=
  Continuous H ∧ ∀ θ, Circle.exp (H θ) = f (c (Circle.exp θ))

/-- A continuous map of the line to the circle has a continuous argument. -/
theorem exists_continuous_exp_eq {φ : ℝ → Circle} (hφ : Continuous φ) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ∀ θ, Circle.exp (H θ) = φ θ := by
  obtain ⟨t₀, ht₀⟩ := (⟨_, Circle.exp_arg (φ 0)⟩ : ∃ t : ℝ, Circle.exp t = φ 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨φ, hφ⟩ : C(ℝ, Circle)) 0 t₀ ht₀
  exact ⟨F, F.continuous, fun θ => congrFun hF θ⟩

/-- Every continuous closed curve has lifts. -/
theorem exists_isCircleLift (f : C(S, Circle)) {c : Circle → S} (hc : Continuous c) :
    ∃ H, IsCircleLift f c H :=
  exists_continuous_exp_eq (by fun_prop : Continuous fun θ => f (c (Circle.exp θ)))

/-- Along a curve on which the map is `1` the constant `0` is a lift. -/
theorem isCircleLift_zero {f : C(S, Circle)} {c : Circle → S} (h : ∀ u, f (c u) = 1) :
    IsCircleLift f c 0 :=
  ⟨continuous_const, fun θ => by simp [h]⟩

/-- Two continuous arguments of one map on a preconnected set have a constant difference. -/
theorem sub_eq_sub_of_exp_eq {P Q : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hP : ContinuousOn P s) (hQ : ContinuousOn Q s)
    (h : ∀ t ∈ s, Circle.exp (P t) = Circle.exp (Q t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    P b - Q b = P a - Q a := by
  have he : s.EqOn (Circle.exp ∘ fun t => P t - Q t) (Circle.exp ∘ fun _ => P a - Q a) := by
    intro t ht
    simp only [Function.comp_apply, Circle.exp_sub, h t ht, h a ha, div_self']
  exact Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun _ => P a - Q a) hs (hP.sub hQ)
    continuousOn_const he ha rfl hb

namespace IsCircleLift

variable {f : C(S, Circle)} {c : Circle → S} {H H' : ℝ → ℝ}

/-- A lift grows by the same integral number of turns on every interval of length `2 π`. -/
theorem exists_degree (hH : IsCircleLift f c H) :
    ∃ n : ℤ, ∀ θ, H (θ + 2 * π) = H θ + n * (2 * π) := by
  have hper : ∀ θ, Circle.exp (H (θ + 2 * π)) = Circle.exp (H θ) := fun θ => by
    rw [hH.2, hH.2, Circle.exp_add_two_pi]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hper 0)
  refine ⟨n, fun θ => ?_⟩
  have h := sub_eq_sub_of_exp_eq (P := fun t => H (t + 2 * π)) (Q := H) (a := 0) (b := θ)
    isPreconnected_univ (hH.1.comp (by fun_prop)).continuousOn hH.1.continuousOn
    (fun t _ => hper t) trivial trivial
  linarith

/-- A turn number for `2 π` gives that for all multiples. -/
theorem add_int_mul {n : ℤ} (hn : ∀ θ, H (θ + 2 * π) = H θ + n * (2 * π)) (θ : ℝ) (k : ℤ) :
    H (θ + k * (2 * π)) = H θ + (k * n : ℤ) * (2 * π) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := hn (θ + (k : ℤ) * (2 * π))
    push_cast at ih h ⊢
    rw [show θ + ((k : ℝ) + 1) * (2 * π) = θ + k * (2 * π) + 2 * π by ring, h, ih]
    ring
  | pred k ih =>
    have h := hn (θ + (-(k : ℝ) - 1) * (2 * π))
    push_cast at ih h ⊢
    rw [show θ + (-(k : ℝ) - 1) * (2 * π) + 2 * π = θ + -(k : ℝ) * (2 * π) by ring, ih] at h
    linarith

/-- At a point where the map is `1` a lift is an integral number of turns. -/
theorem exists_eq_int_mul (hH : IsCircleLift f c H) {θ : ℝ} (h : f (c (Circle.exp θ)) = 1) :
    ∃ k : ℤ, H θ = k * (2 * π) :=
  Circle.exp_eq_one.1 ((hH.2 θ).trans h)

/-- Two lifts along one curve differ by a constant. -/
theorem sub_eq_sub (hH : IsCircleLift f c H) (hH' : IsCircleLift f c H') (a b : ℝ) :
    H b - H' b = H a - H' a :=
  sub_eq_sub_of_exp_eq isPreconnected_univ hH.1.continuousOn hH'.1.continuousOn
    (fun t _ => (hH.2 t).trans (hH'.2 t).symm) trivial trivial

end IsCircleLift

/-- **The label identity.**  The boundary of a disc in the symmetric product is cut at
`t 0 ≤ t 1 ≤ … ≤ t m = t 0 + 2 π`, the arc `i` has the angles `v i` on the curves `c i`, and
`H i k` is a lift of `f` along `c i k`.  Then the sum over all arcs and entries of the increases of
the lifts is zero. -/
theorem sum_circleLift_increase_eq_zero (f : C(S, Circle))
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {m : ℕ} {t : ℕ → ℝ}
    (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {c : ℕ → Fin d → Circle → S} {v : ℕ → Fin d → ℝ → ℝ}
    (hv : ∀ i < m, IsBoundaryLift (c i) w (t i) (t (i + 1)) (v i))
    {H : ℕ → Fin d → ℝ → ℝ} (hH : ∀ i < m, ∀ k, IsCircleLift f (c i k) (H i k)) :
    ∑ i ∈ Finset.range m, ∑ k, (H i k (v i k (t (i + 1))) - H i k (v i k (t i))) = 0 := by
  set g : C(closedBall (0 : ℂ) 1, Circle) := (ClassExistence.productMap f).comp w with hg
  obtain ⟨t₀, ht₀⟩ := (⟨_, Circle.exp_arg (g ⟨0, mem_closedBall_self zero_le_one⟩)⟩ :
    ∃ r : ℝ, Circle.exp r = g ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨Θ, -, hΘ⟩ := TorusDisk.exists_lift_circle g _ t₀ ht₀
  have hmem : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  set Φ : ℝ → ℝ := fun s => Θ ⟨Complex.exp (s * Complex.I), hmem s⟩ with hΦ
  have hΦc : Continuous Φ := Θ.continuous.comp (by fun_prop)
  have hper : Φ (t m) = Φ (t 0) := by
    have e : Complex.exp (((t m : ℝ) : ℂ) * Complex.I) = Complex.exp ((t 0 : ℂ) * Complex.I) := by
      rw [hend]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hΦ, e]
  have harc : ∀ i ∈ Finset.range m,
      ∑ k, (H i k (v i k (t (i + 1))) - H i k (v i k (t i))) = Φ (t (i + 1)) - Φ (t i) := by
    intro i hi
    obtain ⟨hvc, hvw⟩ := hv i (Finset.mem_range.1 hi)
    have hH' := hH i (Finset.mem_range.1 hi)
    have hle := hmono i (Finset.mem_range.1 hi)
    have key := sub_eq_sub_of_exp_eq (P := fun s => ∑ k, H i k (v i k s)) (Q := Φ)
      isPreconnected_Icc (continuousOn_finsetSum _ fun k _ => (hH' k).1.comp_continuousOn (hvc k))
      hΦc.continuousOn (fun s hs => ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
    · rw [Finset.sum_sub_distrib]
      linarith
    · have hw : w ⟨Complex.exp (s * Complex.I), hmem s⟩ =
          SymmetricProductSpace.mk fun k => c i k (Circle.exp (v i k s)) := by
        rw [hvw s hs, diskExtension, dif_pos (hmem s)]
      simp only [hΦ, hΘ, hg, ContinuousMap.comp_apply, hw, ClassExistence.productMap_mk]
      rw [← Finset.prod_congr rfl fun k _ => (hH' k).2 (v i k s)]
      exact map_sum Circle.expHom (fun k => H i k (v i k s)) Finset.univ
  rw [Finset.sum_congr rfl harc, Finset.sum_range_sub (fun i => Φ (t i)), hper, sub_self]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
