/-
The double of an embedded ball is an embedded sphere.
-/
import Canon.Lemmas.FoxMilnor.Double

/-!
# The double of an embedded ball

Let `h` be a continuous injective map from the closed unit ball of `ℝᵏ` to the closed unit ball
of `ℝⁿ` that sends exactly the boundary sphere to the boundary sphere.  Doubling `h` gives a
topological embedding `FoxMilnor.doubleMap h` of the unit sphere of `ℝᵏ⁺¹` into the unit sphere
of `ℝⁿ⁺¹`, whose image is the double of the image of `h`.
-/

open Metric Set TopManifold

namespace FoxMilnor

variable {n k : ℕ}
  (h : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The double of a map `h` between closed unit balls: the map between the unit spheres one
dimension higher that is `h` on each closed hemisphere. -/
noncomputable def doubleMap (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if 0 ≤ (x : EuclideanSpace ℝ (Fin (k + 1))) 0 then upper n (h (fold k x))
  else lower n (h (fold k x))

/-- The fold map carries the double of `h` to `h`. -/
@[simp]
theorem fold_doubleMap (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    fold n (doubleMap h x) = h (fold k x) := by
  unfold doubleMap
  split_ifs
  · exact fold_upper _
  · exact fold_lower _

/-- The double of `h` on the closed upper hemisphere. -/
theorem doubleMap_of_nonneg {x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}
    (hx : 0 ≤ (x : EuclideanSpace ℝ (Fin (k + 1))) 0) :
    doubleMap h x = upper n (h (fold k x)) :=
  if_pos hx

/-- The double of `h` on the closed lower hemisphere, when `h` sends the boundary sphere to the
boundary sphere. -/
theorem doubleMap_of_nonpos
    (hb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1 → ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (k + 1))) 0 ≤ 0) :
    doubleMap h x = lower n (h (fold k x)) := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [doubleMap_of_nonneg h h0.ge]
    exact (upper_eq_lower_iff _ _).2 ⟨rfl, hb _ ((norm_fold_eq_one_iff x).2 h0)⟩
  · exact if_neg (not_le.2 h0)

/-- The double of a continuous map that sends the boundary sphere to the boundary sphere is
continuous. -/
theorem continuous_doubleMap (hh : Continuous h)
    (hb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1 → ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1) :
    Continuous (doubleMap h) := by
  unfold doubleMap
  refine Continuous.if_le (continuous_upper.comp (hh.comp continuous_fold))
    (continuous_lower.comp (hh.comp continuous_fold)) continuous_const
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
    fun x hx => ?_
  exact (upper_eq_lower_iff _ _).2 ⟨rfl, hb _ ((norm_fold_eq_one_iff x).2 hx.symm)⟩

/-- The double of an injective map that sends only the boundary sphere to the boundary sphere is
injective. -/
theorem doubleMap_injective (hh : Function.Injective h)
    (hb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1 → ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1) :
    Function.Injective (doubleMap h) := by
  intro x y hxy
  have hf : fold k x = fold k y := by
    have := congrArg (fold n) hxy
    rw [fold_doubleMap, fold_doubleMap] at this
    exact hh this
  rcases (fold_eq_fold_iff x y).1 hf with rfl | rfl
  · rfl
  · -- the two points are mirror images: they lie on the equator
    by_contra hne
    have hy0 : (y : EuclideanSpace ℝ (Fin (k + 1))) 0 ≠ 0 := fun h0 =>
      hne ((reflect_eq_self_iff y).2 h0)
    have key : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        0 < (z : EuclideanSpace ℝ (Fin (k + 1))) 0 →
        doubleMap h z = doubleMap h (reflect k z) → False := by
      intro z hz hzz
      rw [doubleMap_of_nonneg h hz.le] at hzz
      have hneg : ¬ 0 ≤ (reflect k z : EuclideanSpace ℝ (Fin (k + 1))) 0 := by
        rw [reflect_zero]
        linarith
      have hr : doubleMap h (reflect k z) = lower n (h (fold k (reflect k z))) := if_neg hneg
      rw [hr, fold_reflect] at hzz
      have h1 := hb _ ((upper_eq_lower_iff _ _).1 hzz).2
      have h2 := (norm_fold_eq_one_iff z).1 h1
      linarith
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · refine key (reflect k y) ?_ ?_
      · rw [reflect_zero]
        linarith
      · rw [reflect_reflect]
        exact hxy
    · exact key y hgt hxy.symm

/-- The image of the double of `h` is the double of the image of `h`, when `h` sends the boundary
sphere to the boundary sphere. -/
theorem range_doubleMap
    (hb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1 → ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1) :
    range (doubleMap h) = double n (range h) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_double, fold_doubleMap]
    exact mem_range_self _
  · rintro ⟨p, hp⟩
    rcases le_total 0 ((z : EuclideanSpace ℝ (Fin (n + 1))) 0) with hz | hz
    · refine ⟨upper k p, ?_⟩
      rw [doubleMap_of_nonneg h (by rw [upper_zero]; exact Real.sqrt_nonneg _), fold_upper, hp]
      exact upper_fold hz
    · refine ⟨lower k p, ?_⟩
      have h0 : (lower k p : EuclideanSpace ℝ (Fin (k + 1))) 0 ≤ 0 := by
        rw [lower_zero]
        linarith [Real.sqrt_nonneg (1 - ‖(p : EuclideanSpace ℝ (Fin k))‖ ^ 2)]
      rw [doubleMap_of_nonpos h hb h0, fold_lower, hp]
      exact lower_fold hz

/-- The double of a continuous injective map between closed unit balls that sends exactly the
boundary sphere to the boundary sphere is a topological embedding of spheres. -/
theorem isEmbedding_doubleMap (hh : Continuous h) (hi : Function.Injective h)
    (hb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
      ‖(h p : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1) :
    Topology.IsEmbedding (doubleMap h) :=
  ((continuous_doubleMap h hh fun p => (hb p).2).isClosedEmbedding
    (doubleMap_injective h hi fun p => (hb p).1)).isEmbedding

end FoxMilnor
