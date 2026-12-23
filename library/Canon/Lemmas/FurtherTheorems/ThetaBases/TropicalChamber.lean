/-
The cluster chambers of Fock and Goncharov in terms of tropical points.
-/
import Canon.Cluster.FeedPoints
import Canon.FurtherTheorems.ThetaBases.ClusterComplex

/-!
# The cluster chambers are cut out by tropical values

The dual `A^∨` of the cluster variety of a feed `(J, ε, d)` is the `X`-variety of the Langlands dual
feed.  Its torus has the coordinates `X j = z^{d j • e j}`, and a real tropical point `x` of it
gives them the values `d j * x j` in the max-plus semifield `ℝ^T`.  The tropical value `(z^{e j})^T`
is the negative of the value of `z^{e j}`, so the cluster chamber of a seed consists of the points
that give the exchangeable coordinates of this seed non-negative values.

## Main statement

* `FurtherTheorems.ThetaBases.mem_fockGoncharovChamber_iff_xPoint`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Cluster.RationalFeed OrderDual Tropical

variable {J : Type*} [Finite J]

/-- The mutated Langlands dual of a feed is the Langlands dual of the mutated feed. -/
theorem mutation_langlandsDual (f : RationalFeed J) (k : J) :
    ClusterTransformation.mutation f.langlandsDual k =
      (ClusterTransformation.mutation f k).langlandsDual := by
  ext i j
  · simp only [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, langlandsDual,
      Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply]
    by_cases h : i = k ∨ j = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm, abs_neg, abs_neg, neg_add,
        ← Int.neg_ediv_of_dvd (ClusterTransformation.two_dvd_abs_mul_add _ _)]
      congr 2
      ring
  · rfl

variable [DecidableEq J]

/-- One mutation of a tropical point of the dual cluster variety. -/
theorem mutateXPoint_langlandsDual (f : RationalFeed J) (k : J) (x : J → ℝ) :
    ensemblePoints.mutateXPoint f.langlandsDual k (fun j => trop (toDual ((f.d j : ℝ) * x j))) =
      fun i => trop (toDual ((f.d i : ℝ) * if i = k then -x k else
        x i + max (f.ε i k) 0 * x k - f.ε i k * max (x k) 0)) := by
  funext i
  refine untrop_injective (ofDual.injective ?_)
  by_cases hi : i = k
  · subst hi
    simp [ensemblePoints.mutateXPoint]
  · simp only [ensemblePoints.mutateXPoint, langlandsDual, hi, if_false, untrop_mul, untrop_zpow,
      untrop_add, untrop_one, untrop_trop, Matrix.neg_apply, Matrix.transpose_apply]
    change (f.d i : ℝ) * x i + - -f.ε k i • max 0 (-Int.sign (-f.ε k i) • ((f.d k : ℝ) * x k)) = _
    have hd : (0 : ℝ) < f.d k := by exact_mod_cast f.d_pos k
    have hi0 : (0 : ℝ) < f.d i := by exact_mod_cast f.d_pos i
    have h : (f.d i : ℝ) * f.ε i k = -(f.d k * f.ε k i) := by
      exact_mod_cast ClusterTransformation.d_mul_ε_eq_neg f i k
    have hmax (y : ℝ) : max 0 ((f.d k : ℝ) * y) = f.d k * max y 0 := by
      rw [mul_max_of_nonneg _ _ hd.le, mul_zero, max_comm]
    have hx := max_zero_sub_max_neg_zero_eq_self (x k)
    simp only [neg_neg, Int.sign_neg, zsmul_eq_mul]
    rcases lt_trichotomy (f.ε k i) 0 with ha | ha | ha
    · have hb : 0 ≤ f.ε i k := by
        by_contra! hb
        have h1 := mul_neg_of_pos_of_neg hi0 (Int.cast_lt_zero (R := ℝ).2 hb)
        have h2 := mul_neg_of_pos_of_neg hd (Int.cast_lt_zero (R := ℝ).2 ha)
        linarith
      rw [Int.sign_eq_neg_one_of_neg ha, max_eq_left hb, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← mul_neg, hmax, ofDual_toDual]
      linear_combination (max (x k) 0 - x k) * h - f.ε k i * f.d k * hx
    · have hb : f.ε i k = 0 := by simpa [ha, hi0.ne'] using h
      simp [ha, hb]
    · have hb : f.ε i k ≤ 0 := by
        by_contra! hb
        have h1 := mul_pos hi0 (Int.cast_pos (R := ℝ).2 hb)
        have h2 := mul_pos hd (Int.cast_pos (R := ℝ).2 ha)
        linarith
      rw [Int.sign_eq_one_of_pos ha, max_eq_right hb, Int.cast_one, one_mul, hmax, ofDual_toDual]
      linear_combination max (x k) 0 * h

/-- **The chamber of a seed in terms of tropical points.** A point of `M°_ℝ` lies in the cluster
chamber of the seed reached by the mutations `ks` exactly when the real tropical point of `A^∨` with
the values `d j * x j` in the first torus has non-negative values at the exchangeable coordinates of
the torus reached by `ks`. -/
theorem mem_fockGoncharovChamber_iff_xPoint (f : RationalFeed J) {ex : Finset J} (ks : List ex)
    (x : J → ℝ) : x ∈ fockGoncharovChamber f.ε ks ↔ ∀ i ∈ ex, 0 ≤ ofDual (untrop
      ((ks.foldl (fun (p : RationalFeed J × (J → Tropical ℝᵒᵈ)) (k : ex) =>
        (ClusterTransformation.mutation p.1 k, ensemblePoints.mutateXPoint p.1 k p.2))
          (f.langlandsDual, fun j => trop (toDual ((f.d j : ℝ) * x j)))).2 i)) := by
  induction ks generalizing f x with
  | nil =>
    refine forall₂_congr fun i _ => ?_
    exact (mul_nonneg_iff_of_pos_left (Rat.cast_pos.2 (f.d_pos i))).symm
  | cons k ks ih =>
    rw [List.foldl_cons, mutateXPoint_langlandsDual, mutation_langlandsDual]
    refine Iff.trans ?_ (ih (ClusterTransformation.mutation f k) _)
    have hε : (ClusterTransformation.mutation f k).ε = matrixMutation id f.ε k := by
      ext i j
      simp only [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix,
        matrixMutation, Matrix.of_apply, id]
      congr
    rw [hε]
    exact Iff.rfl

end FurtherTheorems.ThetaBases
