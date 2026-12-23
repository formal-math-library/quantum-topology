/-
The base case of the refinement lemma: a sphere that misses the plane of a sum position.
-/
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongHalfTurn
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongExists
import Canon.Lemmas.Knot.SumPrinciple.SumPositionClosure
import Canon.Lemmas.Knot.SumPrinciple.SmoothSphereSum
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtLocal
import Canon.Lemmas.Knot.SumPrinciple.RefinementAlgebra
import Canon.Lemmas.Knot.SumPrinciple.SphereLevel
import Canon.Lemmas.Knot.SphereSurgery.Inside

/-!
# A sphere that misses the plane of a sum position

Let `(k₁, k₂, k)` be knots in sum position and let a smooth sphere `S` cut the sum `k` into two
types `X` and `Y`.  If `S` misses the plane `x₀ = 0` of the sum position, it lies on one side of
it, and then it cuts one of the two summands: the two splittings `(k₁, k₂)` and `(X, Y)` of `k`
have a common refinement, in which one of the four knots is trivial.

## Main statements

* `Knot.hasCommonRefinement_of_forall_neg`: the sphere lies on the left of the plane.
* `Knot.hasCommonRefinement_of_forall_pos`: the sphere lies on the right of the plane; the half
  turn about the third axis (`Knot.SplitsAlong.swapSides`) reduces this case to the first.
* `Knot.hasCommonRefinement_of_forall_ne`: the sphere misses the plane.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {k₁ k₂ k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- For two parameters `a` and `b` with negative cosine, the cosine is negative on the whole
interval `[a, b]` or on the whole interval `[b, a + 2π]`: of the two arcs into which `a` and `b`
cut a period, one consists of parameters with negative cosine. -/
theorem forall_cos_neg_or_forall_cos_neg (ha : Real.cos a < 0) (hb : Real.cos b < 0) :
    (∀ t ∈ Icc a b, Real.cos t < 0) ∨ ∀ t ∈ Icc b (a + 2 * Real.pi), Real.cos t < 0 := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos a (-(Real.pi / 2))
  simp only [zsmul_eq_mul, mem_Ioc] at hn
  have hpi := Real.pi_pos
  have hcos : ∀ t : ℝ, Real.cos (t + n * (2 * Real.pi)) = Real.cos t := fun t =>
    Real.cos_add_int_mul_two_pi t n
  -- the translate of `a` lies between `π / 2` and `3π / 2`
  have hs1 : Real.pi / 2 < a + n * (2 * Real.pi) := by
    by_contra hle
    have h1 : 0 < Real.cos (a + n * (2 * Real.pi)) :=
      Real.cos_pos_of_mem_Ioo ⟨hn.1, lt_of_le_of_ne (not_lt.1 hle) fun heq => by
        have h2 := hcos a
        rw [heq, Real.cos_pi_div_two] at h2
        linarith⟩
    rw [hcos] at h1
    linarith
  have hs2 : a + n * (2 * Real.pi) < 3 * Real.pi / 2 := by
    refine lt_of_le_of_ne (by linarith [hn.2]) fun heq => ?_
    have h2 := hcos a
    have h3 : Real.cos (3 * Real.pi / 2) = 0 := by
      have h4 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h4, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [heq, h3] at h2
    linarith
  by_cases hb' : b + n * (2 * Real.pi) < 3 * Real.pi / 2
  · refine Or.inl fun t ht => ?_
    rw [← hcos t]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])
  · refine Or.inr fun t ht => ?_
    -- the translate of `b` lies beyond `5π / 2`
    have hb2 : 5 * Real.pi / 2 < b + n * (2 * Real.pi) := by
      by_contra hle
      have h1 : 0 ≤ Real.cos (b + n * (2 * Real.pi) - 2 * Real.pi) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      rw [Real.cos_sub_two_pi, hcos] at h1
      linarith
    rw [← hcos t, ← Real.cos_sub_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])

/-- **A sphere on the left of the plane of a sum position.**  Let `(k₁, k₂, k)` be knots in sum
position and let a smooth sphere in the open half-space `x₀ < 0` cut `k` into the types `X` and
`Y`.  Then the splittings `(k₁, k₂)` and `(X, Y)` of `k` have a common refinement: the sphere
cuts the first summand. -/
theorem hasCommonRefinement_of_forall_neg (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0))
    (hS : IsSmoothSphere S) (hneg : ∀ p ∈ S, p 0 < 0) (h : SplitsAlong S k a b X Y) :
    HasCommonRefinement k₁ k₂ X Y := by
  have hP : HasFramedSumPrinciple S := hS.hasFramedSumPrinciple
  -- the case in which the arc `[a, b]` lies on the left
  have key : ∀ {a b : ℝ} {X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1},
      SplitsAlong S k a b X Y → (∀ t ∈ Icc a b, Real.cos t < 0) →
      HasCommonRefinement k₁ k₂ X Y := by
    intro a b X Y h hab
    have hcr : CrossesAt S (k 0) a ∧ CrossesAt S (k 0) b := by
      obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := h
      have h1 := hτ.crossesAt_of_comp hj' hφ.contDiff hφ.deriv_pos
      rwa [hφ.apply_left, hφ.apply_right] at h1
    have hconn : IsPreconnected (S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0}) := by
      have hSV : S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0} = S :=
        inter_eq_left.2 fun p hp => hneg p hp
      rw [hSV]
      exact hS.isConnected.isPreconnected
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const
    obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, hτV, h₁, h₂⟩ :=
      exists_witness_of_crossesAt hS hopen hconn h.lt h.lt_add (fun t ht => h.exists_eq_of_mem ht)
        (hneg _ h.mem_left) (hneg _ h.mem_right) hcr.1 hcr.2
    have hsplit : SplitsAlong S k a b κ₁ κ₂ :=
      ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, .refl _, .refl _⟩
    obtain ⟨hX, hY⟩ := hsplit.unique hP h
    obtain ⟨M, hM₁, hM₂⟩ := exists_isConnectedSum_of_isSumPosition_left hP hk hφ hj' hτ h₁ h₂
      hneg (fun x => hτV (mem_range_self x)) hab
    exact (HasCommonRefinement.of_left_summand hM₁ hM₂).congr (.refl _) (.refl _) hX hY
  -- the two cutting parameters lie on the left
  have hcos : ∀ t, k 0 t ∈ S → Real.cos t < 0 := fun t ht =>
    lt_of_le_of_ne ((hk.apply_zero_nonpos_iff t).1 (hneg _ ht).le) fun h0 =>
      (hneg _ ht).ne ((hk.apply_zero_eq_zero_iff t).2 h0)
  rcases forall_cos_neg_or_forall_cos_neg (hcos a h.mem_left) (hcos b h.mem_right) with
    hab | hab
  · exact key h hab
  · exact (key h.swap hab).symm

/-- The image of a smooth sphere under the half turn about the third axis is a smooth sphere. -/
theorem IsSmoothSphere.image_rotZ_pi (hS : IsSmoothSphere S) :
    IsSmoothSphere (rotZ Real.pi '' S) := by
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := rotZ Real.pi
      invFun := rotZ (-Real.pi)
      left_inv := rotZ_neg_rotZ Real.pi
      right_inv := fun p => by
        have h := rotZ_neg_rotZ (-Real.pi) p
        rwa [neg_neg] at h
      contMDiff_toFun := (rotZ Real.pi).contDiff.contMDiff
      contMDiff_invFun := (rotZ (-Real.pi)).contDiff.contMDiff }
  exact hS.image_diffeomorph Φ

/-- **A sphere on the right of the plane of a sum position.**  Let `(k₁, k₂, k)` be knots in sum
position and let a smooth sphere in the open half-space `0 < x₀` cut `k` into the types `X` and
`Y`.  Then the splittings `(k₁, k₂)` and `(X, Y)` of `k` have a common refinement: the half turn
about the third axis exchanges the two sides of the plane and the two summands. -/
theorem hasCommonRefinement_of_forall_pos (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0))
    (hS : IsSmoothSphere S) (hpos : ∀ p ∈ S, 0 < p 0) (h : SplitsAlong S k a b X Y) :
    HasCommonRefinement k₁ k₂ X Y := by
  have hneg : ∀ p ∈ rotZ Real.pi '' S, p 0 < 0 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [rotZ_pi_apply_zero]
    linarith [hpos q hq]
  have hk' : IsSumPosition (k₂.swapSides 0) (k₁.swapSides 0) (k.swapSides 0) := hk.swap
  have h1 : HasCommonRefinement k₂.swapSides k₁.swapSides X Y :=
    hasCommonRefinement_of_forall_neg hk' hS.image_rotZ_pi hneg h.swapSides
  exact (h1.congr k₂.isotopic_swapSides k₁.isotopic_swapSides (.refl _)
    (.refl _)).transpose.symm.transpose

/-- **The base case of the refinement lemma.**  Let `(k₁, k₂, k)` be knots in sum position and
let a smooth sphere that misses the plane `x₀ = 0` cut `k` into the types `X` and `Y`.  Then the
splittings `(k₁, k₂)` and `(X, Y)` of `k` have a common refinement. -/
theorem hasCommonRefinement_of_forall_ne (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0))
    (hS : IsSmoothSphere S) (h0 : ∀ p ∈ S, p 0 ≠ 0) (h : SplitsAlong S k a b X Y) :
    HasCommonRefinement k₁ k₂ X Y := by
  rcases hS.lt_or_gt_of_forall_ne h0 with hneg | hpos
  · exact hasCommonRefinement_of_forall_neg hk hS hneg h
  · exact hasCommonRefinement_of_forall_pos hk hS hpos h

end Knot
