/-
The first two Reidemeister moves and the homology of the odd cube on the arcs.
-/
import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.Odd.MoveFaces

/-!
# Oriented curls and bigons in the point model

For any signs with the prescribed products of a code with a curl or a bigon, the cube on its
arcs has, in the degrees shifted by the crossing signs, the homology of the cube of the smaller
code with the restricted arrows and signs.  So the two oriented codes are related in the sense
of `KhovanovOdd.IsPointRelated`.

## Main results

* `KhovanovOdd.isPointRelated_of_orientedCurl`: the first move.
* `KhovanovOdd.isPointRelated_of_orientedBigon`: the second move.
-/

namespace KhovanovOdd

open Diagram KhovanovB

universe u

variable (R : Type u) [CommRing R] {X Y : Σ D : PD, D.Orientation}
  {k : Y.1.Crossing → ZMod 4} {ty : Bool} {ε : Y.1.State → Y.1.Crossing → ℤˣ}

/-- **Oriented first moves.**  An oriented code with a curl added is related to the code without
it. -/
theorem isPointRelated_of_orientedCurl {ccw firstOver : Bool}
    (h : PD.IsOrientedMove (.inl (ccw, firstOver)) X Y) (hY : IsPointSign Y.1 k ty ε)
    (hk : ∀ c, Y.1.isOver (c, k c) = false) : IsPointRelated R Y X := by
  have hadd := h.addsCurl
  obtain ⟨hp, hn⟩ := card_filter_sign_of_orientedCurl h
  generalize (ccw != firstOver) = positive at hadd hp hn
  obtain ⟨f, r, κ, ext, φ, W, Z, hC, hF, hdart, hover⟩ := exists_isCurl_marks hadd k
  refine ⟨k, ty, ε, hY, _, ty, _, hY.restrict hF hdart, hk, isOver_pullArrows hover hk,
    fun i j => ?_⟩
  cases positive with
  | true =>
    simp only [if_true, add_zero] at hp hn
    rw [Bool.not_true] at hC
    obtain ⟨e₁⟩ := nonempty_homologyEquiv_circleCube_curl_merge (isPointCube_marks Y.1 k)
      Y.1.circleOf_surjective (hY.isOddSign R) hC (rawDegree Y j) (rawHeight Y i)
    obtain ⟨e₂⟩ := nonempty_homologyEquiv_pointHomology_face R hY hF hdart _ _ _ _
    have hi : rawHeight X i = rawHeight Y i := by simp [rawHeight, hn]
    have hj : rawDegree X j = rawDegree Y j + 1 := by
      simp only [rawDegree, hp, hn]
      push_cast
      ring
    rw [hi, hj]
    exact ⟨e₁.trans e₂⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, add_zero] at hp hn
    rw [Bool.not_false] at hC
    obtain ⟨e₁⟩ := nonempty_homologyEquiv_circleCube_curl_split (isPointCube_marks Y.1 k)
      Y.1.circleOf_surjective (hY.isOddSign R) hC (rawDegree Y j) (rawHeight X i)
    obtain ⟨e₂⟩ := nonempty_homologyEquiv_pointHomology_face R hY hF hdart _ _ _ _
    have hi : rawHeight Y i = rawHeight X i + 1 := by
      simp only [rawHeight, hn]
      push_cast
      ring
    have hj : rawDegree X j = rawDegree Y j - 2 := by
      simp only [rawDegree, hp, hn]
      push_cast
      ring
    rw [hi, hj]
    exact ⟨e₁.trans e₂⟩

/-- **Oriented second moves.**  An oriented code with a bigon added is related to the code
without it. -/
theorem isPointRelated_of_orientedBigon {parallel firstPositive : Bool}
    (h : PD.IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y)
    (hY : IsPointSign Y.1 k ty ε) (hk : ∀ c, Y.1.isOver (c, k c) = false) :
    IsPointRelated R Y X := by
  obtain ⟨a, b, W, A, B, f, r, ext, φ, hB, hF, hdart, hover, hfa, hfb, hcases⟩ :=
    exists_isBigon_marks h.addsBigon k
  refine ⟨k, ty, ε, hY, _, ty, _, hY.restrict hF hdart, hk, isOver_pullArrows hover hk,
    fun i j => ?_⟩
  obtain ⟨hp, hn⟩ := card_filter_sign_of_orientedBigon h
  obtain ⟨e₁⟩ := nonempty_homologyEquiv_circleCube_bigon (isPointCube_marks Y.1 k)
    Y.1.circleOf_surjective (hY.isOddSign R) hB hF.inj hF.ext_apply hF.ext_update hfa hfb hcases
    (rawDegree Y j) (rawHeight X i)
  obtain ⟨e₂⟩ := nonempty_homologyEquiv_pointHomology_face R hY hF hdart _ _ _ _
  have hi : rawHeight Y i = rawHeight X i + 1 := by
    simp only [rawHeight, hn]
    push_cast
    ring
  have hj : rawDegree X j = rawDegree Y j - 1 := by
    simp only [rawDegree, hp, hn]
    push_cast
    ring
  rw [hi, hj]
  exact ⟨e₁.trans e₂⟩

end KhovanovOdd
