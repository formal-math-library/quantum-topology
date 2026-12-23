/-
Existence of connected sums and the unit law.
-/
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Connected sums exist, and the trivial knot is a unit

Every knot in `ℝ³` is isotopic to a right-capped knot (`Knot.exists_isotopic_isRightCapped`).
Hence:

* `Knot.isConnectedSum_unknot_right`, `Knot.isConnectedSum_unknot_left`: every knot is a connected
  sum of itself and the trivial knot, in either order;
* `Knot.exists_isConnectedSum`: any two knots have a connected sum;
* `Knot.exists_isIteratedConnectedSum`: every finite list of knots has a connected sum;
* `Knot.IsConnectedSum.not_isPrime`: a connected sum of two nontrivial knots is not prime;
  `Knot.exists_isConnectedSum_trefoil_not_isPrime`: the two trefoils have such a sum.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Every knot in `ℝ³` is isotopic to a right-capped knot: first to a knot that contains a
straight segment and lies on one side of a plane through it, then, by a reparametrization and a
family of special conformal maps, to a knot that contains half of the round circle. -/
theorem exists_isotopic_isRightCapped
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB K ∧ IsRightCapped (k 0) := by
  obtain ⟨k, hk, h⟩ := exists_isotopic_rightCap K
  exact ⟨k, hk, h⟩

/-- The trivial knot is a right unit for the connected sum: every knot is a connected sum of
itself and the trivial knot. -/
theorem isConnectedSum_unknot_right
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsConnectedSum K unknot K := by
  obtain ⟨k, hk, h⟩ := exists_isotopic_isRightCapped K
  exact isConnectedSum_unknot_right_of_isRightCapped hk h

/-- The trivial knot is a left unit for the connected sum: every knot is a connected sum of the
trivial knot and itself. -/
theorem isConnectedSum_unknot_left
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsConnectedSum unknot K K :=
  (isConnectedSum_unknot_right K).comm

/-- Any two knots in `ℝ³` have a connected sum. -/
theorem exists_isConnectedSum
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ K := by
  obtain ⟨k₁, hk₁, h₁⟩ := exists_isotopic_isRightCapped K₁
  obtain ⟨k₂, hk₂, h₂⟩ := exists_isotopic_isRightCapped K₂
  exact exists_isConnectedSum_of_isRightCapped hk₁ h₁ hk₂ h₂

/-- Every finite list of knots in `ℝ³` has a connected sum. -/
theorem exists_isIteratedConnectedSum
    (Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsIteratedConnectedSum Ps K := by
  induction Ps with
  | nil => exact ⟨unknot, Link.IsotopicB.refl unknot⟩
  | cons P Ps ih =>
    cases Ps with
    | nil => exact ⟨P, Link.IsotopicB.refl P⟩
    | cons Q Qs =>
      obtain ⟨K', hK'⟩ := ih
      obtain ⟨K, hK⟩ := exists_isConnectedSum P K'
      exact ⟨K, K', hK', hK⟩

/-- A knot is the connected sum of the list made of itself and trivial knots: here with one
trivial knot on either side. -/
theorem isIteratedConnectedSum_unknot_cons_unknot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsIteratedConnectedSum [unknot, K, unknot] K :=
  ⟨K, ⟨unknot, Link.IsotopicB.refl unknot, isConnectedSum_unknot_right K⟩,
    isConnectedSum_unknot_left K⟩

/-- A connected sum of two nontrivial knots is not prime. -/
theorem IsConnectedSum.not_isPrime
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₁ : ¬K₁.IsotopicB unknot) (h₂ : ¬K₂.IsotopicB unknot) :
    ¬IsPrime K := fun hK => (hK K₁ K₂ h).elim h₁ h₂

/-- Knots that are not prime exist: the two trefoils have connected sums, and none of them is
prime, because the trefoils are knotted. -/
theorem exists_isConnectedSum_trefoil_not_isPrime :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum leftTrefoil rightTrefoil K ∧ ¬IsPrime K := by
  obtain ⟨K, hK⟩ := exists_isConnectedSum leftTrefoil rightTrefoil
  exact ⟨K, hK, hK.not_isPrime not_isotopic_leftTrefoil_unknot not_isotopic_rightTrefoil_unknot⟩

end Knot
