/-
The connected sum of knot types: transfer from knots given as periodic curves.
-/
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Knot.PrimeGenus

/-!
# The connected sum of knot types

The relation `KnotType.IsConnectedSum` between knot types is read off representatives by
`Knot.IsConnectedSum`, the connected sum of knots given as periodic curves.  This file carries
the theory of the latter over to knot types: connected sums of knot types exist, are unique, and
the operation is commutative and associative with the trivial knot type as unit; a knot type is
prime exactly when its representatives are nontrivial prime knots.

## Main statements

* `KnotType.isConnectedSum_knotType_iff`: the two connected sum relations agree.
* `KnotType.exists_isConnectedSum`, `KnotType.IsConnectedSum.unique`: any two knot types have
  exactly one connected sum.
* `KnotType.IsConnectedSum.comm`, `KnotType.IsConnectedSum.assoc`,
  `KnotType.isConnectedSum_unknot_right_iff`, `KnotType.isConnectedSum_unknot_left_iff`: the laws
  of a commutative monoid.
* `KnotType.IsConnectedSum.eq_unknot`: the summands of the trivial knot type are trivial.
* `KnotType.isPrime_knotType_iff`: primality of a knot type in terms of a representative.
-/

open scoped Manifold

namespace KnotType

variable {K₁ K₂ K₃ K K' A B : KnotType}

/-- **The two connected sum relations agree.**  The knot type of `k` is a connected sum of the
knot types of `k₁` and `k₂` exactly when the knot `k` is a connected sum of the knots `k₁` and
`k₂`. -/
theorem isConnectedSum_knotType_iff
    {k₁ k₂ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum k₁.knotType k₂.knotType k.knotType ↔ Knot.IsConnectedSum k₁ k₂ k := by
  constructor
  · rintro ⟨l₁, l₂, l, h₁, h₂, h₃, h⟩
    exact h.congr (Knot.Link.knotType_eq_iff.1 h₁) (Knot.Link.knotType_eq_iff.1 h₂)
      (Knot.Link.knotType_eq_iff.1 h₃)
  · intro h
    exact ⟨k₁, k₂, k, rfl, rfl, rfl, h⟩

/-- Any two knot types have a connected sum. -/
theorem exists_isConnectedSum (K₁ K₂ : KnotType) : ∃ K, IsConnectedSum K₁ K₂ K := by
  obtain ⟨k₁, rfl⟩ := Knot.Link.knotType_surjective K₁
  obtain ⟨k₂, rfl⟩ := Knot.Link.knotType_surjective K₂
  obtain ⟨k, hk⟩ := Knot.exists_isConnectedSum k₁ k₂
  exact ⟨k.knotType, isConnectedSum_knotType_iff.2 hk⟩

/-- The connected sum of two knot types is unique. -/
theorem IsConnectedSum.unique (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁ K₂ K') :
    K = K' := by
  obtain ⟨k₁, k₂, k, rfl, rfl, rfl, hk⟩ := h
  obtain ⟨l₁, l₂, l, h₁, h₂, rfl, hl⟩ := h'
  exact Knot.Link.knotType_eq_iff.2 (hk.isotopic_of_isotopic hl
    (Knot.Link.knotType_eq_iff.1 h₁.symm) (Knot.Link.knotType_eq_iff.1 h₂.symm))

/-- The connected sum of knot types is commutative. -/
theorem IsConnectedSum.comm (h : IsConnectedSum K₁ K₂ K) : IsConnectedSum K₂ K₁ K := by
  obtain ⟨k₁, k₂, k, rfl, rfl, rfl, hk⟩ := h
  exact ⟨k₂, k₁, k, rfl, rfl, rfl, hk.comm⟩

/-- The connected sum of knot types is commutative. -/
theorem isConnectedSum_comm : IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₂ K₁ K :=
  ⟨IsConnectedSum.comm, IsConnectedSum.comm⟩

/-- Every knot type is the connected sum of itself and the trivial knot type. -/
theorem isConnectedSum_unknot_right (K : KnotType) : IsConnectedSum K unknot K := by
  obtain ⟨k, rfl⟩ := Knot.Link.knotType_surjective K
  exact ⟨k, Knot.unknot, k, rfl, Knot.knotType_unknot, rfl, Knot.isConnectedSum_unknot_right k⟩

/-- The trivial knot type is a right unit: the connected sum of `K` and the trivial knot type is
`K`, and nothing else. -/
theorem isConnectedSum_unknot_right_iff : IsConnectedSum K unknot K' ↔ K = K' :=
  ⟨fun h => (isConnectedSum_unknot_right K).unique h, fun h => h ▸ isConnectedSum_unknot_right K⟩

/-- The trivial knot type is a left unit: the connected sum of the trivial knot type and `K` is
`K`, and nothing else. -/
theorem isConnectedSum_unknot_left_iff : IsConnectedSum unknot K K' ↔ K = K' :=
  isConnectedSum_comm.trans isConnectedSum_unknot_right_iff

/-- The connected sum of knot types is associative: a connected sum of `A` and `K₃`, where `A`
is a connected sum of `K₁` and `K₂`, is a connected sum of `K₁` and of the connected sum of `K₂`
and `K₃`. -/
theorem IsConnectedSum.assoc (h₁ : IsConnectedSum K₁ K₂ A) (h₂ : IsConnectedSum A K₃ K) :
    ∃ B, IsConnectedSum K₂ K₃ B ∧ IsConnectedSum K₁ B K := by
  obtain ⟨k₁, k₂, a, rfl, rfl, rfl, ha⟩ := h₁
  obtain ⟨a', k₃, k, ha', rfl, rfl, hk⟩ := h₂
  obtain ⟨b, hb, hk'⟩ := ha.assoc (hk.congr (Knot.Link.knotType_eq_iff.1 ha')
    (Knot.Link.IsotopicB.refl k₃) (Knot.Link.IsotopicB.refl k))
  exact ⟨b.knotType, ⟨k₂, k₃, b, rfl, rfl, rfl, hb⟩, ⟨k₁, b, k, rfl, rfl, rfl, hk'⟩⟩

/-- The summands of the trivial knot type are trivial: the trivial knot is not a connected sum
of two knots one of which is knotted. -/
theorem IsConnectedSum.eq_unknot (h : IsConnectedSum K₁ K₂ unknot) :
    K₁ = unknot ∧ K₂ = unknot := by
  obtain ⟨k₁, k₂, k, rfl, rfl, hk, hs⟩ := h
  have h' := hs.isotopic_unknot (Knot.knotType_eq_unknot_iff.1 hk)
  exact ⟨Knot.knotType_eq_unknot_iff.2 h'.1, Knot.knotType_eq_unknot_iff.2 h'.2⟩

/-- **Prime knot types and prime knots.**  The knot type of a knot `k` is prime exactly when `k`
is knotted and is prime as a knot given by a periodic curve, that is, is not a connected sum of
two knotted knots. -/
theorem isPrime_knotType_iff
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsPrime k.knotType ↔ ¬k.IsotopicB Knot.unknot ∧ Knot.IsPrime k := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun hk => h0 (Knot.knotType_eq_unknot_iff.2 hk), fun k₁ k₂ hs => ?_⟩
    exact (h k₁.knotType k₂.knotType (isConnectedSum_knotType_iff.2 hs)).imp
      Knot.knotType_eq_unknot_iff.1 Knot.knotType_eq_unknot_iff.1
  · rintro ⟨h0, h⟩
    refine ⟨fun hk => h0 (Knot.knotType_eq_unknot_iff.1 hk), fun K₁ K₂ hs => ?_⟩
    obtain ⟨k₁, rfl⟩ := Knot.Link.knotType_surjective K₁
    obtain ⟨k₂, rfl⟩ := Knot.Link.knotType_surjective K₂
    exact (h k₁ k₂ (isConnectedSum_knotType_iff.1 hs)).imp
      Knot.knotType_eq_unknot_iff.2 Knot.knotType_eq_unknot_iff.2

/-- The trivial knot type is not prime. -/
theorem not_isPrime_unknot : ¬IsPrime unknot := fun h => h.1 rfl

/-- A connected sum of two nontrivial knot types is not prime. -/
theorem IsConnectedSum.not_isPrime (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ ≠ unknot)
    (h₂ : K₂ ≠ unknot) : ¬IsPrime K := fun hK => (hK.2 K₁ K₂ h).elim h₁ h₂

/-- A connected sum of two knot types, one of which is nontrivial, is nontrivial. -/
theorem IsConnectedSum.ne_unknot_of_left (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ ≠ unknot) :
    K ≠ unknot := by
  rintro rfl
  exact h₁ h.eq_unknot.1

end KnotType
