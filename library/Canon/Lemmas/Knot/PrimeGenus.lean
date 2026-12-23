/-
Prime knots and the genus: the trivial knot and the knots of genus one are prime, and every knot
is a connected sum of nontrivial prime knots.
-/
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.GenusSum
import Canon.Lemmas.Knot.GenusZero

/-!
# Prime knots and the genus

The genus of knots of `ℝ³` is additive under connected sum
(`Knot.genus_eq_add_of_isConnectedSum`) and vanishes exactly on the trivial knots
(`Knot.genus_eq_zero_iff_isotopic_unknot`).  So the two summands of a trivial knot are trivial,
a knot of genus one is prime, and a knot which is neither trivial nor prime is a connected sum
of two knots of smaller genus; by induction on the genus every knot is a connected sum of a
finite list of nontrivial prime knots.

## Main statements

* `Knot.IsConnectedSum.isotopic_unknot`: the summands of a trivial knot are trivial.
* `Knot.isPrime_unknot`: the trivial knot is prime.
* `Knot.isPrime_of_genus_eq_one`: a knot of genus one is prime.
* `Knot.IsIteratedConnectedSum.genus_eq_sum`, `Knot.IsIteratedConnectedSum.length_le_genus`:
  the genus of a connected sum of a list of knots is the sum of their genera, so a knot is a
  connected sum of at most as many nontrivial knots as its genus.
* `Knot.exists_isIteratedConnectedSum_isPrime`: every knot is a connected sum of a finite list of
  nontrivial prime knots.
-/

open scoped Manifold

namespace Knot

variable {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The two summands of a trivial knot are trivial. -/
theorem IsConnectedSum.isotopic_unknot (h : IsConnectedSum K₁ K₂ K) (hK : K.IsotopicB unknot) :
    K₁.IsotopicB unknot ∧ K₂.IsotopicB unknot := by
  have h0 := (genus_eq_zero_iff_isotopic_unknot K).2 hK
  have hadd := genus_eq_add_of_isConnectedSum h
  exact ⟨(genus_eq_zero_iff_isotopic_unknot K₁).1 (by omega),
    (genus_eq_zero_iff_isotopic_unknot K₂).1 (by omega)⟩

/-- The trivial knot is prime. -/
theorem isPrime_unknot : IsPrime unknot :=
  fun _ _ h => Or.inl (h.isotopic_unknot (Link.IsotopicB.refl unknot)).1

/-- A knot of genus one is prime. -/
theorem isPrime_of_genus_eq_one (h1 : genus K = 1) : IsPrime K := by
  intro K₁ K₂ h
  have hadd := genus_eq_add_of_isConnectedSum h
  rcases (by omega : genus K₁ = 0 ∨ genus K₂ = 0) with h0 | h0
  · exact Or.inl ((genus_eq_zero_iff_isotopic_unknot K₁).1 h0)
  · exact Or.inr ((genus_eq_zero_iff_isotopic_unknot K₂).1 h0)

/-- The genus of a connected sum of the knots of a list is the sum of the genera of the knots
of the list. -/
theorem IsIteratedConnectedSum.genus_eq_sum
    {Ps : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)} (h : IsIteratedConnectedSum Ps K) :
    genus K = (Ps.map genus).sum := by
  induction Ps generalizing K with
  | nil =>
    exact (genus_eq_zero_iff_isotopic_unknot K).2 (isIteratedConnectedSum_nil.1 h)
  | cons P Ps ih =>
    obtain ⟨K', hK', hs⟩ := isIteratedConnectedSum_cons.1 h
    rw [genus_eq_add_of_isConnectedSum hs, ih hK', List.map_cons, List.sum_cons]

/-- A knot that is a connected sum of nontrivial knots has at most as many summands as its
genus. -/
theorem IsIteratedConnectedSum.length_le_genus
    {Ps : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)} (h : IsIteratedConnectedSum Ps K)
    (hP : ∀ P ∈ Ps, ¬P.IsotopicB unknot) : Ps.length ≤ genus K := by
  rw [h.genus_eq_sum, ← List.length_map (f := genus)]
  refine List.length_le_sum_of_one_le _ fun n hn => ?_
  obtain ⟨P, hPs, rfl⟩ := List.mem_map.1 hn
  exact Nat.one_le_iff_ne_zero.2 (mt (genus_eq_zero_iff_isotopic_unknot P).1 (hP P hPs))

/-- **Existence of prime decompositions.**  Every knot of `ℝ³` is a connected sum of a finite
list of nontrivial prime knots; the list is empty for a trivial knot. -/
theorem exists_isIteratedConnectedSum_isPrime (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ Ps : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ P ∈ Ps, IsPrime P ∧ ¬P.IsotopicB unknot) ∧ IsIteratedConnectedSum Ps K := by
  induction hn : genus K using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    by_cases hK : K.IsotopicB unknot
    · exact ⟨[], by simp, isIteratedConnectedSum_nil.2 hK⟩
    by_cases hp : IsPrime K
    · exact ⟨[K], by simpa using ⟨hp, hK⟩, isIteratedConnectedSum_singleton.2
        (Link.IsotopicB.refl K)⟩
    obtain ⟨K₁, K₂, h₁, h₂, hs⟩ := not_not.1 (mt isPrime_iff_not_exists.2 hp)
    have hadd := genus_eq_add_of_isConnectedSum hs
    have g₁ : genus K₁ ≠ 0 := mt (genus_eq_zero_iff_isotopic_unknot K₁).1 h₁
    have g₂ : genus K₂ ≠ 0 := mt (genus_eq_zero_iff_isotopic_unknot K₂).1 h₂
    obtain ⟨Ps, hPs, hsum₁⟩ := ih (genus K₁) (by omega) K₁ rfl
    obtain ⟨Qs, hQs, hsum₂⟩ := ih (genus K₂) (by omega) K₂ rfl
    refine ⟨Ps ++ Qs, fun P hP => ?_, isIteratedConnectedSum_append.2 ⟨K₁, K₂, hsum₁, hsum₂, hs⟩⟩
    rcases List.mem_append.1 hP with hP | hP
    · exact hPs P hP
    · exact hQs P hP

end Knot
