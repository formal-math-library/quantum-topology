/-
Positivity of universal pairings from chains of real functions.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Complexity

/-!
# Chains of real functions

Let `c i` be real functions of closed manifolds, indexed by a well-ordered type.  The defect of
`c i` on two manifolds `P`, `Q` with the same boundary is `2 c i (PQ) - c i (PP) - c i (QQ)`.  If
the first defect which is not zero is always negative, and the defects of different manifolds do
not all vanish, then the universal pairing is positive.  Families of numbers whose first non-zero
member is negative are closed under finite sums, and a sum vanishes only if all its terms do; so
the condition may be checked on the blocks into which two manifolds are cut.

## Main definitions

* `UniversalPairing.LeadsNegative d`: the first non-zero number among the `d i` is negative.
* `UniversalPairing.defect c P Q`: the defect of `c` on two manifolds with the same boundary.

## Main results

* `UniversalPairing.leadsNegative_sum`, `UniversalPairing.eq_zero_of_leadsNegative_sum`: sums.
* `UniversalPairing.self_ne_zero_of_leadsNegative`: positivity from a chain.
-/

open BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

section Numbers

variable {ι κ : Type*} [LinearOrder ι]

/-- The first non-zero number of the family, if there is one, is negative. -/
def LeadsNegative (d : ι → ℝ) : Prop :=
  ∀ i, (∀ j < i, d j = 0) → d i ≤ 0

/-- If a finite sum of families with negative leading numbers vanishes before `i`, then so does
every one of them. -/
theorem LeadsNegative.eq_zero_of_sum [WellFoundedLT ι] {s : Finset κ} {d : κ → ι → ℝ}
    (h : ∀ k ∈ s, LeadsNegative (d k)) {i : ι} (hi : ∀ j < i, ∑ k ∈ s, d k j = 0) :
    ∀ j < i, ∀ k ∈ s, d k j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro hj k hk
    have hle : ∀ k ∈ s, d k j ≤ 0 := fun k hk => h k hk j fun l hl => ih l hl (hl.trans hj) k hk
    exact (Finset.sum_eq_zero_iff_of_nonpos hle).1 (hi j hj) k hk

/-- A finite sum of families with negative leading numbers has a negative leading number. -/
theorem leadsNegative_sum [WellFoundedLT ι] {s : Finset κ} {d : κ → ι → ℝ}
    (h : ∀ k ∈ s, LeadsNegative (d k)) : LeadsNegative fun i => ∑ k ∈ s, d k i := fun i hi =>
  Finset.sum_nonpos fun k hk => h k hk i fun j hj => LeadsNegative.eq_zero_of_sum h hi j hj k hk

/-- A finite sum of families with negative leading numbers vanishes only if all its terms do. -/
theorem eq_zero_of_leadsNegative_sum [WellFoundedLT ι] {s : Finset κ} {d : κ → ι → ℝ}
    (h : ∀ k ∈ s, LeadsNegative (d k)) (h0 : ∀ i, ∑ k ∈ s, d k i = 0) (i : ι) {k : κ}
    (hk : k ∈ s) : d k i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonpos fun k hk => h k hk i fun j hj =>
    LeadsNegative.eq_zero_of_sum h (fun j _ => h0 j) j hj k hk).1 (h0 i) k hk

end Numbers

variable {m : ℕ} {S : ClosedOrientedManifold m} {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]

/-- The **defect** of a real function of closed manifolds on two manifolds with boundary `S`:
twice its value on their union, less the values on the two doubles. -/
def defect (c : DiffeoClass (m + 1) → ℝ) (P Q : SigmaManifold.Class S) : ℝ :=
  2 * c (unionClass P Q) - c (unionClass P P) - c (unionClass Q Q)

/-- Functions of closed manifolds whose defects have a negative leading number are lexicographically
dominant, up to the relation which holds when all the defects vanish. -/
theorem dominates_of_leadsNegative {c : ι → DiffeoClass (m + 1) → ℝ} {P Q : SigmaManifold.Class S}
    {E : Prop} (h : LeadsNegative fun i => defect (c i) P Q)
    (h0 : (∀ i, defect (c i) P Q = 0) → E) :
    (toLex (fun i => c i (unionClass P Q)) < toLex (fun i => c i (unionClass P P)) ∨
      toLex (fun i => c i (unionClass P Q)) < toLex (fun i => c i (unionClass Q Q))) ∨
    (toLex (fun i => c i (unionClass P Q)) = toLex (fun i => c i (unionClass P P)) ∧
      toLex (fun i => c i (unionClass P Q)) = toLex (fun i => c i (unionClass Q Q)) ∧ E) := by
  classical
  have hdef : ∀ i, c i (unionClass P Q) = c i (unionClass P P) →
      c i (unionClass P Q) = c i (unionClass Q Q) → defect (c i) P Q = 0 := fun i h1 h2 => by
    rw [defect, ← h1, ← h2]
    ring
  by_cases hall : ∀ i, c i (unionClass P Q) = c i (unionClass P P) ∧
      c i (unionClass P Q) = c i (unionClass Q Q)
  · exact Or.inr ⟨congrArg toLex (funext fun i => (hall i).1),
      congrArg toLex (funext fun i => (hall i).2), h0 fun i => hdef i (hall i).1 (hall i).2⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min
    {i | ¬ (c i (unionClass P Q) = c i (unionClass P P) ∧
      c i (unionClass P Q) = c i (unionClass Q Q))} (not_forall.1 hall)
  have heq : ∀ j < i, c j (unionClass P Q) = c j (unionClass P P) ∧
      c j (unionClass P Q) = c j (unionClass Q Q) := fun j hj =>
    not_not.1 fun h' => hmin j h' hj
  have hle : defect (c i) P Q ≤ 0 := h i fun j hj => hdef j (heq j hj).1 (heq j hj).2
  rw [defect] at hle
  refine Or.inl ?_
  by_cases h1 : c i (unionClass P Q) < c i (unionClass P P)
  · exact Or.inl ⟨i, fun j hj => (heq j hj).1, h1⟩
  have h2 : c i (unionClass P Q) < c i (unionClass Q Q) := by
    by_contra h2
    exact hi ⟨by linarith, by linarith⟩
  exact Or.inr ⟨i, fun j hj => (heq j hj).2, h2⟩

/-- **Positivity from a chain of functions**: it is enough that on different manifolds which no
finite group tells apart the first non-zero defect exists and is negative. -/
theorem self_ne_zero_of_leadsNegative (c : ι → DiffeoClass (m + 1) → ℝ)
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f)
    (hc : ∀ P Q : SigmaManifold.Class S, SameBundles P Q →
      LeadsNegative (fun i => defect (c i) P Q) ∧ ((∀ i, defect (c i) P Q = 0) → P = Q))
    {x : SigmaManifold.Class S →₀ ℂ} (hx : x ≠ 0) : f x x ≠ 0 :=
  self_ne_zero_of_dominates_sameBundles (c := fun z => toLex fun i => c i z) hf hx
    fun P _ Q _ hPQ h => (dominates_of_leadsNegative (hc P Q h).1 (hc P Q h).2).resolve_right
      fun h' => hPQ h'.2.2

end UniversalPairing
