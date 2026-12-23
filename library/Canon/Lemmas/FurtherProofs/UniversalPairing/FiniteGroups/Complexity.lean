/-
The complexity of unions along a surface given by the flat bundles of all finite groups.
-/
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# The complexity of all finite groups

The masses of the flat bundles of all finite groups make up one complexity of closed manifolds
with values in a linear order.  On the unions along `S` it is diagonally dominant up to equality
of all masses of bundles with given restriction to `S`.  Hence a universal pairing is positive as
soon as some complexity is dominant on the pairs of `S`-manifolds which no finite group tells
apart.

## Main definitions

* `UniversalPairing.SameBundles P Q`: no finite group tells the two classes apart.

## Main results

* `UniversalPairing.exists_dominatesUpTo_sameBundles`: the complexity.
* `UniversalPairing.self_ne_zero_of_dominates_sameBundles`: positivity from a complexity which is
  dominant on classes with the same bundles.
-/

open Function Set BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- No finite group tells the two classes of `S`-manifolds apart: for every one of them the
bundles with a given restriction to `S` have the same mass on representatives of both. -/
def SameBundles (P Q : SigmaManifold.Class S) : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    boundaryMass G (Quotient.out P) = boundaryMass G (Quotient.out Q)

/-- The condition can be read on any representatives. -/
theorem sameBundles_mk {A B : SigmaManifold S} :
    SameBundles (SigmaManifold.Class.mk A) (SigmaManifold.Class.mk B) ↔
      ∀ (G : Type) [Group G] [Finite G], boundaryMass G A = boundaryMass G B := by
  have hA : (Quotient.out (SigmaManifold.Class.mk A)).Equiv A :=
    SigmaManifold.Class.mk_eq_mk.1 (Quotient.out_eq _)
  have hB : (Quotient.out (SigmaManifold.Class.mk B)).Equiv B :=
    SigmaManifold.Class.mk_eq_mk.1 (Quotient.out_eq _)
  refine forall_congr' fun G => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [boundaryMass_eq_of_equiv G hA, boundaryMass_eq_of_equiv G hB]

/-- **The complexity of all finite groups**: it is dominant up to classes with the same
bundles. -/
theorem exists_dominatesUpTo_sameBundles (s : Set (SigmaManifold.Class S)) :
    ∃ (O : Type 1) (_ : LinearOrder O) (c : DiffeoClass (m + 1) → O),
      DominatesUpTo unionClass s c SameBundles := by
  let ι := Σ' (G : Type) (_ : Group G), Finite G
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT ι := ⟨(WellOrderingRel.isWellOrder (α := ι)).wf⟩
  refine ⟨Lex (ι → ℝ), inferInstance, _, (DominatesUpTo.pi (ι := ι)
    (c := fun i z => (@bundleMass m i.1 i.2.1 (Quotient.out z)).re)
    fun i => @dominatesUpTo_bundleMass m S i.1 i.2.1 i.2.2 s).mono fun P _ Q _ h G _ _ =>
      h ⟨G, inferInstance, inferInstance⟩⟩

/-- **Positivity needs a complexity on classes with the same bundles alone.** -/
theorem self_ne_zero_of_dominates_sameBundles {O : Type*} [LinearOrder O]
    {c : DiffeoClass (m + 1) → O}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ} (hx : x ≠ 0)
    (hc : ∀ P ∈ x.support, ∀ Q ∈ x.support, P ≠ Q → SameBundles P Q →
      c (unionClass P Q) < c (unionClass P P) ∨ c (unionClass P Q) < c (unionClass Q Q)) :
    f x x ≠ 0 := by
  obtain ⟨O', _, c', h'⟩ := exists_dominatesUpTo_sameBundles
    (x.support : Set (SigmaManifold.Class S))
  refine apply_self_ne_zero_of_dominatesUpTo ((h'.prod (c' := c) (R' := (· = ·))
    fun P hP Q hQ h => ?_).mono fun P _ Q _ h => h.2) hf Subset.rfl hx
  by_cases hPQ : P = Q
  · subst hPQ
    exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl (hc P hP Q hQ hPQ h)

end UniversalPairing
