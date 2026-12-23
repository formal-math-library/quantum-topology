import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.GeneralDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.PurityTransport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas

/-!
# The dual of a sheaf on the quotient stack of a closed braid

Near a general point of a closed substack, the dual of a sheaf on this substack has stalks in one
degree only, and they are dual to those of the sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasDualStalks_of_isEquivalence`: the quotient stacks that are
  equivalent to that of a web.
* `FurtherNotions.WebsterWilliamson.exists_hasDualStalks_braidStack`: the quotient stacks of closed
  braids.
-/

open CategoryTheory WebsterWilliamson StatementNotions.WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- Near the general points of a closed substack of a quotient stack that is equivalent to that of a
web, the dual of a uniform sheaf without stalks outside this substack has stalks in one degree only,
and they are dual to those of the sheaf. -/
theorem exists_hasDualStalks_of_isEquivalence {S : QuotientStack k} [S.IsAlgebraic] {T : Type}
    [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T} (hx : ∀ (B : Type)
      [CommRing B] [Algebra k B] (y : S.Points B), ∃! f : T →ₐ[k] B, mapPoint f x = y)
    (hx' : IsAtlas x) {N : ℕ} {w : Web N} [Finite w.Vertex] [Finite w.Edge]
    {φ : Map S (w.stack k)} (hφ : φ.IsEquivalence) {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) :
    ∃ r : ℕ, HasDualStalks F E U r := by
  obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  obtain ⟨V', r, X, -, hV', hX, e, H⟩ :=
    Web.exists_extension_closedPart_iso_of_isEquivalence hφ h F (ℓ := ℓ) hq
  exact ⟨r, hasDualStalks hx hx' hV' hq hX e H⟩

/-- The same for the quotient stacks of closed braids. -/
theorem exists_hasDualStalks_braidStack {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {U V : OpenPart (braidStack w k)} (h : ¬ V.1 ≤ U.1) : ∃ r : ℕ, HasDualStalks F E U r :=
  have : Finite (braidWeb w).Vertex := inferInstanceAs (Finite (Fin _))
  have : Finite (braidWeb w).Edge := inferInstanceAs (Finite (Fin _))
  exists_hasDualStalks_of_isEquivalence F E (fun _ _ _ ↦ braidStack.existsUnique_mapPoint)
    (braidStack.isAtlas_universalPoint w k) (isEquivalence_braidWebMap w k) h

end FurtherNotions.WebsterWilliamson
