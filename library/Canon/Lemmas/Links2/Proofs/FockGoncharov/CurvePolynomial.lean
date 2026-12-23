/-
The Laurent polynomial of the curves of a lamination and the official canonical function.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Involution
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Eval
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Canon.Lemmas.Links2.Proofs.FockGoncharov.TurnedHoles

/-!
# The Laurent polynomial of the curves of a lamination

The proof of the duality of Fock and Goncharov writes the function of the curves of an integral
`X`-lamination in the chart of a trivalent ribbon graph as a Laurent polynomial.  When all holes
have the orientation of the surface, it is the only polynomial whose value at the coordinates of the
chart is the official canonical function of the lamination.  For a lamination with reversed holes,
it is the polynomial of the lamination with all holes turned, and the value is taken at the
coordinates rescaled at the reversed holes.

## Main results

* `Published2.Links.CanonicalFunction.evalLP_eq_canonicalX_iff`: all holes have the orientation of
  the surface.
* `Published2.Links.CanonicalFunction.exists_evalLP_twist_eq_canonicalX_iff`: all laminations.
-/

open FockGoncharov ConjectureProofs.FGDuality

namespace Published2.Links.CanonicalFunction

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ Δ : TrivalentRibbonGraph E}

/-- Rescaling the coordinates at some holes changes the value of a Laurent polynomial by the
decoration involution. -/
private theorem evalLP_twist (s : Finset Γ.Hole) (P : LPoly E) :
    evalLP (twist Γ s coord) P = decorationInvolution Γ s (evalLP coord P) := by
  simp only [evalLP, Finsupp.sum, map_sum, map_mul, map_intCast, map_prod, map_zpow₀]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun e _ => ?_)
  exact congrArg (· ^ m e) (rescaleSubst_coord Γ s e).symm

/-- A Laurent polynomial has the official canonical function of a lamination as its value at the
coordinates rescaled at the reversed holes exactly when it is the polynomial of a lamination with
the same curves whose holes all have the orientation of the surface. -/
theorem evalLP_twist_eq_canonicalX_iff (l : XTropicalPoint Γ) (l' : XTropicalPoint Δ)
    (hl' : ∀ q, 0 ≤ l'.holeSum q) (h : l'.curveValue coord = l.curveValue coord) {P : LPoly E} :
    evalLP (twist Γ l.reversedHoles coord) P = canonicalX Γ l ↔ P = IXStates.ixPoly l' := by
  have h0 : ∀ e : E, coord e ≠ 0 := fun e =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero e)
  rw [IXFlip.canonicalX_eq_decorationInvolution, ← h, ← IXStates.evalLP_ixPoly l' coord hl' h0,
    evalLP_twist, EquivLike.apply_eq_iff_eq]
  exact (evalLP_injective (algebraicIndependent_xAtlas (Γ := Γ) [])).eq_iff

/-- **Canonical function.**  A Laurent polynomial has the official canonical function `canonicalX`
of an integral `X`-lamination, whose holes all have the orientation of the surface, as its value at
the coordinates of the chart exactly when it is the proof's Laurent polynomial `ixPoly` of this
lamination. -/
theorem evalLP_eq_canonicalX_iff (l : XTropicalPoint Γ) (hl : ∀ p, 0 ≤ l.holeSum p) {P : LPoly E} :
    evalLP coord P = canonicalX Γ l ↔ P = IXStates.ixPoly l := by
  have h : l.reversedHoles = ∅ := Finset.filter_eq_empty_iff.2 fun p _ => not_lt.2 (hl p)
  have := evalLP_twist_eq_canonicalX_iff l l hl rfl (P := P)
  rwa [h, twist_empty] at this

/-- **Canonical functions of all laminations.**  Every integral `X`-lamination has the curves of one
whose holes all have the orientation of the surface; its sums around the holes are the absolute
values of the given ones.  The official canonical function of the first lamination is the value of
the proof's Laurent polynomial of the second one, and of no other polynomial, at the coordinates
rescaled at the reversed holes. -/
theorem exists_evalLP_twist_eq_canonicalX_iff (l : XTropicalPoint Γ) :
    ∃ (S : Finset Γ.Hole) (hS : ∀ d, Γ.hole d ∈ S → Γ.hole (otherEnd d) = Γ.hole d)
      (l' : XTropicalPoint (mirrorOn Γ hS)),
      (∀ d, l'.holeSum ((mirrorOn Γ hS).hole d) = |l.holeSum (Γ.hole d)|) ∧
        l'.curveValue coord = l.curveValue coord ∧
          ∀ P, evalLP (twist Γ l.reversedHoles coord) P = canonicalX Γ l ↔
            P = IXStates.ixPoly l' := by
  obtain ⟨S, hS, l', hl', h⟩ := exists_turned Γ l
  refine ⟨S, hS, l', hl', h, fun P => evalLP_twist_eq_canonicalX_iff l l' (fun q => ?_) h⟩
  obtain ⟨d, rfl⟩ := hole_surjective _ q
  exact hl' d ▸ abs_nonneg _

end Published2.Links.CanonicalFunction
