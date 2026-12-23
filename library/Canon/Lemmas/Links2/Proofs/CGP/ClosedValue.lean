import Canon.Bridge.Proofs.CGP.State.Functor.Unit
import Canon.Bridge.Proofs.CGP.State.Value.Exists
import Canon.Bridge.Proofs.CGP.State.ValueToOther
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.Links2.Proofs.DecoratedCobordism.DisjointUnion
import Canon.Published2.NonSemisimple.Scalars

/-!
# Values of closed decorated cobordisms

The invariant `Z` of Blanchet, Costantino, Geer and Patureau-Mirand assigns a number to every closed
decorated cobordism.  The proofs define its values by `Canon.DecoratedCobordism.IsZValue`, with the
constants `Canon.cgpEta` and `Canon.cgpDelta`, on cobordisms from the empty surface to itself; the
official definition is `CGP.DecoratedCobordism.IsValue`, for all surfaces without points.

## Main results

* `cgpEta_eq`, `cgpDelta_eq`: the constants agree.
* `isValue_iff`: the values agree for all `r` that are not divisible by `4`, and for the others the
  official invariant has no values.
* `exists_isDiffeomorphic_closedCopy`: all closed decorated cobordisms of the proofs are covered.
-/

noncomputable section

namespace Published2.Links.ClosedValue

/-- **The constants `η` agree.** -/
theorem cgpEta_eq (r : ℕ) : Canon.cgpEta r = Published2.NonSemisimple.eta r :=
  (CGP.eta_eq_other r).symm

/-- **The constants `δ` agree.** -/
theorem cgpDelta_eq (r : ℕ) : Canon.cgpDelta r = Published2.NonSemisimple.delta r := by
  rw [Canon.cgpDelta, Published2.NonSemisimple.delta, neg_div]
  rfl

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {E E' : CGP.DecoratedSurface r}
  [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

/-- An official decorated cobordism between surfaces without points as a closed decorated cobordism
of the proofs: both ends become the empty surface. -/
def closedCopy (X : CGP.DecoratedCobordism E E') :
    Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (Canon.DecoratedSurface.empty r) :=
  X.toOther.changeEmptyIn.relabel E'.toOtherEmpty

/-- **The values of a closed decorated cobordism agree** for every `r` that is not divisible by `4`;
for the other `r` there is no official value. -/
theorem isValue_iff {X : CGP.DecoratedCobordism E E'}
    {C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (Canon.DecoratedSurface.empty r)}
    (h : C.IsDiffeomorphic (closedCopy X)) {z : ℂ} : X.IsValue z ↔ ¬4 ∣ r ∧ C.IsZValue z := by
  have key : ¬4 ∣ r → (X.IsValue z ↔ C.IsZValue z) := fun hr =>
    have hI := Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
    (X.isValue_iff_toOther hr (X.exists_isValue hr) z).trans
      ⟨fun hz => hz.of_isDiffeomorphic hI h.symm, fun hz => hz.of_isDiffeomorphic hI h⟩
  exact ⟨fun hz => ⟨hz.not_four_dvd, (key hz.not_four_dvd).1 hz⟩, fun hz => (key hz.1).2 hz.2⟩

/-- Every closed decorated cobordism of the proofs is an official one, up to diffeomorphism. -/
theorem exists_isDiffeomorphic_closedCopy (C : Canon.DecoratedCobordism
      (Canon.DecoratedSurface.empty r) (Canon.DecoratedSurface.empty r)) :
    ∃ X : CGP.DecoratedCobordism E E', C.IsDiffeomorphic (closedCopy X) := by
  have : IsEmpty (Canon.DecoratedSurface.empty r).surface.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDiffeomorphic_toOther
    ((C.changeEmptyIn (B := E.toOther)).relabel E'.toOtherEmpty.symm)
  have h1 := (Canon.DecoratedCobordism.isDiffeomorphic_relabel_changeEmptyIn
    (B := Canon.DecoratedSurface.empty r) (C.changeEmptyIn (B := E.toOther))
    E'.toOtherEmpty.symm).symm.trans (C.isDiffeomorphic_changeEmptyIn.relabel _)
  exact ⟨X, (C.isDiffeomorphic_relabel_symm E'.toOtherEmpty.symm).trans
    ((h1.symm.trans hX.changeEmptyIn).relabel _)⟩

end Published2.Links.ClosedValue
