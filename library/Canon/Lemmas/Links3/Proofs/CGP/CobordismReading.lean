/-
Decorated cobordisms and their diffeomorphisms: the proofs' notions and the official ones.
-/
import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# Decorated cobordisms up to diffeomorphism

A decorated cobordism `M` has a copy `M.toOther` among the decorated cobordisms of the proofs.
Every cobordism of the proofs between the copies of two surfaces is diffeomorphic to the copy of an
official one, and two of them are diffeomorphic exactly when they are, up to diffeomorphism, copies
of diffeomorphic official ones.

## Main results

* `exists_isDiffeomorphic_toOther`
* `isDiffeomorphic_iff`
-/

open CGP

namespace Published3.Links.CobordismReading

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- Every decorated cobordism of the proofs between copies of surfaces is diffeomorphic to the copy
of an official decorated cobordism. -/
theorem exists_isDiffeomorphic_toOther (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ M : DecoratedCobordism S S', W.IsDiffeomorphic M.toOther := by
  obtain ⟨W', M, J, h, hR⟩ := exists_isReading W
  exact ⟨M, h.trans (hR.isDiffeomorphic M.isReading_toOther)⟩

/-- Two decorated cobordisms of the proofs are diffeomorphic exactly when they are diffeomorphic to
the copies of two diffeomorphic official decorated cobordisms. -/
theorem isDiffeomorphic_iff (W W' : Canon.DecoratedCobordism S.toOther S'.toOther) :
    W.IsDiffeomorphic W' ↔ ∃ M M' : DecoratedCobordism S S', M.IsDiffeomorphic M' ∧
      W.IsDiffeomorphic M.toOther ∧ W'.IsDiffeomorphic M'.toOther := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := exists_isDiffeomorphic_toOther W
    exact ⟨M, M, .refl M, hM, h.symm.trans hM⟩
  · rintro ⟨M, M', h, hM, hM'⟩
    exact hM.trans (h.toOther.trans hM'.symm)

end Published3.Links.CobordismReading
