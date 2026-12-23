import Canon.HigherCat.Hybrid
import Canon.TangleGeneral.Values.Proofs.Three

/-!
# Solids and hybrid Segal spaces

In the proofs on the general tangle hypothesis a solid, `TangleGeneral.Values.IsSolid`, is an
injectively fibrant 3-fold Segal space which is complete in the last two directions; nothing is
asked of the first.  A 1-hybrid 3-fold Segal space, `HigherCat.IsHybrid 1`, is moreover discrete in
the first direction, and a 0-hybrid one is complete in it.

## Main results

* `Published2.Links.Solids.isHybrid_one_iff`: an injectively fibrant diagram is 1-hybrid exactly
  when it is a solid which is discrete in the first direction.
* `Published2.Links.Solids.isHybrid_zero_iff`: it is 0-hybrid exactly when it is a solid which is
  complete in the first direction.
-/

open HigherCat TangleGeneral.Values

namespace Published2.Links.Solids

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- An injectively fibrant diagram in three directions is a 1-hybrid 3-fold Segal space exactly when
it is a solid which is discrete in the first direction. -/
theorem isHybrid_one_iff (hY : Canon.IsInjectivelyFibrant Y) :
    IsHybrid 1 Y ↔ IsSolid Y ∧ SatisfiesSC Y 0 :=
  ⟨fun h => ⟨⟨hY, h.1, fun i => h.2.2.1 i.succ (by simp)⟩, h.2.2.2 0 Nat.one_pos⟩,
    fun h => ⟨h.1.segal, fun _ => hY.kanComplex_obj _,
      Fin.forall_fin_succ.2 ⟨fun h0 => absurd h0 (by simp), fun i _ => h.1.complete i⟩,
      fun j hj => (Fin.ext (Nat.lt_one_iff.1 hj) : j = 0) ▸ h.2⟩⟩

/-- An injectively fibrant diagram in three directions is a 0-hybrid 3-fold Segal space exactly when
it is a solid which is complete in the first direction. -/
theorem isHybrid_zero_iff (hY : Canon.IsInjectivelyFibrant Y) :
    IsHybrid 0 Y ↔ IsSolid Y ∧ SatisfiesCSS Y 0 :=
  ⟨fun h => ⟨⟨hY, h.1, fun i => h.2.2.1 i.succ (Nat.zero_le _)⟩, h.2.2.1 0 le_rfl⟩,
    fun h => ⟨h.1.segal, fun _ => hY.kanComplex_obj _,
      Fin.forall_fin_succ.2 ⟨fun _ => h.2, fun i _ => h.1.complete i⟩,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

end Published2.Links.Solids
