import Canon.InfinityCat.SemiInert
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Forgetting some points of a pointed finite set

For a class `S` of points other than the base point, the map that sends the other points to the
base point is inert, and every map that does so factors uniquely through it.

## Main definitions and results

* `InfinityCat.FinPtd.keepObj`, `InfinityCat.FinPtd.toKeep`
* `InfinityCat.FinPtd.existsUnique_toKeep`
-/

universe u

open CategoryTheory

namespace InfinityCat.FinPtd

variable {m n : FinPtd.{u}} (S : Fin n.card → Prop)

/-- The pointed set of the points kept. -/
noncomputable def keepObj : FinPtd.{u} := FinPtd.of (Nat.card {z // S z})

/-- The numbering of the points kept. -/
noncomputable def keepEquiv : {z // S z} ≃ Fin (keepObj.{u} S).card :=
  Finite.equivFin _

/-- The map that forgets the others. -/
noncomputable def toKeep : n ⟶ keepObj S := fun z ↦
  haveI := Classical.dec (S z)
  if h : S z then some (keepEquiv S ⟨z, h⟩) else none

/-- The forgotten points go to the base point. -/
theorem toKeep_of_not {z : Fin n.card} (h : ¬ S z) : toKeep S z = none :=
  dif_neg h

/-- The kept points keep distinct. -/
theorem toKeep_of_mem {z : Fin n.card} (h : S z) : toKeep S z = some (keepEquiv S ⟨z, h⟩) :=
  dif_pos h

/-- A kept point has the number of the point it comes from. -/
theorem toKeep_eq_some {z : Fin n.card} {p : Fin (keepObj S).card} :
    toKeep S z = some p ↔ ((keepEquiv S).symm p).1 = z := by
  constructor
  · intro h
    by_cases hz : S z
    · rw [toKeep_of_mem S hz] at h
      rw [← Option.some.inj h, Equiv.symm_apply_apply]
    · rw [toKeep_of_not S hz] at h
      exact absurd h (by simp)
  · intro h
    subst h
    rw [toKeep_of_mem S ((keepEquiv S).symm p).2]
    exact congrArg some ((keepEquiv S).apply_symm_apply p)

/-- Forgetting is inert. -/
theorem isInert_toKeep : IsInert (toKeep S) := fun p ↦
  ⟨((keepEquiv S).symm p).1, (toKeep_eq_some S).2 rfl, fun _ hz ↦ ((toKeep_eq_some S).1 hz).symm⟩

/-- A composite with forgetting is semi-inert if the map is. -/
theorem isSemiInert_comp_toKeep {f : m ⟶ n} (hf : IsSemiInert f) : IsSemiInert (f ≫ toKeep S) := by
  intro i i' h hi
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨z, hz, hzp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨z', hz', hzp'⟩ := Option.bind_eq_some_iff.1 (h ▸ hp : (f ≫ toKeep S) i' = some p)
  obtain rfl : z = z' := ((toKeep_eq_some S).1 hzp).symm.trans ((toKeep_eq_some S).1 hzp')
  exact hf i i' (hz.trans hz'.symm) (by rw [hz]; simp)

/-- A map that forgets the points not kept factors uniquely through forgetting them. -/
theorem existsUnique_toKeep {z : FinPtd.{u}} (g : n ⟶ z) (h : ∀ a, ¬ S a → g a = none) :
    ∃! t : keepObj S ⟶ z, toKeep S ≫ t = g := by
  refine ⟨fun p ↦ g ((keepEquiv S).symm p).1, ?_, fun t ht ↦ ?_⟩
  · funext a
    change (toKeep S a).bind _ = g a
    by_cases ha : S a
    · rw [toKeep_of_mem S ha]
      exact congrArg (fun w : {z // S z} ↦ g w.1) ((keepEquiv S).symm_apply_apply ⟨a, ha⟩)
    · rw [toKeep_of_not S ha, h a ha]
      rfl
  · funext p
    have := congrFun ht ((keepEquiv S).symm p).1
    change (toKeep S ((keepEquiv S).symm p).1).bind t = _ at this
    rw [(toKeep_eq_some S).2 rfl] at this
    exact this

end InfinityCat.FinPtd
