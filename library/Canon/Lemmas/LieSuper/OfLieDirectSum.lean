/-
The Lie algebras among the direct sums of simple Lie superalgebras.
-/
import Canon.Algebra.Lie.Semisimple
import Canon.LieSuper.DirectSum
import Canon.Published2.LieSuper.OfLieAlgebra

/-!
# Lie algebras among the direct sums of simple Lie superalgebras

A Lie algebra, read as a Lie superalgebra without odd part, is simple or a direct sum of simple
Lie superalgebras exactly when it is a semisimple Lie algebra other than zero: the summands have
no odd part either, and are simple Lie algebras.

## Main results

* `LieSuperalgebraB.isSimple_ofLieAlgebra_iff`: simplicity is that of the Lie algebra.
* `LieSuperalgebraB.isDirectSumOfSimple_ofLieAlgebra_iff`: the direct sums of simple Lie
  superalgebras among the Lie algebras are the semisimple Lie algebras other than zero.
-/

open Published2.LieSuper DirectSum

universe u v

namespace LieSuperalgebraB

/-- A Lie superalgebra whose bracket is that of a Lie algebra and whose elements are all even is
simple exactly when the Lie algebra is. -/
theorem isSimple_iff_of_part_zero {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {g : LieSuperalgebraB R L} (h₀ : g.part 0 = ⊤)
    (hg : ∀ x y, g.bracket x y = ⁅x, y⁆) : g.IsSimple ↔ LieAlgebra.IsSimple R L := by
  refine ⟨fun ⟨⟨x, y, hxy⟩, hI⟩ => ⟨fun I => ?_, fun hab => hxy ?_⟩, fun h => ⟨?_, fun I hI => ?_⟩⟩
  · have hid : g.IsIdeal (I : Submodule R L) := ⟨by simp [h₀], fun x y hy => by
      rw [hg]; exact I.lie_mem hy⟩
    exact (hI _ hid).imp (LieSubmodule.toSubmodule_eq_bot I).1 (LieSubmodule.toSubmodule_eq_top I).1
  · rw [hg]
    exact hab.trivial x y
  · by_contra hne
    push Not at hne
    exact h.non_abelian ⟨fun x y => by rw [← hg]; exact hne x y⟩
  · let J : LieIdeal R L := { I with lie_mem := fun {x m} hm => hg x m ▸ hI.2 x m hm }
    exact (h.eq_bot_or_eq_top J).imp (LieSubmodule.toSubmodule_eq_bot J).2
      (LieSubmodule.toSubmodule_eq_top J).2

/-- A Lie algebra is simple as a Lie superalgebra exactly when it is a simple Lie algebra. -/
theorem isSimple_ofLieAlgebra_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : (ofLieAlgebra R L).IsSimple ↔ LieAlgebra.IsSimple R L :=
  isSimple_iff_of_part_zero rfl fun _ _ => rfl

/-- A Lie algebra is simple or a direct sum of simple Lie superalgebras exactly when it is a
semisimple Lie algebra other than zero. -/
theorem isDirectSumOfSimple_ofLieAlgebra_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    (ofLieAlgebra R L).IsDirectSumOfSimple ↔ IsSemisimpleLieAlgebra R L ∧ Nontrivial L := by
  classical
  constructor
  · rintro ⟨n, V, _, _, s, hs, e, he, hb⟩
    have hsur : ∀ k, Function.Surjective fun x : L => e x k := fun k y => by
      obtain ⟨x, hx⟩ := e.surjective (Pi.single k y)
      exact ⟨x, by simp [hx]⟩
    have hbr : ∀ k (x y : L), e ⁅x, y⁆ k = (s k).bracket (e x k) (e y k) := fun k x y =>
      congrFun (hb x y) k
    have h₀ : ∀ k, (s k).part 0 = ⊤ := fun k => eq_top_iff.2 fun y _ => by
      obtain ⟨x, rfl⟩ := hsur k y
      exact he 0 x (by simp [ofLieAlgebra]) k (Set.mem_univ k)
    let _ (k) : LieRing (V k) :=
      { bracket := fun x y => (s k).bracket x y
        add_lie := fun x y z => by simp
        lie_add := fun x y z => by simp
        lie_self := fun y => by
          obtain ⟨x, rfl⟩ := hsur k y
          exact (hbr k x x).symm.trans (by simp)
        leibniz_lie := fun x y z => by
          obtain ⟨x, rfl⟩ := hsur k x
          obtain ⟨y, rfl⟩ := hsur k y
          obtain ⟨z, rfl⟩ := hsur k z
          simp only [← hbr]
          rw [← Pi.add_apply, ← map_add]
          exact congrArg (fun w => e w k) (leibniz_lie x y z) }
    let _ (k) : LieAlgebra R (V k) := { lie_smul := fun c x y => map_smul _ _ _ }
    refine ⟨⟨n + 1, V, inferInstance, inferInstance, fun k =>
      (isSimple_iff_of_part_zero (h₀ k) fun _ _ => rfl).1 (hs k), ⟨?_⟩⟩, ?_⟩
    · exact { e.trans (DirectSum.linearEquivFunOnFintype R (Fin (n + 1)) V).symm with
        map_lie' := fun {x y} => DFunLike.ext _ _ fun k => hbr k x y }
    · obtain ⟨x, y, hxy⟩ := (hs 0).1
      obtain ⟨x, rfl⟩ := hsur 0 x
      exact ⟨x, 0, fun h => hxy (by simp [h])⟩
  · rintro ⟨⟨n, g, _, _, hg, ⟨e⟩⟩, hL⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | n
      · exact (not_subsingleton L e.toLinearEquiv.toEquiv.subsingleton).elim
      · exact ⟨n, rfl⟩
    refine ⟨n, g, inferInstance, inferInstance, fun k => ofLieAlgebra R (g k),
      fun k => (isSimple_ofLieAlgebra_iff R (g k)).2 (hg k),
      e.toLinearEquiv.trans (DirectSum.linearEquivFunOnFintype R (Fin (n + 1)) g),
      fun i x hx => ?_, fun x y => ?_⟩
    · by_cases hi : i = 0
      · exact fun k _ => by simp [ofLieAlgebra, hi]
      · obtain rfl : x = 0 := by simpa [ofLieAlgebra, hi] using hx
        rw [map_zero]
        exact Submodule.zero_mem _
    · exact funext fun k => DFunLike.congr_fun (e.map_lie x y) k

end LieSuperalgebraB
