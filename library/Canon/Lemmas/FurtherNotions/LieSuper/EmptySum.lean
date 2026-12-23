/-
Direct sums of basic simple Lie superalgebras, the empty sum included.
-/
import Canon.LieSuper.Classical

/-!
# Finite direct sums of basic simple Lie superalgebras

`LieSuperalgebraB.IsBasicSemisimple` asks for at least one summand. Where the empty sum is allowed
too, the zero Lie superalgebra is added and nothing else.

## Main results

* `FurtherNotions.exists_isIsomorphic_pi_isBasicSimple_iff`: a Lie superalgebra is the direct sum of a
  finite family of basic simple ones exactly when it is zero or satisfies `IsBasicSemisimple`.
-/

universe u v

namespace FurtherNotions

open LieSuperalgebraB

/-- A Lie superalgebra is isomorphic to the direct sum of a finite, possibly empty, family of basic
simple Lie superalgebras exactly when it is zero or the direct sum of a nonempty such family. -/
theorem exists_isIsomorphic_pi_isBasicSimple_iff {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {L : Type v} [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L) :
    (∃ (n : ℕ) (V : Fin n → Type v) (_ : ∀ k, AddCommGroup (V k)) (_ : ∀ k, Module K (V k))
      (s : ∀ k, LieSuperalgebraB K (V k)), (∀ k, (s k).IsBasicSimple) ∧ g.IsIsomorphic (pi s)) ↔
      Subsingleton L ∨ g.IsBasicSemisimple := by
  constructor
  · rintro ⟨_ | n, V, _, _, s, hs, h⟩
    · obtain ⟨e, -⟩ := h
      exact Or.inl e.toEquiv.subsingleton
    · exact Or.inr ⟨n, V, _, _, s, hs, h⟩
  · rintro (_ | ⟨n, V, _, _, s, hs, h⟩)
    · exact ⟨0, fun _ => PUnit, inferInstance, inferInstance, fun k => k.elim0, fun k => k.elim0,
        0, fun _ _ _ => Submodule.zero_mem _, fun _ _ => Subsingleton.elim _ _⟩
    · exact ⟨n + 1, V, _, _, s, hs, h⟩

end FurtherNotions
