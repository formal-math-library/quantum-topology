/-
Surfaces given by three involutions of their flags, in the proofs and in the library.
-/
import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary

/-!
# Flag surfaces of the proofs and the official ones

The proofs say of three permutations `r₀`, `r₁`, `r₂` of the flags that they form a flag surface;
officially a surface given by flags is a structure with these three involutions.  It may have a
boundary, and the flag surfaces of the proofs are those without one.

## Main statements

* `Published2.Links.FlagSurface.isFlagSurface_iff`: three permutations form a flag surface exactly
  when they are the switches of an official surface without boundary.
* `Published2.Links.FlagSurface.isConnected_iff`: the connected surfaces are the connected flag
  surfaces that have a flag.
* `Published2.Links.FlagSurface.eulerChar_eq`: the Euler characteristics are equal.
-/

open Equiv Set StateCircles

namespace Published2.Links.FlagSurface

variable {Φ : Type*}

/-- Three permutations of the flags form a flag surface of the proofs exactly when they are the
three switches of an official surface without boundary, numbered by the dimension of the cell they
change. -/
theorem isFlagSurface_iff (r : Fin 3 → Perm Φ) :
    _root_.FlagSurface.IsFlagSurface (r 0) (r 1) (r 2) ↔
      ∃ S : Published3.FlagSurface Φ, S.boundary = ∅ ∧ S.switch = r := by
  constructor
  · intro h
    refine ⟨⟨r, ?_, h.comm, h.ne₀, h.ne₁, fun x => (h.ne₀₂ x).symm⟩,
      eq_empty_of_forall_notMem h.ne₂, rfl⟩
    simpa [Fin.forall_fin_succ] using ⟨h.invol₀, h.invol₁, h.invol₂⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.switch_switch 0, S.switch_switch 1, S.switch_switch 2, S.switch_zero_ne,
      S.switch_one_ne, fun x hx => (Set.ext_iff.1 hS x).1 hx, S.switch_comm,
      fun x => (S.switch_two_ne x).symm⟩

/-- An official surface is connected exactly when it has a flag and its flag surface is connected in
the sense of the proofs. -/
theorem isConnected_iff (S : Published3.FlagSurface Φ) : S.IsConnected ↔
    Nonempty Φ ∧ _root_.FlagSurface.IsConnected (S.switch 0) (S.switch 1) (S.switch 2) :=
  ⟨fun ⟨x, hx⟩ => ⟨⟨x⟩, Published3.FlagSurface.isConnected_iff.1 hx⟩,
    fun ⟨⟨x⟩, h⟩ => ⟨x, Published3.FlagSurface.isConnected_iff.2 h⟩⟩

/-- The Euler characteristic of an official surface is that of its flag surface in the proofs. -/
theorem eulerChar_eq [Finite Φ] (S : Published3.FlagSurface Φ) :
    _root_.FlagSurface.eulerChar (S.switch 0) (S.switch 1) (S.switch 2) = S.eulerChar :=
  S.eulerChar_eq.symm

end Published2.Links.FlagSurface
