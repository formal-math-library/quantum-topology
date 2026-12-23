import Canon.CharacterVariety.Character
import Canon.SU2Rep.LieAlgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.RepresentationTheory.Character

/-!
# Characters and traceless matrices

The character of a homomorphism to `SL₂(ℂ)` is the character of the representation on column
vectors. The Lie algebra `su(2)` consists of the skew-adjoint elements of `sl₂(ℂ)`.

## Main results

* `FurtherNotions.character_eq_representation_character`: the comparison of the characters.
* `FurtherNotions.mem_su2_iff_skewAdjoint`: the comparison of the Lie algebras.
-/

open Matrix

namespace FurtherNotions

/-- The character of a homomorphism to `SL₂(ℂ)` is that of the representation on column vectors. -/
theorem character_eq_representation_character {G : Type*} [Group G]
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    CharacterVariety.character ρ = Representation.character
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (SpecialLinearGroup.toLin'.comp ρ) :
        Representation ℂ G (Fin 2 → ℂ)) :=
  funext fun g => (Matrix.trace_toLin'_eq (ρ g).1).symm

/-- The elements of `su(2)` are the skew-adjoint elements of `sl₂(ℂ)`. -/
theorem mem_su2_iff_skewAdjoint {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ SU2Rep.su2 ↔ X ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
      X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  Iff.rfl

end FurtherNotions
