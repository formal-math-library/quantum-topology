import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.Links2.HeisenbergGroup
import Canon.Published2.MoritaCrossed

/-!
# Morita's crossed homomorphism

The fundamental group of a surface of genus `g` with one boundary circle is free on `2g` generators.
The proofs attach to an automorphism `α` of this group the vector `MoritaCore.crossed α` that has
the intersection number `f(c) - f(α⁻¹ c)` with each generator `c`, where `f` vanishes on the
generators and has the intersection form as its coboundary. This is the official crossed
homomorphism: `f` is the sum of the intersection numbers of the letters of a word.

## Main results

* `Published2.Links.MoritaCore.formFun_eq_letterPairing`: the two functions on the free group agree.
* `Published2.Links.MoritaCore.crossed_eq_crossedHom`: the two vectors of an automorphism agree.
-/

namespace Published2.Links.MoritaCore

open FiniteTypeFoundations.MoritaCore

variable {g : ℕ}

/-- The function on the free group that vanishes on the generators and has the intersection form as
its coboundary is the sum of the intersection numbers of the letters of a word. -/
theorem formFun_eq_letterPairing (x : FreeGroup (Fin g ⊕ Fin g)) :
    formFun x = MoritaCrossed.letterPairing x := by
  let p : BilinearExtension (omega (g := g)) →*
      HeisenbergGroup (HumphriesHomology.intersectionForm g) :=
    { toFun := fun y => HeisenbergGroup.mk _ y.base y.centre
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : p.comp (extensionLift (fun a => Pi.single a 1) omega) =
      FreeGroup.lift fun i => HeisenbergGroup.mk _ (Pi.single i 1) 0 :=
    FreeGroup.ext_hom _ _ fun i => by
      simp only [MonoidHom.comp_apply, extensionLift, FreeGroup.lift_apply_of]
      rfl
  exact congrArg (HeisenbergGroup.scalar _) (DFunLike.congr_fun h x)

/-- The vector that the proofs attach to an automorphism of the free group is the value of Morita's
crossed homomorphism, for all automorphisms. -/
theorem crossed_eq_crossedHom (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    crossed α = MoritaCrossed.crossedHom α := by
  simp only [crossed, dualVec, formFun_eq_letterPairing, MoritaCrossed.crossedHom]

end Published2.Links.MoritaCore
