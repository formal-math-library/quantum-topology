import Canon.Lemmas.Links3.Proofs.CharacterVariety.SurfaceRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.SurfaceGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.OddSquares
import Canon.Published3.GroupTheory.HyperellipticInvolution
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup

/-!
# Relators and automorphisms of surface groups

The proofs number the standard generators of a surface group by the handle and the place in it. The
relator of a non-orientable surface with an odd number of crosscaps and the hyperelliptic involution
of the surface of genus two agree with the official ones.

## Main results

* `Published3.Links.SurfaceAutomorphism.map_oddWord`
* `Published3.Links.SurfaceAutomorphism.surfaceGroupEquiv_hyperellipticImage`
-/

open Canon.CharacterVariety

namespace Published3.Links.SurfaceAutomorphism

open SurfaceRing (generatorEquiv surfaceGroupEquiv)

/-- The two ways to index the generators of the group of a non-orientable surface. -/
def oddGeneratorEquiv (m : ℕ) : (Fin m × Fin 2) ⊕ Unit ≃ Option (Fin m ⊕ Fin m) :=
  ((generatorEquiv m).sumCongr (Equiv.refl _)).trans (Equiv.optionEquivSumPUnit _).symm

/-- The relator of the closed non-orientable surface with `2 m + 1` crosscaps is the official
one. -/
theorem map_oddWord (m : ℕ) :
    FreeGroup.map (oddGeneratorEquiv m) (Relator.oddWord m) = oddCrosscapRelator m := by
  rw [Relator.oddWord, oddCrosscapRelator, map_mul, map_pow, FreeGroup.map.of,
    FreeGroup.map.comp, Canon.SurfaceWord.orientableWord, SurfaceGroup.relator, map_list_prod,
    map_list_prod, List.map_ofFn, List.map_ofFn]
  rfl

/-- The images of the generators of the group of the surface of genus two under the hyperelliptic
involution are the official ones. -/
theorem surfaceGroupEquiv_hyperellipticImage (p : Fin 2 × Fin 2) :
    surfaceGroupEquiv 2 (CharacterRigidity.hyperellipticImage p) =
      hyperellipticImage (generatorEquiv 2 p) := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> rfl

end Published3.Links.SurfaceAutomorphism
