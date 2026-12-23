/-
The trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.FamilyOfTrinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CapTame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsCap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsHolonomic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsSwap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsTame

/-!
# The trinion of `SL₃`

The three-holed sphere goes to the closure of the smallest nilpotent orbit of `E₆` and the disc to
`SL₃` times the slice, glued legs being read through the inverse transpose.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_trinion_pants`,
  `GarsideBaxter.MooreTachikawa.SlThree.exists_trinion`: they form a trinion.
-/

noncomputable section

open ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The trinion of `SL₃`: the closure of the smallest nilpotent orbit, with the slice bundle of the
matrices `(0 1 0; p 0 1; q p 0)` in its coordinates as cap. -/
theorem exists_trinion_pants :
    ∃ D : Trinion (specialLinear 3), D.pants = pants ∧
      (∃ ε : D.cap.carrier ≃ₐ[ℂ] CapFunctions, IsCapCoordinates D.cap ε) ∧
      HamiltonianAlgebra.IsSliceBundle
        (Set.range fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) D.cap := by
  obtain ⟨C, ε, hC, hε⟩ := exists_cap
  have := finiteType_of_capEquiv ε
  have := isReduced_of_capEquiv ε
  have := finiteType_pants
  have := isReduced_pants
  exact ⟨{
    involution := GroupInvolution.inverseTranspose 3
    pants := pants
    cap := C
    finiteType_pants := finiteType_pants
    isReduced_pants := isReduced_pants
    finiteType_cap := ‹_›
    isReduced_cap := ‹_›
    tameCover_pants := isTame_pants.hasTameCover (isHolonomic_of_bracket_coord pantsPoisson_coord)
    tameCover_cap := hε.isTame.hasTameCover (isHolonomic_sliceBundle hC)
    pants_symm := pants_symm
    pants_cap := fun T hT ↦ pants_cap hε hT
    pants_swap := fun Q hQ ↦ pants_swap hQ }, rfl, ⟨ε, hε⟩, hC⟩

/-- The trinion of `SL₃`, with the slice bundle of the matrices `(0 1 0; p 0 1; q p 0)` as cap. -/
theorem exists_trinion :
    ∃ D : Trinion (specialLinear 3), HamiltonianAlgebra.IsSliceBundle
      (Set.range fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) D.cap :=
  let ⟨D, _, _, hD⟩ := exists_trinion_pants
  ⟨D, hD⟩

end GarsideBaxter.MooreTachikawa.SlThree
