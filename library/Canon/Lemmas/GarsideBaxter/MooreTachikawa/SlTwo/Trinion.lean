/-
The trinion of `SL₂`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.FamilyOfTrinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Cap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsCap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsSwap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.CapTame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsTame

/-!
# The trinion of `SL₂`

The three-holed sphere goes to `ℂ² ⊗ ℂ² ⊗ ℂ²` and the disc to `SL₂` times the slice; glued legs
are not twisted.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_trinion_of_isCapCoordinates`: the trinion with a given cap.
* `GarsideBaxter.MooreTachikawa.exists_trinion_specialLinear`: they form a trinion.
* `GarsideBaxter.MooreTachikawa.exists_trinion_specialLinear_pants`: with that trinion named.
-/

noncomputable section

open ComplexAlgebraicGroup
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

/-- The trinion of `SL₂` with a given cap `C`, the slice bundle of `(0 1; t 0)`. -/
theorem exists_trinion_of_isCapCoordinates {C : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
    {ε : C.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions}
    (hC : HamiltonianAlgebra.IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) C)
    (hε : SlTwo.IsCapCoordinates C ε) :
    ∃ D : Trinion (specialLinear 2), D.involution = GroupInvolution.refl _ ∧ D.cap = C ∧
      D.pants = pants := by
  have := SlTwo.finiteType_of_capEquiv ε
  have := SlTwo.isReduced_of_capEquiv ε
  have := finiteType_pants
  have := isReduced_pants
  exact ⟨{
    involution := GroupInvolution.refl _
    pants := pants
    cap := C
    finiteType_pants := finiteType_pants
    isReduced_pants := isReduced_pants
    finiteType_cap := ‹_›
    isReduced_cap := ‹_›
    tameCover_pants := isTame_pants.hasTameCover isHolonomic_pants
    tameCover_cap := hε.isTame.hasTameCover (isHolonomic_sliceBundle hC)
    pants_symm := pants_symm
    pants_cap := fun T hT ↦ isCotangent_split_of_isomorphic (isomorphic_symm (twist_refl T _))
      (SlTwo.pants_cap hε (IsContraction.of_isomorphic_source hT
        (isomorphic_symm (twist_refl _ _))))
    pants_swap := fun Q hQ ↦
      pantsPair_swap (IsContraction.of_isomorphic_source hQ
        (isomorphic_symm (twist_refl _ _))) }, rfl, rfl, rfl⟩

/-- The trinion of `SL₂`: `ℂ² ⊗ ℂ² ⊗ ℂ²`, with the slice bundle of `(0 1; t 0)` as its cap. -/
theorem exists_trinion_specialLinear_pants :
    ∃ D : Trinion (specialLinear 2), D.involution = GroupInvolution.refl _ ∧
      HamiltonianAlgebra.IsSliceBundle
        (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) D.cap ∧
      D.pants.Isomorphic pants := by
  obtain ⟨C, ε, hC, hε⟩ := SlTwo.exists_cap
  obtain ⟨D, hθ, rfl, hP⟩ := exists_trinion_of_isCapCoordinates hC hε
  exact ⟨D, hθ, hC, hP ▸
    isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- The trinion of `SL₂`, with the slice bundle of the matrices `(0 1; t 0)` as its cap. -/
theorem exists_trinion_specialLinear :
    ∃ D : Trinion (specialLinear 2), D.involution = GroupInvolution.refl _ ∧
      HamiltonianAlgebra.IsSliceBundle
        (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) D.cap := by
  obtain ⟨D, hθ, hC, -⟩ := exists_trinion_specialLinear_pants
  exact ⟨D, hθ, hC⟩

end GarsideBaxter.MooreTachikawa
