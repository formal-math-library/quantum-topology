/-
The global basis of the negative part in the two parts of the library.
-/
import Canon.Crystal.IntegralGlobalBasis
import Canon.Lemmas.Links2.Proofs.QuantumGroup.NegativeHalf
import Canon.Lemmas.StandardForms.CanonicalBasis.Basis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalComparison
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericTensorBound

/-!
# The global basis of the negative part in the two parts of the library

The basis `Canon.QuantumGroup.globalBasis` of `f` by the global elements consists of the elements
of the official global crystal basis of the integral form of `f`, for every Cartan datum.

## Main statements

* `Published2.Links.QuantumGroup.image_range_globalBasis`: the members of the two bases.
* `Published2.Links.QuantumGroup.exists_reduce_eq_globalBasis`: the labels are their classes.
-/

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

variable {I : Type}

/-- The isomorphism of the two versions of `f` takes the members of the basis by the global
elements to the members of the global crystal basis of the integral form. -/
theorem image_range_globalBasis (C : CartanDatum I) :
    LusztigAlgebraB.ofOther C '' Set.range (Canon.QuantumGroup.globalBasis C.toOther) =
      LusztigAlgebraB.integralGlobalBasis C := by
  have h : Set.range (Canon.QuantumGroup.globalBasis C.toOther) =
      Canon.NegativeHalf.canonicalBasis C.toOther := by
    rw [Canon.QuantumGroup.globalBasis, Module.Basis.coe_mk]
    exact (Canon.NegativeHalf.CrystalLabelling.canonicalBasis_eq_range_globalVec _ _).symm
  rw [h, NegativeHalf.image_canonicalBasis,
    StandardForms.CanonicalBasis.canonicalBasis_eq_integralGlobalBasis]

/-- The member of the basis with label `b`, an element of the crystal `B(∞)`, has class `b` in
`L(∞) / q L(∞)`. -/
theorem exists_reduce_eq_globalBasis (D : Canon.CartanDatum I)
    (b : Canon.NegativeHalf.crystalSet D) :
    ∃ x : Canon.NegativeHalf.crystalLattice D,
      (x : Canon.NegativeHalf D) = Canon.QuantumGroup.globalBasis D b ∧
        Canon.CrystalLattice.reduce x = b := by
  have h := (Canon.QuantumGroup.crystalLabelling D).isGlobal_globalVec
    (Canon.QuantumGroup.crystalLabelling_isCompatible D) b
  have hb : Canon.NegativeHalf.globalElement D b = Canon.QuantumGroup.globalBasis D b := by
    rw [Canon.QuantumGroup.globalBasis, Module.Basis.mk_apply]
  refine ⟨⟨Canon.NegativeHalf.globalElement D b, h.mem⟩, hb, Eq.trans ?_
    (Canon.CrystalLattice.HasOrthonormalWords.wordClass_classWord b)⟩
  exact Canon.CrystalLattice.reduce_eq_reduce_iff.2 h.sub_mem

end Published2.Links.QuantumGroup
