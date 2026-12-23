/-
The hook of a knot complex and the constant part of its model.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.KnotFloer.SurgeryFormula.ClassModel

/-!
# The two forms of the hook

The free complex `hookDifferential C s` models the hook `max (i, j - s) = 0`: its constant part is
the block of the full complex on the levels of the hook, one over each generator.

## Main results

* `KnotFloer.SurgeryFormula.finrank_constantPart_hookDifferential`
-/

noncomputable section

open Finsupp Module HeegaardFloer FloerAnalysis

namespace KnotFloer.SurgeryFormula

variable {G : Type*}

/-- **The constant part of the model** has the homology of the hook. -/
theorem finrank_constantPart_hookDifferential (C : KnotComplex G) (s : ℤ) :
    finrank (ZMod 2) (differentialHomology (constantPart (hookDifferential s C))) =
      regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} := by
  let e : G ≃ (regionBasis C.alexander {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} : Set (G × ℤ)) :=
    { toFun := fun x => ⟨(x, -((C.alexander x - s).toNat : ℤ)), by
        simp only [regionBasis, Set.mem_ofPred_eq]
        omega⟩
      invFun := fun p => (p : G × ℤ).1
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (by
        have h : max (p : G × ℤ).2 ((p : G × ℤ).2 + C.alexander (p : G × ℤ).1 - s) = 0 := p.2
        simp only
        omega)) }
  refine (homologyEquivOfEquiv (Finsupp.domLCongr (R := ZMod 2) e)
    (Counts.ext_entries fun x q => ?_)).finrank_eq
  obtain ⟨y, rfl⟩ := e.surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, domLCongr_apply,
    domCongr_apply, equivMapDomain_apply, equivMapDomain_single, Equiv.symm_apply_apply,
    projection_single_apply, constantPart_single, constantTerms,
    Finsupp.mapRange.addMonoidHom_apply, mapRange_apply, hookDifferential_single_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, MvPolynomial.constantCoeff_eq,
    MvPolynomial.coeff_divMonomial, add_zero, MvPolynomial.coeff_monomial_mul', one_mul,
    hookExponent, single_le_iff, single_eq_same, ← single_tsub]
  show _ = infinityDifferential C.differential (single (x, -((C.alexander x - s).toNat : ℤ)) 1)
    (y, -((C.alexander y - s).toNat : ℤ))
  split_ifs with h
  · rw [← Surgery.infinityDifferential_single_apply_sub, Nat.cast_sub h]
    congr 2
    ring
  · exact (Surgery.infinityDifferential_apply_eq_zero _ _ _ (by omega)).symm

end KnotFloer.SurgeryFormula

end
