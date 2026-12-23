/-
The identification of complexes for small labels in the surgery formula.
-/
import Canon.Lemmas.FloerAnalysis.ALG.RegionStable
import Canon.Published2.KnotComplex.HorizontalEquiv

/-!
# The horizontal map for small labels

The proofs of the surgery formula use the bijection `FloerAnalysis.RegionStable.shiftEquiv` between
the bases of two regions.  For the gradings of a knot complex it is what the official identification
of `C{j ≥ s}`, which is then `A⁺ₛ`, with `C{j ≥ 0}` does to the bases.  Followed by the flip
equivalence it gives the official map `hₛ`.

## Main results

* `Published2.Links.KnotComplex.shiftEquiv_eq`: the bijection gives the identification.
* `Published2.Links.KnotComplex.horizontalMap_eq`: the bijection and the flip equivalence give the
  map `hₛ`.
-/

namespace Published2.Links.KnotComplex

open FloerAnalysis KnotFloer

variable {G : Type*} {s : ℤ}

/-- For `s` at most all Alexander gradings of a knot complex `C`, the bijection of bases in the
proofs gives the official identification with `C{j ≥ 0}` of the complex `C{j ≥ s}`, onto which
`A⁺ₛ` projects by the identity. -/
theorem shiftEquiv_eq (C : KnotFloer.KnotComplex G) (hs : ∀ x, s ≤ C.alexander x) :
    aComplex C s = Published2.KnotComplex.jComplex C s ∧
      (Finsupp.domLCongr (RegionStable.shiftEquiv hs) : _ ≃ₗ[ZMod 2] _).toLinearMap =
        (Published2.KnotComplex.shiftIso C s).1.toLinearMap ∘ₗ projection LinearMap.id
          (aComplex C s).basis (Published2.KnotComplex.jComplex C s).basis :=
  ⟨Published2.KnotComplex.aComplex_eq_jComplex C hs,
    (RegionStable.shift_projection_eq hs).symm.trans
      (Published2.KnotComplex.shiftIso_comp_projection C s).symm⟩

/-- Then the official map `hₛ` is given by the bijection of bases and the flip equivalence. -/
theorem horizontalMap_eq (C : KnotFloer.KnotComplex G) (hs : ∀ x, s ≤ C.alexander x)
    (e : FlipEquivalence C) (he : FurtherNotions.KnotFloer.IsCanonicalFlip C e.1) :
    (horizontalMap C s e).1 =
      e.1 ∘ₗ (Finsupp.domLCongr (RegionStable.shiftEquiv hs) : _ ≃ₗ[ZMod 2] _).toLinearMap := by
  rw [(shiftEquiv_eq C hs).2]
  exact Published2.KnotComplex.horizontalMap_eq C s e he

end Published2.Links.KnotComplex
