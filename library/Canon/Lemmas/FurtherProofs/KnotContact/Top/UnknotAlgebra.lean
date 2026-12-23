/-
The Legendrian contact homology algebra of the conormal of an unknot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LocalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ThinAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.UnknotWord
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Conormal

/-!
# The algebra of an unknot

One thin unknot has an algebra that is known from its braid word.  Since the algebra is an invariant
of the knot, all unknots have the algebra of the braid with one strand.

## Main result

* `KnotContact.isStableTameIsomorphic_unknot`
-/

open Braid NgDGA

namespace KnotContact

open Thin

/-- **The algebra of an unknot** is that of the braid with one strand. -/
theorem isStableTameIsomorphic_unknot {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} (hK : K.IsotopicB Knot.unknot)
    (hd : IsFramedDifferential K J d) :
    IsStableTameIsomorphic ReebChord.degree d Generator.degree (differentialGen 1
      (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 []) := by
  have hu := isClosure_unknotWord (n := 4) (by norm_num)
  obtain ⟨K₀, J₀, d₀, hK₀, hd₀, h₀⟩ := exists_isFramedDifferential_differentialGen
    (fun n M hn hM δ hδ => KnotFamily.exists_hasLocalStrips hn hM hδ)
    (w := unknotWord 4) (by decide) le_rfl ⟨by norm_num, fun i j => by
      rw [← Equiv.Perm.sameCycle_inv, ← strandPerm_eq_toPerm_inv]
      exact sameCycle_unknotWord 4 i j⟩
  have h1 := isStableTameIsomorphic_of_relations (hK.trans
    (Knot.Link.equivalent_iff_isotopic.1 (hu.equivalent hK₀))) hd hd₀
  have h2 := (stableEquiv_differentialGen_reverse (-coefficientUnit 0) (-coefficientUnit 1)
    (coefficientUnit 2) 1 (unknotWord 4) [] hu ClosedBraid.isClosure_one_unknot
      (Knot.Link.Equivalent.refl _)).isStableTameIsomorphic
  exact isStableTameIsomorphic_trans (isStableTameIsomorphic_trans h1 h₀) h2

end KnotContact
