/-
Twisted singular instanton homology as the homology of a complex.
-/
import Canon.Lemmas.FurtherProofs.Excision.DifferentialSquare
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Twisted singular instanton homology is the homology of a complex

The group is defined as the cycles modulo the boundaries among them.  Under the non-integral
condition of an excision along tori the square of the differential is zero, and the group is the
homology of the complex.

## Main results

* `FarTopology.Excision.TwistedFloerData.nonempty_homology_iso`.
-/

open CategoryTheory

namespace FarTopology.Excision.TwistedFloerData

variable {X X' : TwistedLink} {E : TorusExcision X X'}

/-- **Twisted singular instanton homology** is the homology of the complex `C(Y, K, P)^φ`. -/
theorem nonempty_homology_iso (hE : E.IsNonIntegralAway)
    (a : TwistedFloerData X (dualClasses E.tori)) :
    ∃ h, Nonempty (a.homology ≅ (ShortComplex.mk (AddCommGrpCat.ofHom a.differential)
      (AddCommGrpCat.ofHom a.differential) h).homology) := by
  have h := a.differential_comp_differential hE
  refine ⟨AddCommGrpCat.hom_ext h, ⟨(QuotientAddGroup.quotientAddEquivOfEq
    (AddSubgroup.ext fun x => ?_)).toAddCommGrpIso ≪≫ (ShortComplex.abHomologyIso _).symm⟩⟩
  exact exists_congr fun y => ⟨fun hy => Subtype.ext hy, congrArg Subtype.val⟩

end FarTopology.Excision.TwistedFloerData
