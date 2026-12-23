/-
Torsors on smooth affine curves are trivial.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.FractionSection
import Canon.Lemmas.FurtherProofs.CurveTorsor.Torsor
import Canon.Lemmas.FurtherProofs.LoopAtlas.SectionOfAway

/-!
# Torsors on smooth affine curves

A torsor under a connected semisimple group on a smooth affine curve has a point over the function
field, so a section over a non-empty open set. If the group is simply connected, it has a section.

## Main results

* `CurveTorsor.exists_section_away`: a section over an open set.
* `CurveTorsor.exists_section`: **torsors under a simply connected group are trivial.**
-/

noncomputable section

open HopfAlgebra

universe u

namespace CurveTorsor

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] [CommRing A] [Algebra k A] [IsDedekindDomain A]
  [Algebra.FiniteType k A] (T : AffineTorsor k H A)

/-- **A torsor on a smooth affine curve has a section over a non-empty open set.** -/
theorem exists_section_away : ∃ b : A, b ≠ 0 ∧ Nonempty (T.A →ₐ[A] Localization.Away b) :=
  exists_section_away_of_fractionRing T k fun hA =>
    have := isCurveField_of_isDedekindDomain (k := k) (FractionRing A) hA
    have := charZero_of_injective_algebraMap (algebraMap k (FractionRing A)).injective
    exists_algHom_of_isTorsor T.isTorsor

/-- **Torsors under a simply connected group on a smooth affine curve have sections.** -/
theorem exists_section {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    (D : CellDatum k H ι X Y) (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) :
    Nonempty (T.A →ₐ[A] A) := by
  have : Algebra.Smooth k H := smooth_of_charZero
  obtain ⟨b, hb, ⟨s⟩⟩ := exists_section_away T
  exact D.exists_section_of_away hD T hb s

end CurveTorsor

end
