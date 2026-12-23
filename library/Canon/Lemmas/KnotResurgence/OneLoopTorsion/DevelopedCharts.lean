/-
Charts of the cusp tori of a development.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspUniformisation
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspChart

/-!
# Charts from developments

The uniformisation of the cusp tori of a development gives charts of all cusp tori.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.exists_isCuspChart`: the charts.
-/

noncomputable section

open Hyperbolic

namespace TuraevViro.IdealDeveloping.IsDevelopment

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- **A development gives charts of the cusp tori.** -/
theorem exists_isCuspChart (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    ∃ Λ q P Φ, T.IsCuspChart z h Λ q P Φ := by
  obtain ⟨Λ, q, P, Φ, hdisc, hcov, hsurj, hiff, hchart, hshape⟩ :=
    hD.exists_cuspUniformisation hT h
  refine ⟨Λ, q, P, Φ,
    { discrete := hdisc
      covering := hcov
      surjective := hsurj
      eq_iff := hiff
      continuousOn := fun t a hh => (hchart t a hh).1
      apply_chart := fun t a p hh hp => (hchart t a hh).2.1 p hp
      corner := fun t π hh => ?_
      ne := fun t π hπ hh => (hshape t π hπ hh).1
      shape := fun t π hπ hh => (hshape t π hπ hh).2 }⟩
  exact (hchart t _ hh).2.2 ⟨sideCoord π 1, sideCoord_mem _ π ⟨zero_le_one, le_rfl⟩⟩
    ((sideCoord_apply π 1 0).trans rfl) (π 1) (π.injective.ne (by decide))
    ((sideCoord_apply π 1 1).trans rfl)

end TuraevViro.IdealDeveloping.IsDevelopment

end
