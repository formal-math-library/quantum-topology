/-
A meridian loop is a peripheral simple closed curve.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.SpineCalculus.OneCusped
import Canon.Lemmas.KnotResurgence.SymplecticProperty

/-!
# Meridian loops are essential on the cusp

On a one-cusped triangulation of the exterior of a knot a meridian loop is not null-homologous in
the cusp torus, so it is one of the curves along which the rows of Neumann and Zagier are read.

## Main results

* `FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped`: one cusp is a torus cusp.
* `FurtherTheory.KnotResurgence.isPeripheralCurve_of_isMeridianLoop`: a meridian loop is a
  peripheral simple closed curve.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open scoped Manifold unitInterval

namespace FurtherTheory.KnotResurgence

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A one-cusped triangulation has torus cusps: one, with half as many vertices as triangles. -/
theorem isTorusCusped_of_isOneCusped (hT : T.IsOneCusped) : T.IsTorusCusped := by
  classical
  obtain ⟨x, hx⟩ := exists_eqvGen_of_isOneCusped hT
  have h1 : ∀ h h' : T.Cusp, h = h' := fun h h' => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep h
    obtain ⟨y', rfl⟩ := Quot.exists_rep h'
    exact (Quot.eqvGen_sound (hx y)).symm.trans (Quot.eqvGen_sound (hx y'))
  refine ⟨hT.1, fun h => ?_⟩
  rw [Finset.filter_true_of_mem fun v _ => h1 _ _, Finset.filter_true_of_mem fun y _ => h1 _ _,
    Finset.card_univ, Finset.card_univ, card_cuspVertex hT.1, card_edge_of_isOneCusped hT,
    Fintype.card_prod, Fintype.card_fin]
  ring

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {N : Knot.Tube K}

/-- On a one-cusped triangulation of a knot exterior a meridian loop is a peripheral simple closed
curve: its simple curve has degree `±1` in the disc coordinate of the tube, so it is no boundary in
the cusp torus. -/
theorem isPeripheralCurve_of_isMeridianLoop {T : GluedTetrahedra ↥N.exterior}
    (hT : T.IsOneCusped) {L : T.CuspLoop} (h : N.IsMeridianLoop T L) : L.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ, hw⟩ := h
  obtain ⟨μ, hμ⟩ := exists_represents hγ
  obtain ⟨φ, hφ⟩ := Peripheral.exists_functional_meridian N (isTorusCusped_of_isOneCusped hT)
    ⟨x, γ, hγ, hw⟩ hμ
  refine ⟨⟨x, γ, hγ⟩, fun hmem => ?_⟩
  have h0 : loopClass L = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (by rwa [L.flux_eq_loopFlux] at hmem))
  rw [h0, map_zero] at hφ
  omega

end FurtherTheory.KnotResurgence

end
