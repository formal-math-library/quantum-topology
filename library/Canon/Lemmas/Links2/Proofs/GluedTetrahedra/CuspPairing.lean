/-
The intersection pairing on the cusps of an ideal triangulation.
-/
import Canon.Lemmas.Links2.CuspPairing.Boundary
import Canon.Lemmas.SpineCalculus.CuspDuality
import Canon.Published2.CuspPairing
import Canon.Published2.CuspWeights

/-!
# Cycles on the cusps and their intersection numbers

The proofs about flattenings give cycles on the cusps of an oriented ideal triangulation by integers
at the corners of the truncation triangles: `SpineCalculus.closedWeights` are those for which glued
sides have opposite fluxes, and `SpineCalculus.cuspPairing` pairs two of them. These are the
official corner weights `Published2.CuspWeights.closedWeights`. Officially a cycle is also given by
its fluxes, `TuraevViro.GluedTetrahedra.peripheralCycles`, and cycles have the intersection number
`Published2.CuspPairing.intersection`.

## Main results

* `Published2.Links.CuspPairing.wedgeWeight_mem_closedWeights_iff`: the closed weights are the
  official corner weights of cycles.
* `Published2.Links.CuspPairing.mem_closedWeights_iff`: the closed weights are those whose fluxes
  are an official cycle.
* `Published2.Links.CuspPairing.cuspPairing_eq`: the pairing is minus twice the official
  intersection number of the fluxes.
-/

open SpineCalculus TuraevViro TuraevViro.GluedTetrahedra

namespace Published2.Links.CuspPairing

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)

/-- **The closed weights are the official corner weights of cycles.** For an oriented ideal
triangulation let `w` be integers at the corners that vanish at the unused entries. They are an
official element of `Published2.CuspWeights.closedWeights` exactly when, read at the corners of the
triangulated cusps, they are closed in the sense of the proofs. -/
theorem wedgeWeight_mem_closedWeights_iff {w : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hw : ∀ t a, w t a a = 0) :
    wedgeWeight w ∈ closedWeights (cuspDarts h) ↔ w ∈ CuspWeights.closedWeights T :=
  (SpineCalculus.wedgeWeight_mem_closedWeights_iff h w).trans
    ⟨fun h' => ⟨hw, fun t a _ ha => absurd (h.1 t a) ha, h'⟩, fun h' => h'.2.2⟩

/-- **Closed weights are official cycles.** On the triangulated cusps of an oriented ideal
triangulation the weights that are closed in the sense of the proofs are those whose fluxes through
the sides are the fluxes of an official cycle `φ`. -/
theorem mem_closedWeights_iff {w : T.Wedge → ℤ} :
    w ∈ closedWeights (cuspDarts h) ↔ ∃ φ ∈ T.peripheralCycles,
      ∀ s, sideFluxMap (cuspDarts h) w s = φ s.1 (s.2.1 0) (s.2.1 1) := by
  obtain ⟨w, rfl⟩ := wedgeWeight_surjective w
  refine ⟨fun hw => ⟨_, (SpineCalculus.wedgeWeight_mem_closedWeights_iff h w).1 hw,
    sideFluxMap_wedgeWeight h w⟩, fun ⟨φ, hφ, hs⟩ => ?_⟩
  obtain ⟨v, rfl⟩ := exists_sideFlux_eq hφ
  have e : sideFluxMap (cuspDarts h) (wedgeWeight w) = sideFluxMap (cuspDarts h) (wedgeWeight v) :=
    funext fun s => (hs s).trans (sideFluxMap_wedgeWeight h v s).symm
  rw [SpineCalculus.mem_closedWeights_iff, e, ← SpineCalculus.mem_closedWeights_iff]
  exact (SpineCalculus.wedgeWeight_mem_closedWeights_iff h v).2 hφ

/-- **The pairing is minus twice the intersection number.** On the triangulated cusps of an oriented
ideal triangulation the pairing of the proofs, of any two weights of the corners, is minus twice the
official intersection number of their fluxes. -/
theorem cuspPairing_eq (w w' : T.Tet → Fin 4 → Fin 4 → ℤ) :
    (cuspPairing (cuspDarts h) (wedgeWeight w) (wedgeWeight w') : ℚ) =
      -2 * Published2.CuspPairing.intersection T (fun t a b => (T.sideFlux w t a b : ℚ))
        fun t a b => (T.sideFlux w' t a b : ℚ) := by
  have hd := congrArg (Int.cast (R := ℚ))
    (Published2.CuspPairing.sum_det_sideFlux w _ (sideFlux_self w') (sum_sideFlux w'))
  rw [cuspPairing_wedgeWeight, Published2.CuspPairing.intersection]
  push_cast at hd ⊢
  rw [hd]
  ring

end Published2.Links.CuspPairing
