/-
The space of stable maps to the sphere near the maps that a torus fixes.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartGroup
import Canon.Lemmas.GromovWitten.VirtualClass.ChartOpen
import Canon.Lemmas.GromovWitten.VirtualClass.SidesChart

/-!
# The space of stable maps near the fixed maps

Near the stable maps that a torus fixes, the space of stable maps to the sphere is the set of zeros
of the residues in the charts of the graphs of these maps, divided by the symmetries of the graphs.
The Euler class of a graph is that of the residues and the branch points in these charts.

## Main results

* `GromovWitten.FixedMaps.exists_isOpenEmbedding_graphChart`
* `GromovWitten.FixedMaps.isSidesEuler_graphModel`
-/

open Polynomial Topology StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)

/-- **The space of stable maps near the fixed maps** with the graph `Γ` is the set of zeros of the
residues in the chart of `Γ`, divided by the finite group of the symmetries of `Γ`.  The fixed maps
are the zero vectors: `IsChartMap.toModuli_eq_glueMap`.  The scalars act on both:
`IsChartMap.smul`.  A stable map has as many automorphisms as its point in the quotient:
`IsChartMap.card_automorphisms`.  The order of the group is the number of automorphisms of `Γ` times
the degrees of the covers: `card_symmetryGroup`. -/
theorem exists_isOpenEmbedding_graphChart :
    ∃ F : MulAction.orbitRel.Quotient (symmetryGroup Γ) (GraphChart Γ hd) → StableMap.Moduli g 0 d,
      IsOpenEmbedding F ∧ ∀ y f, IsChartMap y f → F (Quotient.mk _ y) = f.toModuli := by
  choose f hf using exists_isChartMap (Γ := Γ) (hd := hd)
  have h {y y' : GraphChart Γ hd} {f f' : StableMap g 0 d} (h : IsChartMap y f)
      (h' : IsChartMap y' f') : f.toModuli = f'.toModuli ↔
        Quotient.mk (MulAction.orbitRel (symmetryGroup Γ) _) y = Quotient.mk _ y' :=
    Quotient.eq.trans <| (h.equiv_iff_exists_smul_eq h').trans <| Iff.trans
      ⟨fun ⟨s, hs⟩ => ⟨s⁻¹, inv_smul_eq_iff.2 hs.symm⟩, fun ⟨s, hs⟩ =>
        ⟨s⁻¹, inv_smul_eq_iff.2 hs.symm⟩⟩ Quotient.eq.symm
  refine ⟨Quotient.lift (fun y => (f y).toModuli) fun y y' hy => (h (hf y) (hf y')).2
    (Quotient.sound hy), isOpenEmbedding_of_isChartMap (fun {y _} hy => (h (hf y) hy).2 rfl)
      isQuotientMap_quot_mk ?_ rfl, fun y f' hy => (h (hf y) hy).2 rfl⟩
  rintro ⟨y⟩ ⟨y'⟩ hy
  exact (h (hf y) (hf y')).1 hy

/-- **The Euler class of a graph** is that of the residues and the branch points in its chart. -/
theorem isSidesEuler_graphModel :
    VertexChart.IsSidesEuler (fun v => (graphModel Γ hd v).toVertexChart) (two_lt_numPoints Γ ![])
      d.factorial_pos ((graphEuler hd Γ).comp (C (algebraMap ℂ _ (d ! : ℕ)) * X)) :=
  isSidesEuler_graphEuler hd _ (degree_dvd_factorial Γ) _

end GromovWitten.FixedMaps
