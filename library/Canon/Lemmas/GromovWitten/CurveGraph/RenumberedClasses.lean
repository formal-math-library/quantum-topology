/-
The classes of the curves at the vertices of a curve graph that is numbered anew.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.MarkBundle
import Canon.Lemmas.GromovWitten.CurveGraph.RenumberModuli
import Canon.Lemmas.GromovWitten.FixedMaps.RenumberedBundles

/-!
# Renumberings and the classes at the vertices

A renumbering of a curve graph maps the product of the moduli spaces of the curves at the vertices
to that of the new graph.  The pullback of classes keeps the Chern classes of the Hodge bundles and
of the cotangent lines, and the Euler classes of the tangent lines at the marked points of the whole
curve.

## Main definitions

* `GromovWitten.CurveGraph.IsRenumbering.pullback`: the pullback of classes.

## Main results

* `GromovWitten.CurveGraph.IsRenumbering.pullback_dualHodgeClass`
* `GromovWitten.CurveGraph.IsRenumbering.pullback_cotangentClass`
* `GromovWitten.CurveGraph.IsRenumbering.pullback_eulerClass_markBundle`
-/

open FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (relabelModuli)
open StableNodalCurve (Moduli)

variable {V V' E E' : Type} {n : ℕ} {ρ : Renumbering V E V' E'} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n} [DecidableEq V] [DecidableEq V'] (hρ : IsRenumbering ρ Γ Γ')

namespace IsRenumbering

/-- The pullback of classes along the map of the moduli spaces. -/
abbrev pullback : evenRing (∀ v, Moduli (Γ'.genus v) (Γ'.numPoints v)) →ₐ[ℂ]
    evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) :=
  evenPullback (hρ.homeomorph : C(_, _))

/-- A class of the curve at one vertex. -/
theorem pullback_atVertex (v : V)
    (x : evenRing (Moduli (Γ'.genus (ρ.vertex v)) (Γ'.numPoints (ρ.vertex v)))) :
    hρ.pullback (Γ'.atVertex (ρ.vertex v) x) =
      Γ.atVertex v (evenPullback (relabelModuli (hρ.genus v).symm (hρ.label v) : C(_, _)) x) := by
  refine Subtype.ext ((AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ x.1).trans
    (Eq.trans ?_ (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ x.1).symm))
  exact congrArg (ComplexCohomology.pullback · x.1)
    (ContinuousMap.ext fun y => hρ.homeomorph_apply y v)

/-- The dual of the Hodge bundle. -/
theorem pullback_dualHodgeClass (v : V) (w : ℂ) :
    hρ.pullback (Γ'.atVertex (ρ.vertex v) (dualHodgeClass _ _ w)) =
      Γ.atVertex v (dualHodgeClass _ _ w) := by
  rw [pullback_atVertex,
    FixedMaps.evenPullback_relabelModuli_dualHodgeClass _ _ (Γ.two_lt_numPoints v)]

/-- The place of an end of an edge or a marked point. -/
theorem place_slot {x : E × Bool ⊕ Fin n} (hx : ¬ Γ.IsPoint (Γ.slotVertex x)) :
    Γ'.place (ρ.slot x) = hρ.label _ ⟨Γ.place x, place_lt hx⟩ :=
  place_eq ((hρ.getElem?_slots_label hx _ _).2 (Γ.getElem?_place x))

/-- The cotangent line at an end of an edge or a marked point. -/
theorem pullback_cotangentClass {x : E × Bool ⊕ Fin n} (hx : ¬ Γ.IsPoint (Γ.slotVertex x))
    (hx' : ¬ Γ'.IsPoint (Γ'.slotVertex (ρ.slot x))) :
    hρ.pullback (Γ'.atVertex _ (cotangentClass ⟨Γ'.place (ρ.slot x), place_lt hx'⟩)) =
      Γ.atVertex _ (cotangentClass ⟨Γ.place x, place_lt hx⟩) := by
  have key {v' : V'} (hv' : v' = ρ.vertex (Γ.slotVertex x)) (y' : Fin (Γ'.numPoints v'))
      (hy' : (y' : ℕ) = hρ.label _ ⟨Γ.place x, place_lt hx⟩) :
      hρ.pullback (Γ'.atVertex v' (cotangentClass y')) =
        Γ.atVertex _ (cotangentClass ⟨Γ.place x, place_lt hx⟩) := by
    subst hv'
    rw [pullback_atVertex, Fin.ext hy',
      FixedMaps.evenPullback_relabelModuli_cotangentClass _ _ (Γ.two_lt_numPoints _)]
  exact key (hρ.slotVertex x) _ (hρ.place_slot hx)

variable [Fintype E] [Fintype E']

include hρ in
/-- The ends of edges at a vertex. -/
theorem newEnd_mem_edgeEnds {v : V} {s : E × Bool} :
    ρ.newEnd s ∈ Γ'.edgeEnds (ρ.vertex v) ↔ s ∈ Γ.edgeEnds v := by
  rw [mem_edgeEnds, mem_edgeEnds, ← slotVertex_inl, ← slotVertex_inl, ← Renumbering.slot_inl,
    hρ.slotVertex, ρ.vertex.apply_eq_iff_eq]

include hρ in
theorem sum_edgeEnds {M : Type*} [AddCommMonoid M] {w : E × Bool → M} {w' : E' × Bool → M}
    (hw : ∀ s, w' (ρ.newEnd s) = w s) (v : V) :
    ∑ s ∈ Γ'.edgeEnds (ρ.vertex v), w' s = ∑ s ∈ Γ.edgeEnds v, w s :=
  (Finset.sum_equiv ρ.newEnd (fun _ => hρ.newEnd_mem_edgeEnds.symm) fun s _ => (hw s).symm).symm

/-- **The tangent lines at a marked point** of the whole curve, if the torus turns the spheres with
the same speeds. -/
theorem pullback_eulerClass_markBundle {c : E → ℂ} {c' : E' → ℂ}
    (hc : ∀ s, endWeight c' (ρ.newEnd s) = endWeight c s) (y : Fin n) :
    hρ.pullback ((Γ'.markBundle c' y).eulerClass Γ'.two_lt_numPoints) =
      (Γ.markBundle c y).eulerClass Γ.two_lt_numPoints := by
  have h1 : Γ'.mark y = ρ.vertex (Γ.mark y) := hρ.slotVertex (.inr y)
  have h2 : Γ'.IsPoint (Γ'.mark y) ↔ Γ.IsPoint (Γ.mark y) := by rw [h1, hρ.isPoint_iff]
  by_cases hy : Γ.IsPoint (Γ.mark y)
  · rw [eulerClass_markBundle_of_isPoint hy, eulerClass_markBundle_of_isPoint (h2.2 hy),
      AlgHom.commutes, h1, hρ.sum_edgeEnds hc]
  · rw [eulerClass_markBundle_of_not_isPoint hy, eulerClass_markBundle_of_not_isPoint (mt h2.1 hy),
      map_neg]
    exact congrArg Neg.neg (hρ.pullback_cotangentClass (x := .inr y) hy (mt h2.1 hy))

end IsRenumbering

end GromovWitten.CurveGraph
