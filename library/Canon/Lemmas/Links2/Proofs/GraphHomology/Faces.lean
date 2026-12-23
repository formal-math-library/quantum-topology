import Canon.Lemmas.Links2.Proofs.GraphHomology.Chains
import Canon.Lemmas.Links2.Proofs.Surface.FatGraph
import Canon.Published2.GraphHomology.Closed

/-!
# Faces of fat graphs and the homology of the closed surface

The proofs on mapping classes fill the boundary cycles of a fat graph with discs.  These boundary
cycles are the faces of the official fat graph, and the first homology of the closed surface is the
official one, with the same induced maps.

## Main definitions

* `Published2.Links.GraphHomology.fatGraph`: the official fat graph on the darts.

## Main results

* `Published2.Links.GraphHomology.faceEquiv`: the faces.
* `Published2.Links.GraphHomology.coe_faceBoundary`: the boundaries of the faces.
* `Published2.Links.GraphHomology.closedHomologyEquiv`: the homology of the closed surface.
* `Published2.Links.GraphHomology.closedMap_eq`: the induced maps.
-/

open Equiv.Perm Surface.FatGraph

noncomputable section

namespace Published2.Links.GraphHomology

open FatGraphMap (graph graphMap)

variable {G H : Surface.FatGraph}

/-- The official fat graph of a fat graph of the proofs, with every link named after the dart that
runs along it.  The next link at its end comes from the rotation at the tail of the reversed
dart. -/
def fatGraph (G : Surface.FatGraph) : FatGraph (Quotient (SameCycle.setoid G.σ)) G.Dart where
  toLinkGraph := graph G
  next := Function.Involutive.toPerm G.τ G.τ_τ * G.σ * (Function.Involutive.toPerm G.τ G.τ_τ)⁻¹
  target_next d := by
    refine (congrArg (Quotient.mk _) (G.τ_τ (G.σ (G.τ d)))).trans (Quotient.sound ?_)
    exact sameCycle_apply_left.2 (SameCycle.refl _ _)
  sameCycle _ _ h := sameCycle_conj.2 (Quotient.exact h)
  finite_links := G.finite_dart
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- This is the fat graph `SurfaceFatGraph.toFatGraph G`, where every link has the name of the
reversed dart. -/
theorem fatGraph_eq_toFatGraph (d : G.Dart) :
    G.τ ((fatGraph G).reverse d) = (SurfaceFatGraph.toFatGraph G).reverse (G.τ d) ∧
      (fatGraph G).target d = (SurfaceFatGraph.toFatGraph G).target (G.τ d) ∧
        G.τ ((fatGraph G).next d) = (SurfaceFatGraph.toFatGraph G).next (G.τ d) :=
  ⟨rfl, rfl, G.τ_τ _⟩

/-- The step along the boundary of a face is the same. -/
theorem facePerm_fatGraph (G : Surface.FatGraph) : (fatGraph G).facePerm = G.nextPerm :=
  Equiv.ext fun d => G.τ_τ (G.σ (G.τ d))

/-- **The boundary cycles are the faces** of the official fat graph. -/
def faceEquiv (G : Surface.FatGraph) : G.Face ≃ FatGraph.Face (fatGraph G) :=
  have : IsEmpty {x // ∀ d, (fatGraph G).target d ≠ x} := ⟨fun ⟨x, hx⟩ => by
    obtain ⟨d, rfl⟩ := Quotient.mk_surjective x
    exact hx (G.τ d) (congrArg (Quotient.mk _) (G.τ_τ d))⟩
  (Quotient.congr (Equiv.refl _) fun _ _ => by rw [facePerm_fatGraph]; rfl).trans
    (Equiv.sumEmpty _ _).symm

/-- The boundary cycle of a dart is the face whose boundary runs along it. -/
theorem faceEquiv_face (d : G.Dart) :
    faceEquiv G (G.face d) = FatGraph.faceOf (fatGraph G) d :=
  rfl

/-- **The boundaries of the faces agree.** -/
theorem coe_faceBoundary (a : FatGraph.Face (fatGraph G) → ℚ) :
    (GraphHomology.faceBoundary ℚ (fatGraph G) a : G.Dart → ℚ) = G.faceChain (a ∘ faceEquiv G) :=
  rfl

/-- The cycles that bound faces are the same. -/
theorem map_range_faceBoundary (G : Surface.FatGraph) :
    (LinearMap.range (GraphHomology.faceBoundary ℚ (fatGraph G))).map
        (LinearEquiv.ofEq _ _ (cycles_eq G) : GraphHomology.cycles ℚ (graph G) →ₗ[ℚ] G.cycles) =
      (LinearMap.range G.faceChain).comap G.cycles.subtype := by
  ext c
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a ∘ faceEquiv G, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, ⟨a ∘ (faceEquiv G).symm, rfl⟩, Subtype.ext (Eq.trans ?_ ha)⟩
    refine (coe_faceBoundary _).trans (congrArg G.faceChain ?_)
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- **The first homology of the closed surface** is the official one. -/
def closedHomologyEquiv (G : Surface.FatGraph) :
    GraphHomology.ClosedHomology ℚ (fatGraph G) ≃ₗ[ℚ] G.ClosedCycles :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (cycles_eq G)) (map_range_faceBoundary G)

/-- The class of a cycle is the class of the same cycle. -/
theorem closedHomologyEquiv_mk (c : GraphHomology.cycles ℚ (graph G)) :
    closedHomologyEquiv G (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (LinearEquiv.ofEq _ _ (cycles_eq G) c) :=
  rfl

variable {g : FatMap G G} {π : Equiv.Perm G.Face}

/-- A map that permutes the boundary cycles carries the boundaries of faces to such boundaries. -/
theorem range_faceBoundary_le_comap (hπ : g.PermutesFaces π) :
    LinearMap.range (GraphHomology.faceBoundary ℚ (fatGraph G)) ≤
      (LinearMap.range (GraphHomology.faceBoundary ℚ (fatGraph G))).comap
        (GraphHomology.cycleMap ℚ (graphMap g.toWalkMap)) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨FunOnFinite.linearMap ℚ ℚ π (a ∘ faceEquiv G) ∘ (faceEquiv G).symm, Subtype.ext ?_⟩
  rw [coe_faceBoundary, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, ← hπ]
  exact (coe_cycleMap g.toWalkMap (GraphHomology.faceBoundary ℚ (fatGraph G) a)).symm

/-- **The maps on the homology of the closed surface agree.** -/
theorem closedMap_eq (hπ : g.PermutesFaces π) (x : GraphHomology.ClosedHomology ℚ (fatGraph G)) :
    closedHomologyEquiv G (GraphHomology.closedMap ℚ (Γ := fatGraph G) (Δ := fatGraph G)
      (graphMap g.toWalkMap) (range_faceBoundary_le_comap hπ) x) =
        hπ.closedMap (closedHomologyEquiv G x) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg (Submodule.Quotient.mk (p := (LinearMap.range G.faceChain).comap
    G.cycles.subtype)) (Subtype.ext (coe_cycleMap g.toWalkMap c))

end Published2.Links.GraphHomology
