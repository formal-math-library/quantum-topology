import Canon.Lemmas.FurtherNotions.BoundaryStrings.KeptBoundary
import Canon.Lemmas.FurtherNotions.BoundaryStrings.PathPiece
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Paths just above the boundary surface run beside the boundary

## Main results

* `FurtherNotions.BoundaryStrings.LatticeIn.mem_boundary_iff`: the boundary of the manifold that a
  lattice fills consists of the two-cells on the pieces that face the outside.
* `FurtherNotions.BoundaryStrings.SurfacePath.exists_gap_boundary`: a path just above the boundary
  surface runs beside two-cells of the boundary.
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang SimplexGluing TopManifold

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {X : Type*} [TopologicalSpace X]

/-- The boundary of the manifold that a lattice fills consists of the two-cells on the pieces that
face the outside. -/
theorem LatticeIn.mem_boundary_iff (S : LatticeIn L X) (e : X ≃ₜ region L S.outside) (x : X) :
    x ∈ boundary 3 X ↔ ∃ f, flagCell L f ∈ S.outside ∧ ∃ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 ∧
      (e x : L.cellulatedSpace) = L.toCellulatedSpace f t := by
  have : CompactSpace (Space L.change) := Quot.compactSpace
  have hclosed : IsClosed (region L S.outside) :=
    isClosed_keptPart L.change {f | flagCell L f ∈ S.outside}
  have := isCompact_iff_compactSpace.1 hclosed.isCompact
  obtain ⟨_⟩ := S.isManifold
  have := e.symm.compactSpace
  have := e.isEmbedding.t2Space
  have hX : IsTopologicalManifold 3 X := isTopologicalManifold_of_compactSpace fun x =>
    ⟨_, mem_chart_source (EuclideanHalfSpace 3) x⟩
  rw [← preimage_boundary e]
  exact mem_boundary_keptPart_iff L S.hasPassage (O := {f | flagCell L f ∈ S.outside})
    (fun _ hi f => iff_of_eq (congrArg (· ∈ S.outside) (flagCell_change L hi f)))
    (hX.of_homeomorph e) (e x)

/-- **A path just above the boundary surface runs beside the boundary.**  All its points lie on one
piece of the surface cut along the two-cells, and the two-cells around this piece are in the
boundary of the manifold that the lattice fills. -/
theorem SurfacePath.exists_gap_boundary [DecidableEq V] {Q : Type*} {S : LatticeIn L X}
    {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q} (C : SurfacePath S K i q)
    (e : X ≃ₜ region L S.outside) :
    ∃ f, IsSubsystem i L K f ∧ ∃ o, (∀ x ∈ C.start :: (C.inner ++ [C.stop]),
      ∃ g, (∀ j, f _ _ _ j < x.2.2.2 ↔ j.castSucc < g) ∧
        Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, g⟩ = o) ∧
      ∀ c, flagCell L c = o → ∀ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 →
        ∃ y ∈ boundary 3 X, (e y : L.cellulatedSpace) = L.toCellulatedSpace c t := by
  obtain ⟨f, hf, h⟩ := C.isAbove
  obtain ⟨g, hg, ho⟩ := h _ List.mem_cons_self
  refine ⟨f, hf, Quot.mk L.AreAdjacent ⟨C.start.1, C.start.2.1, C.start.2.2.1, g⟩, fun x hx => ?_,
    fun c hc t ht => ?_⟩
  · rw [C.follows, C.start_eq] at hx
    obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hx
    rw [← C.start_eq]
    exact exists_gap_iterate hf (fun y => C.start_eq ▸ mapPoint_ne_start hf C.ne_curve y) hg n
  · have hr : L.toCellulatedSpace c t ∈ region L S.outside :=
      (toCellulatedSpace_mem_region_iff L S.outside c t).2 fun _ => ht
    exact ⟨e.symm ⟨_, hr⟩, (S.mem_boundary_iff e _).2 ⟨c, hc ▸ ho, t, ht, by simp⟩, by simp⟩

end FurtherNotions.BoundaryStrings
