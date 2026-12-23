/-
The solid bounded by the standard surface as a three-manifold, and its capping disc.
-/
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.TopManifold.Basic

/-!
# The standard solid as a manifold

The solid handlebody bounded by the standard surface of genus `g` is a compact connected
three-manifold whose boundary is the standard surface.  The boundary is the union of the cut
surface `x ≤ level` and of a closed disc, the part `x ≥ level`, meeting in the level circle.

## Main results

* `Surface.StandardSolid.isTopologicalManifold_solid`, `boundary_solid`.
* `Surface.StandardSolid.exists_isEmbedding_capDisc`: the capping disc.
* `Surface.StandardSolid.carrier_union_cap`, `carrier_inter_cap`: the two parts of the boundary.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace Surface.StandardSolid

/-- The solid is compact. -/
theorem compactSpace_solid (g : ℕ) : CompactSpace (Manifold3.smoothHandlebody g) :=
  isCompact_iff_compactSpace.1 (Manifold3.isCompact_smoothHandlebody g)

/-- The solid is path connected. -/
theorem pathConnectedSpace_solid (g : ℕ) : PathConnectedSpace (Manifold3.smoothHandlebody g) :=
  isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_smoothHandlebody g)

/-- The standard surface lies in the solid. -/
theorem standard_subset_solid (g : ℕ) : standard g ⊆ Manifold3.smoothHandlebody g := by
  intro q hq
  exact le_of_eq hq

/-- The solid has charts into the half-space. -/
theorem exists_halfSpaceChart_solid (g : ℕ) (x : Manifold3.smoothHandlebody g) :
    ∃ Φ : OpenPartialHomeomorph (Manifold3.smoothHandlebody g) (EuclideanHalfSpace 3),
      x ∈ Φ.source := by
  obtain ⟨e, -⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody g
  exact Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e x

/-- **The solid is a three-manifold.** -/
theorem isTopologicalManifold_solid (g : ℕ) :
    IsTopologicalManifold 3 (Manifold3.smoothHandlebody g) :=
  have := compactSpace_solid g
  isTopologicalManifold_of_compactSpace (exists_halfSpaceChart_solid g)

/-- **The boundary of the solid is the standard surface.** -/
theorem boundary_solid (g : ℕ) :
    boundary 3 (Manifold3.smoothHandlebody g) =
      {x : Manifold3.smoothHandlebody g | (x : EuclideanSpace ℝ (Fin 3)) ∈ standard g} := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_smoothHandlebody_handlebody g
  ext x
  rw [Manifold3.mem_boundary_iff_of_homeomorph_handlebody e, ← he, mem_ofPred_eq,
    Manifold3.frontier_smoothHandlebody]
  rfl

/-- The capping disc: the part `x ≥ level` of the standard surface. -/
def capSet (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ standard g ∧ StandardCut.level g ≤ q 0}

/-- **The capping disc is a closed disc**, bounded by the level circle. -/
theorem exists_isEmbedding_capDisc (g : ℕ) :
    ∃ D : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3),
      IsEmbedding D ∧ range D = capSet g ∧
      ∀ u, D u 0 = StandardCut.level g ↔ ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨D, hD, -, hclosed, hsphere⟩ := StandardCut.exists_isOpenEmbedding_cap g
  refine ⟨fun u => D u, IsEmbedding.subtypeVal.comp (hD.isEmbedding.comp IsEmbedding.subtypeVal),
    ?_, fun u => ?_⟩
  · ext q
    constructor
    · rintro ⟨u, rfl⟩
      have h : D u ∈ D '' closedBall 0 1 := mem_image_of_mem D u.2
      rw [hclosed] at h
      exact ⟨(D u).2, h⟩
    · rintro ⟨hq, hl⟩
      have h : (⟨q, hq⟩ : standard g) ∈ D '' closedBall 0 1 := by rw [hclosed]; exact hl
      obtain ⟨u, hu, he⟩ := h
      exact ⟨⟨u, hu⟩, congrArg Subtype.val he⟩
  · constructor
    · intro h
      have h' : D u ∈ D '' sphere 0 1 := by rw [hsphere]; exact h
      exact mem_sphere_zero_iff_norm.1 (hD.injective.mem_set_image.1 h')
    · intro h
      have h' : D u ∈ D '' sphere 0 1 := mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h)
      rw [hsphere] at h'
      exact h'

/-- The boundary of the solid is the cut surface with the capping disc. -/
theorem carrier_union_cap (g : ℕ) : StandardCut.carrier g ∪ capSet g = standard g := by
  ext q
  exact ⟨fun h => h.elim And.left And.left,
    fun h => (le_total (q 0) (StandardCut.level g)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩

/-- The cut surface meets the capping disc in the level circle. -/
theorem carrier_inter_cap (g : ℕ) :
    StandardCut.carrier g ∩ capSet g = range (StandardCut.circlePoint g) := by
  ext q
  constructor
  · rintro ⟨hC, -, hl⟩
    have hq : (⟨q, hC⟩ : StandardCut.carrier g).1 0 = StandardCut.level g := le_antisymm hC.2 hl
    exact ⟨_, congrArg Subtype.val (StandardCut.circleMap_angle hq)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨StandardCut.circlePoint_mem g z, (StandardCut.circlePoint_mem g z).1,
      (point₃_zero _ _ _).ge⟩

/-- The cut surface is closed. -/
theorem isClosed_cutCarrier (g : ℕ) : IsClosed (StandardCut.carrier g) :=
  (StandardModel.isClosed_carrier g).inter
    (isClosed_le (f := fun q : EuclideanSpace ℝ (Fin 3) => q 0) (by fun_prop) continuous_const)

/-- The capping disc is closed. -/
theorem isClosed_capSet (g : ℕ) : IsClosed (capSet g) :=
  (StandardModel.isClosed_carrier g).inter
    (isClosed_le (g := fun q : EuclideanSpace ℝ (Fin 3) => q 0) continuous_const (by fun_prop))

end Surface.StandardSolid
