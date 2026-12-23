/-
The labellings of the loops at a vertex as labellings of the edges at it.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageEntry
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageGauge

/-!
# The labels of the loops at a vertex

The loop of a plaquette runs in one of the two directions round the edge dual to it, and the label
of the new triangle over the edge in the prism is the label of the loop in the direction of the
edge. So the labellings of the curves of a vertex are the labellings of the edges at it, with the
dual taken at the plaquettes whose loop runs backwards; the dimensions do not see this.

## Main definitions

* `LatticeConjectures.DualCellulation.loopLabel`: a label or its dual, by the direction.
* `LatticeConjectures.DualCellulation.loopLabels`: the labelling of the curves given by labels of
  the edges at a vertex.

## Main results

* `LatticeConjectures.DualCellulation.sum_curveLabels_eq_sum_edgeAt`
-/

open PreAbstractSimplicialComplex

namespace LatticeConjectures.DualCellulation

open FusionTheory

universe u w'

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- A label, or its dual where the loop runs backwards. -/
def loopLabel (backwards : Bool) (s : M) : M :=
  if backwards then T.dual s else s

/-- Turning a label round twice gives it back. -/
@[simp]
theorem loopLabel_loopLabel (backwards : Bool) (s : M) :
    loopLabel T backwards (loopLabel T backwards s) = s := by
  cases backwards <;> simp [loopLabel, T.dual_dual]

/-- The dimension does not see the direction. -/
@[simp]
theorem qdim_loopLabel (backwards : Bool) (s : M) :
    T.qdim (loopLabel T backwards s) = T.qdim s := by
  cases backwards <;> simp [loopLabel, T.qdim_dual]

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y}
  (G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge)
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  (ω : G.Plaquette → Bool) (v : Fin τ.numVertices)

/-- The labelling of the curves given by labels `j` of the edges at `v` in their directions: the
curves of `v` carry them, turned round where `ω` says so, the others the unit. -/
noncomputable def loopLabels (j : EdgeAt v → M) (p : G.Plaquette) : M :=
  if h : (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v then
    loopLabel T (ω p) (j ⟨G.plaquetteEdge p, h⟩)
  else T.one

omit [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)] in
/-- The label of a curve at `v`. -/
theorem loopLabels_of_mem (j : EdgeAt v → M) {p : G.Plaquette}
    (h : (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v) :
    loopLabels T G ω v j p = loopLabel T (ω p) (j ⟨G.plaquetteEdge p, h⟩) :=
  dif_pos h

variable [Fintype G.Plaquette] [DecidableEq G.Plaquette]

omit [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)] in
/-- **The sum over the curves of a vertex is the sum over the edges at it**, each weighted by
the dimensions of the labels. -/
theorem sum_curveLabels_eq_sum_edgeAt (hb : Function.Bijective G.plaquetteEdge)
    (f : (G.Plaquette → M) → ℂ) :
    ∑ lab ∈ curveLabels T (vertexPlaquettes τ G v),
        ((vertexPlaquettes τ G v).map fun p => (T.qdim (lab p) : ℂ)).prod * f lab =
      ∑ᶠ j : EdgeAt v → M, (∏ᶠ e, (T.qdim (j e) : ℂ)) * f (loopLabels T G ω v j) := by
  classical
  let e := Equiv.ofBijective _ hb
  have : Fintype τ.complex.toPreAbstractSimplicialComplex.OrdEdge := Fintype.ofEquiv _ e
  have hmem : ∀ j, loopLabels T G ω v j ∈ curveLabels T (vertexPlaquettes τ G v) := fun j => by
    rw [curveLabels, Fintype.mem_piFinset]
    intro p
    by_cases h : (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v
    · simp [mem_vertexPlaquettes τ G, h]
    · simp [mem_vertexPlaquettes τ G, loopLabels, h]
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_bij' (fun j _ => loopLabels T G ω v j)
    (fun lab _ d => loopLabel T (ω (e.symm d.1)) (lab (e.symm d.1))) (fun j _ => hmem j)
    (fun _ _ => Finset.mem_univ _) (fun j _ => ?_) (fun lab hlab => ?_) fun j _ => ?_).symm
  · funext d
    obtain ⟨d, hd⟩ := d
    obtain ⟨p, rfl⟩ := e.surjective d
    simp only [e.symm_apply_apply]
    rw [loopLabels_of_mem T G ω v j hd, loopLabel_loopLabel]
    rfl
  · funext p
    rw [curveLabels, Fintype.mem_piFinset] at hlab
    by_cases h : (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v
    · rw [loopLabels_of_mem T G ω v _ h]
      simp only [show e.symm (G.plaquetteEdge p) = p from e.symm_apply_apply p,
        loopLabel_loopLabel]
    · have := hlab p
      simp only [mem_vertexPlaquettes τ G, h, if_false, Finset.mem_singleton] at this
      simp [loopLabels, h, this]
  · congr 1
    rw [finprod_eq_prod_of_fintype, vertexPlaquettes, Finset.prod_map_toList]
    refine Finset.prod_bij' (fun d _ => e.symm d.1)
      (fun p hp => ⟨G.plaquetteEdge p, (Finset.mem_filter.1 hp).2⟩) ?_ ?_ ?_ ?_ ?_
    · intro d _
      simpa [show G.plaquetteEdge (e.symm d.1) = d.1 from e.apply_symm_apply _] using d.2
    · intro p hp
      exact Finset.mem_univ _
    · intro d _
      exact Subtype.ext (e.apply_symm_apply _)
    · intro p hp
      exact e.symm_apply_apply p
    · intro d _
      obtain ⟨d, hd⟩ := d
      obtain ⟨p, rfl⟩ := e.surjective d
      simp only [e.symm_apply_apply]
      rw [loopLabels_of_mem T G ω v j hd, qdim_loopLabel]
      rfl

end LatticeConjectures.DualCellulation
