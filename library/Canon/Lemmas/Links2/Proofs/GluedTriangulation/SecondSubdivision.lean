/-
The barycentric subdivisions of a triangulation in the proofs and the official ones.
-/
import Canon.Lemmas.Links2.GluingFlag.SimplexCells
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Flags
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleSubdivision
import Canon.Published2.GluingFlag.OrientedSubdivision
import Canon.Published2.GluingFlag.Triangulation

/-!
# The first and the second barycentric subdivision of a triangulation

The barycentric subdivision that the proofs give to a partially ideal triangulation of a 3-manifold
has the official subdivision of its gluing as its gluing.

The proofs describe the second barycentric subdivision of a gluing of tetrahedra as an ordered
simplicial complex.  It is the official second subdivision, and so are the signs that an orientation
of the gluing gives to its tetrahedra.

## Main results

* `Published2.Links.GluedTriangulation.gluing_barycentric`: the subdivision of a triangulation.
* `Published2.Links.GluedTriangulation.labelCellIso`: the vertices of the second subdivision and
  their order.
* `Published2.Links.GluedTriangulation.map_mem_secondComplex_iff`: its simplices.
* `Published2.Links.GluedTriangulation.sign_orientedSubdivision`: the signs of its tetrahedra.
-/

noncomputable section

namespace Published2.Links.GluedTriangulation

open Published2.GluingFlag (barycentricSubdivision orientedSubdivision secondComplex simplices)

open scoped Manifold in
/-- **Subdivisions of triangulations agree**: the subdivision of a partially ideal triangulation in
the proofs has the tetrahedra, the gluings and the ideal vertices of the official subdivision. -/
theorem gluing_barycentric {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : Canon.GluedTriangulation M) :
    (toPartiallyIdeal T.barycentric).gluing =
      (GluingFlag.subdividedTriangulation (toPartiallyIdeal T)).gluing :=
  rfl

variable (T : Canon.TetrahedralGluing)

/-- The simplex of the official first subdivision that a vertex of the second one stands for.  The
vertex is a cell of flags, and the small tetrahedra of these flags have the simplex as the face
whose vertices are numbered by the levels of the cell. -/
def cellSimplex (a : T.LabelCell) : simplices (barycentricSubdivision (pairing T)) :=
  a.2.lift (fun x => ⟨EdgeDegree.simplex (barycentricSubdivision (pairing T)) x a.levels,
    x, _, a.levels_nonempty, rfl⟩) fun _ hj x =>
      Subtype.ext (GluingFlag.simplex_adjacent x (Finset.mem_compl.1 hj))

theorem labelCell_eq_iff {S : Finset (Fin 4)} (hS : S.Nonempty) {x y : T.Flag} :
    T.labelCell S hS x = T.labelCell S hS y ↔ GluingFlag.Cell.mk (pairing T) (S : Set (Fin 4))ᶜ x =
      GluingFlag.Cell.mk (pairing T) (S : Set (Fin 4))ᶜ y := by
  rw [← Finset.coe_compl, ← cellEquiv_cell, ← cellEquiv_cell, (cellEquiv T Sᶜ).apply_eq_iff_eq]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg (Sigma.mk _) h⟩

theorem cellSimplex_le_iff {a b : T.LabelCell} : cellSimplex T a ≤ cellSimplex T b ↔ a ≤ b := by
  obtain ⟨⟨S, hS⟩, a⟩ := a
  obtain ⟨⟨R, hR⟩, b⟩ := b
  induction a using Quot.ind with | mk x
  induction b using Quot.ind with | mk y
  refine (GluingFlag.simplex_subset_iff hS).trans
    ⟨fun h => ⟨h.1, y, rfl, ((labelCell_eq_iff T hS).2 h.2).symm⟩, fun h => ⟨h.1, ?_⟩⟩
  exact ((labelCell_eq_iff T hS).1 (Canon.TetrahedralGluing.cell_eq_of_le h (x := y) rfl)).symm

/-- **The vertices of the second subdivision**, with their order, are the simplices of the official
first subdivision. -/
def labelCellIso : T.LabelCell ≃o simplices (barycentricSubdivision (pairing T)) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (cellSimplex T) fun _ _ => cellSimplex_le_iff T)
    fun ⟨_, x, S, hS, h⟩ => ⟨T.labelCell S hS x, Subtype.ext h⟩

/-- **Second subdivisions agree**: the simplices of the complex of the proofs correspond to those of
the official second subdivision. -/
theorem map_mem_secondComplex_iff {c : Finset T.LabelCell} :
    c.map (labelCellIso T).toEmbedding ∈ (secondComplex (pairing T)).faces ↔
      c ∈ T.chainComplex.faces := by
  refine and_congr Finset.map_nonempty ?_
  rw [Finset.coe_map]
  exact IsChain.image_iso_iff (φ := labelCellIso T)

/-- **Orders of the vertices agree.** -/
theorem lt_labelCellIso_iff {a b : T.LabelCell} :
    (secondComplex (pairing T)).lt (labelCellIso T a) (labelCellIso T b) ↔
      T.chainComplex.rel a b :=
  (labelCellIso T).lt_iff_lt

/-- **Signs agree**: if a gluing is oriented, then tetrahedra of the two complexes with the same
vertices have the same sign. -/
theorem sign_orientedSubdivision {s : T.Tetrahedron → ℤˣ} (hs : T.IsSigned s)
    [DecidableEq (simplices (barycentricSubdivision (pairing T)))]
    {t : T.chainComplex.Simplex 3} {t' : (secondComplex (pairing T)).OrderedSimplex 3}
    (h : ∀ i, labelCellIso T (t.1 i) = t'.1 i) :
    (orientedSubdivision (pairing T) ((isSigned_iff T s).1 hs)).sign t' =
      (T.doubleSubdivision hs).sign t := by
  obtain ⟨F, rfl⟩ := T.doubleSubdivisionEquiv.surjective t
  obtain rfl : GluingFlag.secondFlagEquiv (pairing T) F = t' := Subtype.ext (funext h)
  refine (congrArg (GluingFlag.flagSign (GluingFlag.flagSign s))
    ((GluingFlag.secondFlagEquiv (pairing T)).symm_apply_apply F)).trans (.trans ?_
      (congrArg (T.barycentric.flagSign (T.flagSign s))
        (T.doubleSubdivisionEquiv.symm_apply_apply F)).symm)
  exact (mul_comm _ _).trans (congrArg (· * _) (mul_comm _ _))

end Published2.Links.GluedTriangulation

end
