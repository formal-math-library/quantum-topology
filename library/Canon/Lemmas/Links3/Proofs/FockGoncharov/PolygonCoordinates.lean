import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.DevelopCoordinates
import Canon.Lemmas.Links3.Proofs.FockGoncharov.ChartIndex

/-!
# The coordinates of a polygon of flags with paired sides

A closed surface cut along a curve is a polygon with paired sides, and a framed local system on it
is given by the flags `G` at the vertices of the polygon and the pairings `h`. The logarithmic
coordinates `GarsideBaxter.HigherTeichmuller.polygonCoord G h` are the logarithms of the official
ones.

## Main results

* `Published3.Links.PolygonCoordinates.cellCoordEquiv`: the space of logarithmic coordinates
  consists of the real functions on the official index set.
* `Published3.Links.PolygonCoordinates.exp_polygonCoord_face`: vertex functions.
* `Published3.Links.PolygonCoordinates.exp_polygonCoord_edge`: edge functions.
* `Published3.Links.PolygonCoordinates.hasCoordinates_polygonCoord`: the coordinates of a framed
  local system that is presented by the polygon.
-/

open FockGoncharov GarsideBaxter.HigherTeichmuller
open Published3.Links.ChartIndex (cellIndexEquiv)
open Surface (triangleMid)
open scoped MatrixGroups

noncomputable section

namespace Published3.Links.PolygonCoordinates

variable {r m : ℕ}

/-- **The logarithmic coordinates are the real functions on the official index set** of the chart
of the triangulated polygon. -/
def cellCoordEquiv (r m : ℕ) :
    CellCoord r m ≃ₗ[ℝ] (FockGoncharov.ChartIndex (CellFace r) (CellEdge r) m → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (cellIndexEquiv r m).symm

variable {G : Fin (4 * r + 6) → Flag ℝ m} {h : Fin (4 * r + 6) → PGL(m, ℝ)}

/-- **The coordinates in a face are the logarithms of the vertex functions** of its three flags. -/
theorem exp_polygonCoord_face {t : CellFace r} {w : TripleIndex m}
    (hw : 0 < vertexCoordinate (fun k => faceFlags G (t, k)) w.1) :
    Real.exp (cellCoordEquiv r m (polygonCoord G h) (.inl (t, w))) =
      vertexCoordinate (fun k => faceFlags G (t, k)) w.1 :=
  Real.exp_log hw

/-- **The coordinates on an edge are the logarithms of the edge functions** of the four flags
around it, the face beyond the edge being carried back by the pairing. -/
theorem exp_polygonCoord_edge {e : CellEdge r} {a : Finset.Ioo 0 m}
    (ha : 0 < edgeCoordinate (sideQuad G (sideJump h (edgeSide (e, false))) (edgeSide (e, false)))
      a) :
    Real.exp (cellCoordEquiv r m (polygonCoord G h) (.inr (e, a))) =
      edgeCoordinate (sideQuad G (sideJump h (edgeSide (e, false))) (edgeSide (e, false))) a := by
  refine Eq.trans ?_ (Real.exp_log ha)
  have h1 : (a : ℕ) - 1 + 1 = a := Nat.sub_add_cancel (Finset.mem_Ioo.1 a.2).1
  conv_rhs => rw [← h1]
  rfl

variable {M : Type*} [TopologicalSpace M] {P : Finset M}

/-- The polygon with the flags `G` and the pairings `h` **presents the framed local system** `L` on
a surface whose ideal triangulation `T` has the faces and edges of the polygon: seen from the centre
of a face, the flags of `L` at its corners are those of the polygon in some frame; and so are,
seen from the midpoint of a side, the flags at the corners of the two faces along it, if the
face beyond the side is carried back by the pairing. -/
structure Presents (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (CellFace r) (CellEdge r))
    (L : FramedLocalSystem ℝ m P) (G : Fin (4 * r + 6) → Flag ℝ m)
    (h : Fin (4 * r + 6) → PGL(m, ℝ)) : Prop where
  /-- The flags at the corners of a face. -/
  face (t : CellFace r) : ∃ B : PGL(m, ℝ), ∀ k,
    IsCornerFlag T L t k triangleCentre (B • faceFlags G (t, k))
  /-- The flags at the corners of the two faces along a side. -/
  side (q : CellFace r × Fin 3) : ∃ B : PGL(m, ℝ),
    (∀ i, IsCornerFlag T L q.1 (q.2 + i) (triangleMid q.2) (B • faceFlags G (q.1, q.2 + i))) ∧
      IsCornerFlag T L (mateSide q).1 ((mateSide q).2 + 2) (triangleMid (mateSide q).2)
        (B • (sideJump h q)⁻¹ • faceFlags G ((mateSide q).1, (mateSide q).2 + 2))

/-- **The coordinates of a framed local system**: if a polygon with positive vertex and edge
functions presents `L`, then the exponentials of its logarithmic coordinates are the coordinates of
`L` in the chart of the triangulation. -/
theorem hasCoordinates_polygonCoord
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (CellFace r) (CellEdge r)}
    (hT : ∀ q : CellFace r × Fin 3, T.side q.1 q.2 = (sideEdge q).1)
    {L : FramedLocalSystem ℝ m P} (hL : Presents T L G h)
    (hgen : ∀ t, IsGenericTriple fun k => faceFlags G (t, k))
    (hv : ∀ (t : CellFace r) (w : TripleIndex m),
      0 < vertexCoordinate (fun k => faceFlags G (t, k)) w.1)
    (he : ∀ (q : CellFace r × Fin 3) (a : ℕ), 0 < a → a < m →
      0 < edgeCoordinate (sideQuad G (sideJump h q) q) a) :
    HasCoordinates T (fun e => edgeSide (e, false)) L
      fun i => Real.exp (cellCoordEquiv r m (polygonCoord G h) i) := by
  refine ⟨fun t => ?_, fun e => ?_⟩
  · obtain ⟨B, hB⟩ := hL.face t
    refine ⟨_, hB, isGenericTriple_smul (hgen t) B, fun w => ?_⟩
    rw [vertexCoordinate_smul]
    exact exp_polygonCoord_face (hv t w)
  · set q := edgeSide (e, false) with hq
    obtain ⟨B, hB, hB'⟩ := hL.side q
    have hqe : sideEdge q = (e, false) := sideEdge_edgeSide _
    refine ⟨(hT q).trans (by rw [hqe]), (mateSide q).1, (mateSide q).2,
      (hT (mateSide q)).trans (by rw [sideEdge_mateSide, hqe]), fun hmate => ?_,
      fun i => B • sideQuad G (sideJump h q) q i, ?_, hB', hB 1, hB 2, fun a => ?_⟩
    · have h1 := sideEdge_mateSide q
      rw [show mateSide q = q from hmate, hqe] at h1
      simp at h1
    · have h0 := hB 0
      rw [add_zero] at h0
      exact h0
    · rw [edgeCoordinate_smul]
      exact exp_polygonCoord_edge (he q a (Finset.mem_Ioo.1 a.2).1 (Finset.mem_Ioo.1 a.2).2)

end Published3.Links.PolygonCoordinates
