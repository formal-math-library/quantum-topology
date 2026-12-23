/-
A polygon of flags with paired sides is determined by its coordinates.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Develop

/-!
# Recognition of the developed polygon

The coordinates of the developed polygon of a point are that point, and conversely a polygon of
flags whose opposite sides are paired is, up to one element of `PGL_m(ℝ)`, the developed polygon
of its coordinates, and so are its pairings.

## Main statements

* `GarsideBaxter.HigherTeichmuller.vertexCoordinate_faceFlags_vertexFlag`,
  `GarsideBaxter.HigherTeichmuller.edgeCoordinate_sideQuad_vertexFlag`: the coordinates.
* `GarsideBaxter.HigherTeichmuller.exists_smul_vertexFlag_eq`: the recognition.
-/

open FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The flag of a polygon at the vertex of a corner. -/
def faceFlags (G : Fin (4 * r + 6) → Flag ℝ m) (q : CellFace r × Fin 3) : Flag ℝ m :=
  G ⟨cornerVertex q, cornerVertex_lt q⟩

/-- The four flags of a polygon round a side, the face beyond it carried back by `M`. -/
def sideQuad (G : Fin (4 * r + 6) → Flag ℝ m) (M : PGL(m, ℝ)) (q : CellFace r × Fin 3) :
    Fin 4 → Flag ℝ m :=
  ![faceFlags G q, M⁻¹ • faceFlags G ((mateSide q).1, (mateSide q).2 + 2),
    faceFlags G (q.1, q.2 + 1), faceFlags G (q.1, q.2 + 2)]

/-- The flag at the start of a side of the polygon. -/
theorem faceFlags_polygonSide (G : Fin (4 * r + 6) → Flag ℝ m) (j : Fin (4 * r + 6)) :
    faceFlags G (polygonSide j) = G j :=
  congrArg G (Fin.ext (cornerVertex_polygonSide j))

/-- The flag at the end of a side of the polygon. -/
theorem faceFlags_polygonSide_add_one (G : Fin (4 * r + 6) → Flag ℝ m) (j : Fin (4 * r + 6)) :
    faceFlags G ((polygonSide j).1, (polygonSide j).2 + 1) = G (j + 1) :=
  congrArg G (Fin.ext (cornerVertex_polygonSide_add_one j))

/-- The flags at the ends of a diagonal agree from both faces. -/
theorem faceFlags_diagonal (G : Fin (4 * r + 6) → Flag ℝ m) (t : Fin (4 * r + 3)) :
    faceFlags G (t.castSucc, 2) = faceFlags G (t.succ, 1) ∧
      faceFlags G (t.castSucc, 0) = faceFlags G (t.succ, 0) :=
  ⟨congrArg G (Fin.ext (by simp [cornerVertex])), congrArg G (Fin.ext (by simp [cornerVertex]))⟩

variable (x : CellCoord r m)

/-- The developed flags are those of the developed polygon. -/
theorem devFlag_eq_faceFlags (hm : 0 < m) (q : CellFace r × Fin 3) :
    devFlag x q = faceFlags (vertexFlag x) q :=
  devFlag_eq_vertexFlag x hm q (j := ⟨cornerVertex q, cornerVertex_lt q⟩) rfl

/-- The vertex functions of a developed polygon. -/
theorem vertexCoordinate_faceFlags_vertexFlag (hm : 0 < m) (t : CellFace r) (w : TripleIndex m) :
    vertexCoordinate (fun k => faceFlags (vertexFlag x) (t, k)) w.1 = faceValue x t w := by
  simp only [← devFlag_eq_faceFlags x hm]
  rw [show (fun k => devFlag x (t, k)) = fun k => (develop x t)⁻¹ • cellTriple x t k from rfl,
    vertexCoordinate_smul, vertexCoordinate_cellTriple]

/-- The edge functions of a developed polygon with its pairings. -/
theorem edgeCoordinate_sideQuad_vertexFlag (hm : 0 < m) (q : CellFace r × Fin 3) {a : ℕ}
    (ha : 0 < a) (ham : a < m) :
    edgeCoordinate (sideQuad (vertexFlag x) (sideMove x q) q) a = sideValue x q a := by
  obtain ⟨-, -, h⟩ := crossingElement_spec ((isGenericTriple_cellTriple x q.1).rotate q.2)
    ((isGenericTriple_cellTriple x (mateSide q).1).rotate (mateSide q).2) hm
    fun a _ _ => (sideValue_pos x q a).ne'
  have e : sideQuad (vertexFlag x) (sideMove x q) q = fun i => (develop x q.1)⁻¹ •
      ![sideTriple (cellTriple x) q 0,
        (cellCrossing x q)⁻¹ • sideTriple (cellTriple x) (mateSide q) 2,
        sideTriple (cellTriple x) q 1, sideTriple (cellTriple x) q 2] i := by
    funext i
    fin_cases i <;>
      simp [sideQuad, ← devFlag_eq_faceFlags x hm, devFlag, sideMove, sideTriple, mul_smul,
        add_comm]
  rw [e, edgeCoordinate_smul]
  exact h a ha ham

/-- A gluing of two faces with the edge functions of the point is its gluing element in the
standard charts. -/
theorem eq_cellCrossing (hm : 0 < m) {G : Fin (4 * r + 6) → Flag ℝ m} (q : CellFace r × Fin 3)
    {B B' : PGL(m, ℝ)} (hB : ∀ k, B • cellTriple x q.1 k = faceFlags G (q.1, k))
    (hB' : ∀ k, B' • cellTriple x (mateSide q).1 k = faceFlags G ((mateSide q).1, k))
    {M : PGL(m, ℝ)} (h0 : M • faceFlags G q = faceFlags G ((mateSide q).1, (mateSide q).2 + 1))
    (h1 : M • faceFlags G (q.1, q.2 + 1) = faceFlags G (mateSide q))
    (he : ∀ a, 0 < a → a < m → edgeCoordinate (sideQuad G M q) a = sideValue x q a) :
    B'⁻¹ * M * B = cellCrossing x q := by
  have hB0 := hB q.2
  have hB1 := hB' (mateSide q).2
  rw [Prod.mk.eta] at hB0 hB1
  refine (eq_crossingElement ((isGenericTriple_cellTriple x q.1).rotate q.2)
    ((isGenericTriple_cellTriple x (mateSide q).1).rotate (mateSide q).2) hm
    (A := B'⁻¹ * M * B) ?_ ?_).trans ?_
  · simp [mul_smul, inv_smul_eq_iff, hB', hB0, h0, add_comm]
  · simp [mul_smul, inv_smul_eq_iff, hB, hB1, h1, add_comm]
  refine congrArg (fun c => (projFrame _)⁻¹ * c * projFrame _) (crossClass_congr fun a ha ham => ?_)
  rw [← he a ha ham, ← edgeCoordinate_smul B]
  congr 1
  funext i
  fin_cases i <;> simp [sideQuad, mul_inv_rev, mul_smul, hB, hB', add_comm]

/-- **Recognition**: a polygon of flags with paired sides and the coordinates of `x` is a
translate of the developed polygon, and its pairings are conjugate to the developed ones. -/
theorem exists_smul_vertexFlag_eq (hm : 0 < m) {G : Fin (4 * r + 6) → Flag ℝ m}
    {h : Fin (4 * r + 6) → PGL(m, ℝ)}
    (hgen : ∀ t, IsGenericTriple fun k => faceFlags G (t, k))
    (hv : ∀ (t : CellFace r) (w : TripleIndex m),
      vertexCoordinate (fun k => faceFlags G (t, k)) w.1 = faceValue x t w)
    (h0 : ∀ j, h j • G j = G (j + ⟨2 * r + 3, by omega⟩ + 1))
    (h1 : ∀ j, h j • G (j + 1) = G (j + ⟨2 * r + 3, by omega⟩))
    (hd : ∀ (t : Fin (4 * r + 3)) a, 0 < a → a < m →
      edgeCoordinate (sideQuad G 1 (t.castSucc, 2)) a = sideValue x (t.castSucc, 2) a)
    (hs : ∀ j a, 0 < a → a < m →
      edgeCoordinate (sideQuad G (h j) (polygonSide j)) a = sideValue x (polygonSide j) a) :
    ∃ A : PGL(m, ℝ), (∀ j, A • vertexFlag x j = G j) ∧ ∀ j, A * vertexMove x j * A⁻¹ = h j := by
  choose B hB using fun t => exists_smul_eq_of_vertexCoordinate_eq
    (isGenericTriple_cellTriple x t) (hgen t) fun w => by
      rw [vertexCoordinate_cellTriple, hv]
  -- along the diagonals the charts differ by the development
  have hdev : ∀ t, B t = B 0 * (develop x t)⁻¹ := fun t => by
    induction t using Fin.induction with
    | zero => rw [develop_zero, inv_one, mul_one]
    | succ t ih =>
      have hm' : mateSide (r := r) (t.castSucc, 2) = (t.succ, 0) := mateSide_diagonal t
      have key := eq_cellCrossing x hm (G := G) (t.castSucc, 2) (B := B t.castSucc) (B' := B t.succ)
        (hB _) (by rw [hm']; exact hB _) (M := 1)
        (by rw [one_smul, hm']; exact (faceFlags_diagonal G t).1)
        (by rw [one_smul, hm']; exact (faceFlags_diagonal G t).2) (hd t)
      rw [mul_one] at key
      rw [develop_succ, mul_inv_rev, ← mul_assoc, ← ih, ← key]
      group
  refine ⟨B 0, fun j => ?_, fun j => ?_⟩
  · rw [← faceFlags_polygonSide G j, ← hB, vertexFlag, devFlag, ← mul_smul, ← hdev]
  · have key := eq_cellCrossing x hm (G := G) (polygonSide j) (hB _) (hB _) (M := h j)
      (by rw [mateSide_polygonSide, faceFlags_polygonSide, faceFlags_polygonSide_add_one]
          exact h0 j)
      (by rw [mateSide_polygonSide, faceFlags_polygonSide, faceFlags_polygonSide_add_one]
          exact h1 j) (hs j)
    rw [hdev (polygonSide j).1, hdev (mateSide (polygonSide j)).1] at key
    rw [vertexMove, sideMove, ← key]
    group

end GarsideBaxter.HigherTeichmuller
