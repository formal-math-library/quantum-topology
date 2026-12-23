/-
The coordinates of a polygon of flags with pairings.
-/
import Canon.Lemmas.FockGoncharov.Transition.EdgeFraction
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Recognition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reading the coordinates of a polygon

A polygon of flags with pairings of its opposite sides gives a point of the coordinate space: the
logarithms of its vertex functions and of its edge functions, one for each edge.  Reading a
developed polygon gives the point back, and a polygon with positive values is, up to one element
of `PGL_m(ℝ)`, the developed polygon of its coordinates.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.sideJump`: the element of a side.
* `GarsideBaxter.HigherTeichmuller.edgeCoordinate_sideQuad_mateSide`: a side read from its mate.
* `GarsideBaxter.HigherTeichmuller.polygonCoord`: the coordinates, with
  `GarsideBaxter.HigherTeichmuller.polygonCoord_vertexFlag` and
  `GarsideBaxter.HigherTeichmuller.exists_smul_vertexFlag_polygonCoord`.
-/

open FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The element that carries a side to its mate: nothing on a diagonal, else a pairing. -/
def sideJump (h : Fin (4 * r + 6) → PGL(m, ℝ)) (q : CellFace r × Fin 3) : PGL(m, ℝ) :=
  match sideEdge q with
  | (.inl _, _) => 1
  | (.inr j, false) => h ⟨j, by omega⟩
  | (.inr j, true) => h ⟨j + (2 * r + 3), by omega⟩

/-- The two sides of a glued pair, as sides of the polygon. -/
theorem edgeSide_inr (j : Fin (2 * r + 3)) :
    edgeSide (.inr j, false) = polygonSide (⟨j, by omega⟩ : Fin (4 * r + 6)) ∧
      edgeSide (.inr j, true) = polygonSide (⟨j + (2 * r + 3), by omega⟩ : Fin (4 * r + 6)) := by
  have := j.isLt
  refine ⟨?_, ?_⟩
  · rw [polygonSide, dif_pos (show (j : ℕ) < 2 * r + 3 from this)]
  · rw [polygonSide, dif_neg (show ¬ (j : ℕ) + (2 * r + 3) < 2 * r + 3 by omega)]
    simp only [Nat.add_sub_cancel]

/-- The element of a side of the polygon is its pairing. -/
theorem sideJump_polygonSide (h : Fin (4 * r + 6) → PGL(m, ℝ)) (j : Fin (4 * r + 6)) :
    sideJump h (polygonSide j) = h j := by
  have := j.isLt
  by_cases hj : (j : ℕ) < 2 * r + 3
  · rw [polygonSide, dif_pos hj]
    simp only [sideJump, sideEdge_edgeSide]
  · rw [polygonSide, dif_neg hj]
    simp only [sideJump, sideEdge_edgeSide]
    exact congrArg h (Fin.ext (Nat.sub_add_cancel (not_lt.1 hj)))

/-- The element of a diagonal is the identity. -/
theorem sideJump_diagonal (h : Fin (4 * r + 6) → PGL(m, ℝ)) (t : Fin (4 * r + 3)) :
    sideJump h (t.castSucc, 2) = 1 := by
  rw [show ((t.castSucc, 2) : CellFace r × Fin 3) = edgeSide (.inl t, true) from rfl]
  simp only [sideJump, sideEdge_edgeSide]

/-- The element of the other side is the inverse. -/
theorem sideJump_mateSide {h : Fin (4 * r + 6) → PGL(m, ℝ)}
    (hinv : ∀ j, h (j + ⟨2 * r + 3, by omega⟩) = (h j)⁻¹) (q : CellFace r × Fin 3) :
    sideJump h (mateSide q) = (sideJump h q)⁻¹ := by
  obtain ⟨p, rfl⟩ := (sideEquiv r).symm.surjective q
  simp only [sideEquiv, Equiv.coe_fn_symm_mk, sideJump, sideEdge_mateSide, sideEdge_edgeSide]
  rcases p with ⟨d | j, _ | _⟩ <;> simp only [Bool.not_false, Bool.not_true]
  · rw [inv_one]
  · rw [inv_one]
  all_goals
    have := j.isLt
    have e : (⟨j + (2 * r + 3), by omega⟩ : Fin (4 * r + 6)) =
        ⟨j, by omega⟩ + ⟨2 * r + 3, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add, Nat.mod_eq_of_lt (by simp only; omega)])
    rw [e, hinv]
  rw [inv_inv]

/-- The elements of the sides of a developed polygon. -/
theorem sideJump_vertexMove (x : CellCoord r m) (q : CellFace r × Fin 3) :
    sideJump (vertexMove x) q = sideMove x q := by
  obtain ⟨p, rfl⟩ := (sideEquiv r).symm.surjective q
  simp only [sideEquiv, Equiv.coe_fn_symm_mk, sideJump, sideEdge_edgeSide]
  rcases p with ⟨d | j, _ | _⟩ <;> simp only [vertexMove]
  · have e : mateSide (r := r) (d.castSucc, 2) = edgeSide (.inl d, false) := mateSide_diagonal d
    rw [← e, sideMove_mateSide, sideMove_diagonal, inv_one]
  · exact (sideMove_diagonal x d).symm
  · rw [(edgeSide_inr j).1]
  · rw [(edgeSide_inr j).2]

/-- **A side read from its mate**: the edge functions are reversed. -/
theorem edgeCoordinate_sideQuad_mateSide (G : Fin (4 * r + 6) → Flag ℝ m) {M : PGL(m, ℝ)}
    (q : CellFace r × Fin 3)
    (h0 : M • faceFlags G q = faceFlags G ((mateSide q).1, (mateSide q).2 + 1))
    (h1 : M • faceFlags G (q.1, q.2 + 1) = faceFlags G (mateSide q)) {a : ℕ} (ha : 0 < a)
    (ham : a < m) :
    edgeCoordinate (sideQuad G M⁻¹ (mateSide q)) a = edgeCoordinate (sideQuad G M q) (m - a) := by
  rw [← edgeCoordinate_smul M⁻¹ (sideQuad G M⁻¹ (mateSide q))]
  conv_lhs => rw [← Nat.sub_sub_self ham.le]
  have e : (fun i => M⁻¹ • sideQuad G M⁻¹ (mateSide q) i) = ![faceFlags G (q.1, q.2 + 1),
      faceFlags G (q.1, q.2 + 2), faceFlags G q,
      M⁻¹ • faceFlags G ((mateSide q).1, (mateSide q).2 + 2)] := by
    funext i
    fin_cases i <;> simp [sideQuad, mateSide_mateSide, ← h0, ← h1]
  rw [e]
  exact edgeCoordinate_exchange _ _ _ _ (by omega) (by omega)

/-- **The coordinates of a polygon with pairings.** -/
def polygonCoord (G : Fin (4 * r + 6) → Flag ℝ m) (h : Fin (4 * r + 6) → PGL(m, ℝ)) :
    CellCoord r m :=
  Sum.elim (fun i => Real.log (vertexCoordinate (fun k => faceFlags G (i.1, k)) i.2.1))
    fun i => Real.log (edgeCoordinate (sideQuad G (sideJump h (edgeSide (i.1, false)))
      (edgeSide (i.1, false))) ((i.2 : ℕ) + 1))

/-- **Developing loses nothing.** -/
theorem polygonCoord_vertexFlag (x : CellCoord r m) (hm : 0 < m) :
    polygonCoord (vertexFlag x) (vertexMove x) = x := by
  funext i
  rcases i with ⟨t, w⟩ | ⟨e, k⟩
  · simp only [polygonCoord, Sum.elim_inl, vertexCoordinate_faceFlags_vertexFlag x hm, faceValue,
      Real.log_exp]
  · have hk := k.isLt
    simp only [polygonCoord, Sum.elim_inr, sideJump_vertexMove]
    rw [edgeCoordinate_sideQuad_vertexFlag x hm _ (Nat.succ_pos _) (by omega), sideValue,
      Real.log_exp, sideLog, dif_pos ⟨Nat.succ_pos _, by omega⟩, LinearMap.proj_apply,
      sideEdge_edgeSide]
    rfl

/-- **A polygon with positive values is the developed polygon of its coordinates**, up to one
element of `PGL_m(ℝ)`. -/
theorem exists_smul_vertexFlag_polygonCoord (hm : 0 < m) {G : Fin (4 * r + 6) → Flag ℝ m}
    {h : Fin (4 * r + 6) → PGL(m, ℝ)}
    (hgen : ∀ t, IsGenericTriple fun k => faceFlags G (t, k))
    (hv : ∀ (t : CellFace r) (w : TripleIndex m),
      0 < vertexCoordinate (fun k => faceFlags G (t, k)) w.1)
    (hinv : ∀ j, h (j + ⟨2 * r + 3, by omega⟩) = (h j)⁻¹)
    (h0 : ∀ j, h j • G j = G (j + ⟨2 * r + 3, by omega⟩ + 1))
    (h1 : ∀ j, h j • G (j + 1) = G (j + ⟨2 * r + 3, by omega⟩))
    (he : ∀ (q : CellFace r × Fin 3) (a : ℕ), 0 < a → a < m →
      0 < edgeCoordinate (sideQuad G (sideJump h q) q) a) :
    ∃ A : PGL(m, ℝ), (∀ j, A • vertexFlag (polygonCoord G h) j = G j) ∧
      ∀ j, A * vertexMove (polygonCoord G h) j * A⁻¹ = h j := by
  have hface : ∀ t w, vertexCoordinate (fun k => faceFlags G (t, k)) w.1 =
      faceValue (polygonCoord G h) t w := fun t w => by
    rw [faceValue, polygonCoord, Sum.elim_inl, Real.exp_log (hv t w)]
  have hends : ∀ q : CellFace r × Fin 3,
      sideJump h q • faceFlags G q = faceFlags G ((mateSide q).1, (mateSide q).2 + 1) ∧
        sideJump h q • faceFlags G (q.1, q.2 + 1) = faceFlags G (mateSide q) := by
    intro q
    obtain ⟨p, rfl⟩ := (sideEquiv r).symm.surjective q
    simp only [sideEquiv, Equiv.coe_fn_symm_mk]
    have hpoly : ∀ j, sideJump h (polygonSide j) • faceFlags G (polygonSide j) =
          faceFlags G ((mateSide (polygonSide j)).1, (mateSide (polygonSide j)).2 + 1) ∧
        sideJump h (polygonSide j) • faceFlags G ((polygonSide j).1, (polygonSide j).2 + 1) =
          faceFlags G (mateSide (polygonSide j)) := fun j => by
      rw [sideJump_polygonSide, mateSide_polygonSide, faceFlags_polygonSide,
        faceFlags_polygonSide_add_one, faceFlags_polygonSide, faceFlags_polygonSide_add_one]
      exact ⟨h0 j, h1 j⟩
    have hdiag : ∀ d : Fin (4 * r + 3),
        sideJump h (d.castSucc, 2) = 1 ∧ mateSide (r := r) (d.castSucc, 2) = (d.succ, 0) :=
      fun d => ⟨sideJump_diagonal h d, mateSide_diagonal d⟩
    rcases p with ⟨d | j, _ | _⟩
    · have e : edgeSide (r := r) (.inl d, false) = mateSide (d.castSucc, 2) :=
        (hdiag d).2.symm
      rw [e, sideJump_mateSide hinv, (hdiag d).1, mateSide_mateSide, (hdiag d).2, inv_one,
        one_smul, one_smul]
      exact ⟨(faceFlags_diagonal G d).2.symm, (faceFlags_diagonal G d).1.symm⟩
    · rw [show edgeSide (r := r) (.inl d, true) = (d.castSucc, 2) from rfl, (hdiag d).1,
        (hdiag d).2, one_smul, one_smul]
      exact faceFlags_diagonal G d
    · rw [(edgeSide_inr j).1]
      exact hpoly _
    · rw [(edgeSide_inr j).2]
      exact hpoly _
  have hside : ∀ (q : CellFace r × Fin 3) (a : ℕ), 0 < a → a < m →
      edgeCoordinate (sideQuad G (sideJump h q) q) a = sideValue (polygonCoord G h) q a := by
    have base : ∀ e a, 0 < a → a < m →
        edgeCoordinate (sideQuad G (sideJump h (edgeSide (e, false))) (edgeSide (e, false))) a =
          sideValue (polygonCoord G h) (edgeSide (e, false)) a := fun e a ha ham => by
      rw [sideValue, sideLog, dif_pos ⟨ha, ham⟩, LinearMap.proj_apply, polygonCoord,
        Sum.elim_inr]
      simp only [sideEdge_edgeSide, Bool.false_eq_true, if_false]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a), Real.exp_log (he _ a ha ham)]
    intro q a ha ham
    obtain ⟨⟨e, b⟩, rfl⟩ := (sideEquiv r).symm.surjective q
    simp only [sideEquiv, Equiv.coe_fn_symm_mk]
    cases b
    · exact base e a ha ham
    have hmate : edgeSide (e, true) = mateSide (edgeSide (e, false)) := by
      rw [mateSide, sideEdge_edgeSide]
      rfl
    rw [hmate, sideJump_mateSide hinv,
      edgeCoordinate_sideQuad_mateSide G _ (hends _).1 (hends _).2 ha ham,
      base e _ (by omega) (by omega), sideValue_mateSide]
  exact exists_smul_vertexFlag_eq (polygonCoord G h) hm hgen hface h0 h1
    (fun t a ha ham => by rw [← sideJump_diagonal h t]; exact hside _ a ha ham)
    (fun j a ha ham => by rw [← sideJump_polygonSide h j]; exact hside _ a ha ham)

end GarsideBaxter.HigherTeichmuller
