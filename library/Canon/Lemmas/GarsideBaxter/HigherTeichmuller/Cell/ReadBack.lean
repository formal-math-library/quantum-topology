/-
Reading a positive representation of the cell gives the point back.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.AttractingFlag
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ReadCoordinates

/-!
# The coordinates of the representation of a point

If the homomorphism of a point of the cell is positive, its positive map sends the vertices of the
model polygon to the developed polygon: at two vertices by the attracting flags of the monodromies,
and at all others along the pairings.  So its coordinates are those of the point.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.map_vertex`: the polygon.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.readCoord_cellHom`,
  `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.twistCoord_cellHom`: the coordinates.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} {c : CellParam r m}

/-- The pairings, as elements that act on flags. -/
theorem cellHom_sidePairing_pgl (c : CellParam r m) (j : Fin (4 * r + 6)) :
    pglHom (cellHom c) (sidePairing j) = vertexMove c.1.1 j :=
  cellHom_sidePairing c j

/-- The image of the loop at the vertex opposite to `0`. -/
theorem cellHom_halfLoop (c : CellParam r m) :
    pglHom (cellHom c) (halfLoop r) = (cycleMove c.1.1 (halfTurn r))⁻¹ := by
  refine (map_list_prod (pglHom (cellHom c)) _).trans
    ((congrArg List.prod ?_).trans (prod_cellLetter (x := c.1.1) c.2).2)
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  show pglHom (cellHom c) (PresentedGroup.of i.succ)⁻¹ = _
  rw [map_inv]
  exact congrArg (·⁻¹) (cellHom_of c _)

/-- The image of the loop at `0`. -/
theorem cellHom_startLoop (c : CellParam r m) :
    pglHom (cellHom c) (startLoop r) = (cycleMove c.1.1 0)⁻¹ :=
  cellHom_prod c

/-- The inverse of a monodromy attracts at its vertex. -/
theorem isTriangularClass_monodromy_inv (hm : 0 < m) (hx : IsGapPoint c.1.1)
    (j : Fin (4 * r + 6)) :
    ∃ d : Fin m → ℝ, (StrictAnti fun i => |d i|) ∧
      IsTriangularClass (devFrame c.1.1 (polygonSide j) * (cycleMove c.1.1 j)⁻¹ *
        (devFrame c.1.1 (polygonSide j))⁻¹) d := by
  have h := (isTriangularClass_monodromy c.1.1 hm j).inv
  rw [show ∀ A B : PGL(m, ℝ), (A * B * A⁻¹)⁻¹ = A * B⁻¹ * A⁻¹ from fun A B => by group] at h
  refine ⟨_, fun i k hik => ?_, h⟩
  show |(cycleDiagonal c.1.1 _ k)⁻¹| < |(cycleDiagonal c.1.1 _ i)⁻¹|
  rw [abs_inv, abs_inv, abs_of_pos (cycleDiagonal_pos _ _ i), abs_of_pos (cycleDiagonal_pos _ _ k)]
  exact inv_strictAnti₀ (cycleDiagonal_pos _ _ i)
    (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos) hik)

namespace IsPositiveMapOf

variable {M : PolygonModel r} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
  (h : IsPositiveMapOf M.hol (cellHom c) Ψ) (hm : 0 < m) {C : Set SL(2, ℝ)} (hC : IsCompact C)
  (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
    (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
  (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1)
include h hm hC hcov htf

/-- A vertex whose loop is the inverse of its monodromy. -/
theorem map_vertex_of_loop {j : Fin (4 * r + 6)} {γ : CellGroup r}
    {b : ℙ ℝ (Fin 2 → ℝ)} (ha : IsAttracting M.hol γ (M.vertex j))
    (hb : IsAttracting M.hol γ⁻¹ b) (hγ : pglHom (cellHom c) γ = (cycleMove c.1.1 j)⁻¹) :
    Ψ (M.vertex j) = vertexFlag c.1.1 j := by
  obtain ⟨P, -, d, hP, -, -, hd, -, hanti⟩ := h.exists_axisClass hC hcov htf ha hb
  obtain ⟨e, he, he'⟩ := isTriangularClass_monodromy_inv hm c.1.2 j
  rw [hγ] at hd
  exact eq_of_isTriangularClass_of_smul_eq hd he' hanti he hP (devFrame_polygonSide_smul _ hm _)

/-- **The polygon of the positive map is the developed polygon.** -/
theorem map_vertex (j : Fin (4 * r + 6)) : Ψ (M.vertex j) = vertexFlag c.1.1 j := by
  have hstep : ∀ k, Ψ (M.vertex k) = vertexFlag c.1.1 k →
      Ψ (M.vertex (k + vertexStep r)) = vertexFlag c.1.1 (k + vertexStep r) := fun k hk => by
    have h2 := (h.pairing_smul k).1
    rw [hk, cellHom_sidePairing_pgl, (vertexMove_smul c.1.1 hm k).1] at h2
    rw [show k + halfTurn r + 1 = k + vertexStep r from add_vertexStep k, add_vertexStep] at h2
    exact h2.symm
  have hiter : ∀ a, Ψ (M.vertex a) = vertexFlag c.1.1 a → ∀ i : ℕ,
      Ψ (M.vertex (a + i • vertexStep r)) = vertexFlag c.1.1 (a + i • vertexStep r) :=
    fun a ha i => by
    induction i with
    | zero => simpa using ha
    | succ i ih => rw [succ_nsmul, ← add_assoc]; exact hstep _ ih
  by_cases hj : (j : ℕ) % 2 = 0
  · have h0 := hiter 0 (map_vertex_of_loop h hm hC hcov htf M.attracting_start.1
      M.attracting_start.2 (cellHom_prod c)) (cyclePlace j)
    rwa [zero_add, cyclePlace_nsmul hj] at h0
  · have h1 := hiter _ (map_vertex_of_loop h hm hC hcov htf M.attracting_half.1
      M.attracting_half.2 (cellHom_halfLoop c)) (cyclePlace (j + halfTurn r))
    rwa [cyclePlace_nsmul (add_halfTurn_even hj), add_comm (halfTurn r), add_assoc,
      halfTurn_add_halfTurn, add_zero] at h1

/-- **Reading gives the point of the cell back.** -/
theorem readCoord_cellHom : readCoord (Ψ ∘ M.vertex) (pglHom (cellHom c)) = c.1.1 := by
  rw [readCoord, show Ψ ∘ M.vertex = vertexFlag c.1.1 from
      funext fun j => h.map_vertex hm hC hcov htf j,
    funext (cellHom_sidePairing_pgl c)]
  exact polygonCoord_vertexFlag _ hm

/-- **Reading gives the twist back.** -/
theorem twistCoord_cellHom : twistCoord (Ψ ∘ M.vertex) (pglHom (cellHom c)) = c.2 := by
  funext k
  rw [twistCoord, twistElement, show Ψ ∘ M.vertex = vertexFlag c.1.1 from
      funext fun j => h.map_vertex hm hC hcov htf j,
    ← devFrame_polygonSide_zero _ hm, ← devFrame_polygonSide_halfTurn _ hm, cellHom_halfLoop,
    cellHom_startLoop, inv_inv, inv_inv,
    show pglHom (cellHom c) (PresentedGroup.of 0) = cellTwist c.1.1 c.2 from cellHom_of c 0]
  rw [cellTwist, antiRatio_twistClass _ _ _ _ (fun a _ _ => (twistValue_pos _ a).ne')
    (Nat.succ_pos _) (by have := k.isLt; omega), twistValue_succ, Real.log_exp]

end IsPositiveMapOf

end GarsideBaxter.HigherTeichmuller
