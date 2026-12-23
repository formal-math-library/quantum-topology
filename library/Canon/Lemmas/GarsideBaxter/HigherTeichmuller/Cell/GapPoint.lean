/-
The coordinates of a positive representation form a gap point.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ReadCoordinates

/-!
# The coordinates of a positive representation are a gap point

Read in the developed polygon of the coordinates of a positive representation, the images of the
two loops are the monodromies.  Their eigenvalues at the attracting flags decrease and the first
letter conjugates one to the inverse of the other, so the gaps are positive and glued.

## Main statements

* `GarsideBaxter.HigherTeichmuller.conj_loops`: the loops in the polygon, in the coordinates.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.isGapPoint_readCoord`: the gap point.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The `i`-th vertex of the cycle has place `i`. -/
theorem cyclePlace_nsmul_vertexStep (i : Fin (2 * r + 3)) :
    cyclePlace ((i : ℕ) • vertexStep r) = i := by
  refine Fin.ext ?_
  show (((i : ℕ) • vertexStep r : Fin (4 * r + 6)) : ℕ) % (2 * r + 3) = i
  rw [val_nsmul_vertexStep, Nat.mod_mod_of_dvd _ ⟨2, by ring⟩,
    show (i : ℕ) * (2 * r + 4) = i * (2 * r + 3) + i from rfl, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt i.isLt]

/-- The pairings on the cycle are the inverses of the letters. -/
theorem sidePairing_nsmul_vertexStep (i : Fin (2 * r + 3)) :
    sidePairing ((i : ℕ) • vertexStep r) = (PresentedGroup.of i.succ)⁻¹ := by
  unfold sidePairing
  rw [if_pos ?_, cyclePlace_nsmul_vertexStep]
  rw [val_nsmul_vertexStep, Nat.mod_mod_of_dvd _ ⟨2 * r + 3, by ring⟩,
    show (i : ℕ) * (2 * r + 4) = 2 * (i * (r + 2)) by ring, Nat.mul_mod_right]

variable {x : CellCoord r m} {ρ : CellGroup r →* PGL(m, ℝ)} {A : PGL(m, ℝ)}

/-- A representation that is conjugate to the pairings on all sides is conjugate on the letters. -/
theorem conj_of_succ (hA : ∀ j, A * vertexMove x j * A⁻¹ = ρ (sidePairing j))
    (i : Fin (2 * r + 3)) :
    A⁻¹ * ρ (PresentedGroup.of i.succ) * A = (vertexMove x ((i : ℕ) • vertexStep r))⁻¹ := by
  have h := hA ((i : ℕ) • vertexStep r)
  rw [sidePairing_nsmul_vertexStep, map_inv] at h
  rw [← inv_inv (ρ (PresentedGroup.of i.succ)), ← h]
  group

/-- **The loops in the developed polygon.** -/
theorem conj_loops (hA : ∀ j, A * vertexMove x j * A⁻¹ = ρ (sidePairing j)) :
    A⁻¹ * ρ (startLoop r) * A = (cycleMove x 0)⁻¹ ∧
      A⁻¹ * ρ (halfLoop r) * A = (cycleMove x (halfTurn r))⁻¹ := by
  obtain ⟨h1, h2⟩ := prod_cellLetter (x := x) (0 : Fin (m - 1) → ℝ)
  have e : ∀ L : CellGroup r, A⁻¹ * ρ L * A =
      ((MulAut.conj A⁻¹).toMonoidHom.comp ρ) L := fun L => by simp
  rw [← h1, ← h2, e, e, startLoop, halfLoop, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  refine ⟨congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)),
    congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))⟩
  · rw [Function.comp_apply, ← e, cellLetter_succ, conj_of_succ hA]
  · rw [Function.comp_apply, ← e, cellLetter_succ, ← conj_of_succ hA, map_inv]
    group

variable {M : PolygonModel r} {σ : CellGroup r →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- **The coordinates of a positive representation are a gap point.** -/
theorem IsPositiveMapOf.isGapPoint_readCoord (h : IsPositiveMapOf M.hol σ Ψ) (hm : 0 < m)
    {C : Set SL(2, ℝ)} (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
      (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
    (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1) :
    IsGapPoint (readCoord (Ψ ∘ M.vertex) (pglHom σ)) := by
  obtain ⟨A, hG, hA⟩ := h.exists_smul_vertexFlag hm
  set x : CellCoord r m := readCoord (Ψ ∘ M.vertex) (pglHom σ)
  change ∀ j, A • vertexFlag x j = _ at hG
  change ∀ j, A * vertexMove x j * A⁻¹ = _ at hA
  obtain ⟨e0, eN⟩ := conj_loops hA
  obtain ⟨P, R, d, hPa, -, hRb, hP, hR, hd⟩ :=
    h.exists_axisClass hC hcov htf M.attracting_start.1 M.attracting_start.2
  set a := pglHom σ (startLoop r)
  replace hP : IsTriangularClass (P * a * P⁻¹) d := hP
  replace hR : IsTriangularClass (R * a * R⁻¹) fun i => d i.rev := hR
  set B := pglHom σ (PresentedGroup.of 0)
  -- the diagonal at the vertex `0`
  obtain ⟨c, hc, hc0⟩ := exists_eq_mul_of_frames (P := P * A) (X := cycleMove x 0)
    (F := vertexFlag x 0) (d := fun i => (d i)⁻¹)
    (by
      have e : P * A * cycleMove x 0 * (P * A)⁻¹ = (P * a * P⁻¹)⁻¹ := by
        rw [← inv_inv (cycleMove x 0), ← e0]
        group
      rw [e]
      exact hP.inv)
    (by rw [mul_smul, hG]; exact hPa) (isTriangularClass_monodromy x hm 0)
    (devFrame_polygonSide_smul x hm 0)
  -- the diagonal at the opposite vertex
  set T := A⁻¹ * B * A with hT
  have eX : cycleMove x (halfTurn r) = T * (cycleMove x 0)⁻¹ * T⁻¹ := by
    have e := congrArg (pglHom σ) (loop_relation r)
    rw [map_mul, map_mul, map_inv, map_inv] at e
    change B * a * B⁻¹ = _ at e
    rw [← e0, ← inv_inv (cycleMove x (halfTurn r)), ← eN,
      ← inv_inv (pglHom σ (halfLoop r)), ← e, hT]
    group
  have hBu : B • Ψ M.endStart = Ψ (M.vertex (halfTurn r)) := by
    rw [← h.map_smul _ ⟨_, M.attracting_start.2.ne_one, M.attracting_start.2⟩, M.twist.2.1]
  obtain ⟨c', hc', hc1⟩ := exists_eq_mul_of_frames (P := R * A * T⁻¹)
    (X := cycleMove x (halfTurn r)) (F := vertexFlag x (halfTurn r)) (d := fun i => d i.rev)
    (by
      have e : R * A * T⁻¹ * cycleMove x (halfTurn r) * (R * A * T⁻¹)⁻¹ = R * a * R⁻¹ := by
        rw [eX, ← e0]
        group
      rw [e]
      exact hR)
    (by
      rw [hT, show R * A * (A⁻¹ * B * A)⁻¹ = R * B⁻¹ * A by group, mul_smul, hG, mul_smul, ← hBu,
        inv_smul_smul]
      exact hRb)
    (isTriangularClass_monodromy x hm (halfTurn r)) (devFrame_polygonSide_smul x hm _)
  have h1 : (halfTurn r : ℕ) % 2 = 1 := by simp [halfTurn, Nat.add_mod]
  rw [h1] at hc1
  simp only [Fin.val_zero, Nat.zero_mod] at hc0
  have hdne : ∀ i, d i ≠ 0 := fun i h0 => by
    have := hc0 i
    rw [h0, _root_.inv_zero, mul_zero] at this
    exact (cycleDiagonal_pos x 0 i).ne' this
  -- gaps
  intro k
  set i : Fin m := ⟨(k : ℕ), by omega⟩
  set j : Fin m := ⟨(k : ℕ) + 1, by omega⟩
  have hij : i < j := Fin.lt_def.2 (Nat.lt_succ_self _)
  have g0 : cycleDiagonal x 0 j = Real.exp (gapForm 0 k x) * cycleDiagonal x 0 i :=
    logDiagonal_gap x 0 k
  constructor
  · have g1 := logDiagonal_gap x 1 k.rev
    rw [show (⟨(k.rev : ℕ) + 1, by omega⟩ : Fin m) = i.rev from
        Fin.ext (by simp only [Fin.val_rev, i]; omega),
      show (⟨(k.rev : ℕ), by omega⟩ : Fin m) = j.rev from
        Fin.ext (by simp only [Fin.val_rev, j]; omega)] at g1
    change cycleDiagonal x 1 i.rev = Real.exp (gapForm 1 k.rev x) * cycleDiagonal x 1 j.rev at g1
    rw [hc1, hc1, Fin.rev_rev, Fin.rev_rev] at g1
    rw [hc0, hc0] at g0
    refine Real.exp_injective (mul_right_cancel₀ (mul_ne_zero hc (inv_ne_zero (hdne i))) ?_)
    rw [← g0]
    have hdi := hdne i
    have hdj := hdne j
    field_simp
    exact mul_left_cancel₀ (mul_ne_zero hc' hc) (by linear_combination c * g1)
  · have hpos := cycleDiagonal_pos x 0 i
    have hlt : cycleDiagonal x 0 i < cycleDiagonal x 0 j := by
      rw [← abs_of_pos hpos, ← abs_of_pos (cycleDiagonal_pos x 0 j), hc0, hc0, abs_mul, abs_mul,
        abs_inv, abs_inv]
      exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (abs_pos.2 (hdne j)) (hd hij))
        (abs_pos.2 hc)
    rw [g0] at hlt
    exact Real.one_lt_exp_iff.1 ((lt_mul_iff_one_lt_left hpos).1 hlt)

end GarsideBaxter.HigherTeichmuller
