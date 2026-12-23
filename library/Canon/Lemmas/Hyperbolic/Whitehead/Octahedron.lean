/-
The octahedron of the group of the Whitehead link: every orbit meets it, and points of one orbit
are identified by the face pairings.
-/
import Canon.Lemmas.Hyperbolic.Whitehead.Reach

/-!
# From the pyramid to the octahedron of the group of the Whitehead link

The pyramid of `Canon/Lemmas/Hyperbolic/Whitehead/Pyramid.lean` is a Ford domain of the even
matrices of the Picard group, and the matrices of the Whitehead link have index four among them,
with the four matrices `sheet` as coset representatives.  This file transfers the two properties
of the pyramid to the octahedron, the union of the pyramid and its image under the half-turn
`baseTurn`, and to the group of the Whitehead link.

* `Hyperbolic.Whitehead.sheet_smul_mem_octahedron`: the four sheets map the pyramid into the
  octahedron.
* `Hyperbolic.Whitehead.exists_eqvGen_glue_sheet_smul`: an even matrix `M` that moves a point `x`
  of the pyramid into the pyramid lifts, on every sheet `i`, to a chain of face pairings from the
  point of `x` on the sheet `i` to the point of `M x` on a sheet `j`, the matrix
  `sheet j * M * (sheet i)⁻¹` being a Whitehead matrix up to sign.
* `Hyperbolic.Whitehead.exists_mem_matGroup_smul_mem_octahedron`: every orbit of the Whitehead
  matrices meets the octahedron.
* `Hyperbolic.Whitehead.eqvGen_glue_of_smul_eq`: two points of the octahedron in one orbit of the
  Whitehead matrices are identified by the face pairings.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Whitehead

open UpperHalfSpace Picard

/-! ### The sheets and the octahedron -/

/-- The half-turn `baseTurn` acts on the upper half-space as an involution. -/
theorem baseTurn_smul_baseTurn_smul (x : UpperHalfSpace) :
    toSL baseTurn • toSL baseTurn • x = x := by
  rw [← mul_smul, ← map_mul, baseTurn_mul_self, toSL_neg_smul, map_one, one_smul]

/-- The four sheets map the pyramid into the octahedron. -/
theorem sheet_smul_mem_octahedron (j : Fin 4) {x : UpperHalfSpace} (hx : x ∈ pyramid) :
    toSL (sheet j) • x ∈ octahedron := by
  fin_cases j
  · refine Or.inl ?_
    show toSL 1 • x ∈ pyramid
    rw [map_one, one_smul]
    exact hx
  · refine Or.inr ?_
    show toSL baseTurn • toSL baseTurn • x ∈ pyramid
    rw [baseTurn_smul_baseTurn_smul]
    exact hx
  · exact Or.inl (axisTurn_smul_mem_pyramid hx)
  · refine Or.inr ?_
    show toSL baseTurn • toSL (baseTurn * axisTurn) • x ∈ pyramid
    rw [map_mul, mul_smul, baseTurn_smul_baseTurn_smul]
    exact axisTurn_smul_mem_pyramid hx

/-- A point of the octahedron is the image of a point of the pyramid under a sheet. -/
theorem exists_sheet_smul_eq_of_mem_octahedron {a : UpperHalfSpace} (ha : a ∈ octahedron) :
    ∃ (i : Fin 4) (x : UpperHalfSpace), x ∈ pyramid ∧ toSL (sheet i) • x = a := by
  rcases ha with ha | ha
  · refine ⟨0, a, ha, ?_⟩
    show toSL 1 • a = a
    rw [map_one, one_smul]
  · exact ⟨1, toSL baseTurn • a, ha, baseTurn_smul_baseTurn_smul a⟩

/-- A translation matrix is even. -/
theorem isEven_transl (m : GaussianInt) : IsEven (transl m) :=
  ⟨0, rfl⟩

/-! ### Lifting a path of the pyramid to the sheets -/

/-- An even matrix `M` that moves a point `x` of the pyramid into the pyramid lifts to the
sheets: for every sheet `i` there is a sheet `j` such that the face pairings identify the point
of `x` on the sheet `i` with the point of `M x` on the sheet `j`, and `sheet j * M * (sheet i)⁻¹`
satisfies the congruences of the Whitehead matrices. -/
theorem exists_eqvGen_glue_sheet_smul {M : SpecialLinearGroup (Fin 2) GaussianInt}
    (hM : IsEven M) {x : UpperHalfSpace} (hx : x ∈ pyramid) (h : toSL M • x ∈ pyramid)
    (i : Fin 4) :
    ∃ j : Fin 4, Relation.EqvGen Glue (toSL (sheet i) • x) (toSL (sheet j) • toSL M • x) ∧
      Cong (sheet j * M * (sheet i)⁻¹) := by
  refine reach_of_smul_mem (fun x M => ∀ i : Fin 4, ∃ j : Fin 4,
    Relation.EqvGen Glue (toSL (sheet i) • x) (toSL (sheet j) • toSL M • x) ∧
      Cong (sheet j * M * (sheet i)⁻¹)) ?_ ?_ ?_ ?_ hM hx h i
  · intro x i
    refine ⟨i, ?_, ?_⟩
    · rw [map_one, one_smul]
      exact Relation.EqvGen.refl _
    · rw [mul_one, mul_inv_cancel]
      decide
  · intro x M hP i
    obtain ⟨j, h1, h2⟩ := hP i
    refine ⟨j, ?_, ?_⟩
    · rw [toSL_neg_smul]
      exact h1
    · rw [mul_neg, neg_mul, cong_neg]
      exact h2
  · intro x M N hPM hPN i
    obtain ⟨j, h1, h2⟩ := hPM i
    obtain ⟨j', h3, h4⟩ := hPN j
    refine ⟨j', ?_, ?_⟩
    · rw [map_mul, mul_smul]
      exact Relation.EqvGen.trans _ _ _ h1 h3
    · have e : sheet j' * (N * M) * (sheet i)⁻¹ =
          sheet j' * N * (sheet j)⁻¹ * (sheet j * M * (sheet i)⁻¹) := by group
      rw [e]
      exact h4.mul h2
  · intro k
    have hk : (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) ∨ (k = 4 ∨ k = 5) := by
      revert k
      decide
    intro x hx hkx i
    rcases hk with hk | hk
    · obtain ⟨j', l, hl⟩ := exists_sheet_mul_transl i k hk
      have ha : toSL (sheet i) • x ∈ octahedron := sheet_smul_mem_octahedron i hx
      have hb : toSL (sheet j') • toSL (move k) • x ∈ octahedron :=
        sheet_smul_mem_octahedron j' hkx
      have hb' : toSL (sheet j') • toSL (move k) • x = toSL (sheet j' * move k) • x := by
        rw [map_mul, mul_smul]
      refine ⟨j', ?_, ?_⟩
      · rcases hl with hl | hl | hl | hl
        · refine Relation.EqvGen.rel _ _ ⟨ha, hb, l, ?_⟩
          rw [hb', hl, map_mul, mul_smul]
        · refine Relation.EqvGen.rel _ _ ⟨ha, hb, l, ?_⟩
          rw [hb', hl, toSL_neg_smul, map_mul, mul_smul]
        · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hb, ha, l, ?_⟩)
          rw [hb', ← mul_smul, ← map_mul, hl]
        · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hb, ha, l, ?_⟩)
          rw [hb', ← mul_smul, ← map_mul, hl, toSL_neg_smul]
      · rcases hl with hl | hl | hl | hl
        · rw [hl, mul_inv_cancel_right]
          exact cong_pairing l
        · rw [hl, neg_mul, mul_inv_cancel_right, cong_neg]
          exact cong_pairing l
        · rw [eq_inv_mul_of_mul_eq hl, mul_inv_cancel_right]
          exact (cong_pairing l).inv
        · rw [eq_inv_mul_of_mul_eq hl, mul_neg, neg_mul, mul_inv_cancel_right, cong_neg]
          exact (cong_pairing l).inv
    · obtain ⟨j', hj'⟩ := exists_sheet_mul_turn i k hk
      refine ⟨j', ?_, ?_⟩
      · rw [← mul_smul, ← map_mul]
        rcases hj' with hj' | hj'
        · rw [hj']
          exact Relation.EqvGen.refl _
        · rw [hj', toSL_neg_smul]
          exact Relation.EqvGen.refl _
      · rcases hj' with hj' | hj'
        · rw [hj', mul_inv_cancel]
          decide
        · rw [hj', neg_mul, mul_inv_cancel, cong_neg]
          decide

/-! ### The two properties of the octahedron -/

/-- (LIFT-2) Two points of the octahedron in one orbit are identified by the face pairings. -/
theorem eqvGen_glue_of_smul_eq {W : SpecialLinearGroup (Fin 2) GaussianInt} (hW : W ∈ matGroup)
    {a b : UpperHalfSpace} (ha : a ∈ octahedron) (hb : b ∈ octahedron) (h : toSL W • a = b) :
    Relation.EqvGen Glue a b := by
  obtain ⟨i, x, hx, rfl⟩ := exists_sheet_smul_eq_of_mem_octahedron ha
  obtain ⟨i', y, hy, rfl⟩ := exists_sheet_smul_eq_of_mem_octahedron hb
  have hWc : Cong W := cong_of_mem_matGroup hW
  have hMe : IsEven ((sheet i')⁻¹ * W * sheet i) :=
    ((isEven_sheet i').inv.mul (isEven_of_cong hWc)).mul (isEven_sheet i)
  have hMx : toSL ((sheet i')⁻¹ * W * sheet i) • x = y := by
    rw [map_mul, map_mul, mul_smul, mul_smul, h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
      one_smul]
  obtain ⟨j, h1, h2⟩ := exists_eqvGen_glue_sheet_smul hMe hx (hMx ▸ hy) i
  rw [hMx] at h1
  have e : sheet j * (sheet i')⁻¹ = sheet j * ((sheet i')⁻¹ * W * sheet i) * (sheet i)⁻¹ * W⁻¹ := by
    group
  have hj : j = i' := eq_of_cong_sheet_mul_inv (e ▸ h2.mul hWc.inv)
  rw [hj] at h1
  exact h1

/-- Among the even matrices of the Picard group there is one that minimises the denominator at a
given point: its image of the point has the greatest height. -/
theorem exists_isEven_denom_min (p : UpperHalfSpace) :
    ∃ M₀ : SpecialLinearGroup (Fin 2) GaussianInt, IsEven M₀ ∧
      ∀ M : SpecialLinearGroup (Fin 2) GaussianInt, IsEven M →
        denom (toSL M₀) p ≤ denom (toSL M) p := by
  set row : SpecialLinearGroup (Fin 2) GaussianInt → GaussianInt × GaussianInt :=
    fun g => (g 1 0, g 1 1) with hrow
  set B : Set (GaussianInt × GaussianInt) :=
    {cd | rowForm p cd ≤ denom (toSL 1) p} ∩ row '' {M | IsEven M} with hB
  have hBfin : B.Finite := (finite_rowForm_le p _).inter_of_left _
  have h1 : IsEven 1 := ⟨0, rfl⟩
  have hBne : B.Nonempty := ⟨row 1, le_of_eq (denom_toSL 1 p).symm, ⟨1, h1, rfl⟩⟩
  obtain ⟨cd₀, ⟨h₀, ⟨M₀, hM₀, rfl⟩⟩, hmin⟩ := Set.exists_min_image B (rowForm p) hBfin hBne
  refine ⟨M₀, hM₀, fun M hM => ?_⟩
  rw [denom_toSL, denom_toSL]
  by_cases hg : rowForm p (row M) ≤ denom (toSL 1) p
  · exact hmin (row M) ⟨hg, ⟨M, hM, rfl⟩⟩
  · exact h₀.trans (le_of_lt (not_le.mp hg))

/-- (LIFT-1) Every orbit of the Whitehead matrices meets the octahedron. -/
theorem exists_mem_matGroup_smul_mem_octahedron (p : UpperHalfSpace) :
    ∃ W ∈ matGroup, toSL W • p ∈ octahedron := by
  obtain ⟨M₀, hM₀, hmin⟩ := exists_isEven_denom_min p
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = toSL M₀ • p := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : GaussianInt, m = ⟨-⌊p₁.z.re⌋, -⌊p₁.z.im⌋⟩ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = toSL (transl m) • p₁ := ⟨_, rfl⟩
  have hqt : q.t = p₁.t := by rw [hq, transl_smul_t]
  have hre : q.z.re = p₁.z.re - ⌊p₁.z.re⌋ := by
    rw [hq, transl_smul_z, hm, add_re, GaussianInt.re_toComplex]
    push_cast
    ring
  have him : q.z.im = p₁.z.im - ⌊p₁.z.im⌋ := by
    rw [hq, transl_smul_z, hm, add_im, GaussianInt.im_toComplex]
    push_cast
    ring
  have hN : IsEven (transl m * M₀) := (isEven_transl m).mul hM₀
  have hqp : q = toSL (transl m * M₀) • p := by rw [hq, hp₁, map_mul, mul_smul]
  have hq_mem : q ∈ pyramid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hre]
      linarith [Int.floor_le p₁.z.re]
    · rw [hre]
      linarith [Int.lt_floor_add_one p₁.z.re]
    · rw [him]
      linarith [Int.floor_le p₁.z.im]
    · rw [him]
      linarith [Int.lt_floor_add_one p₁.z.im]
    · by_contra hlt
      have hlt' := lt_baseTurn_smul_t (not_le.mp hlt)
      have hE : IsEven (baseTurn * (transl m * M₀)) := (isEven_move 4).mul hN
      have hle : (toSL (baseTurn * (transl m * M₀)) • p).t ≤ p₁.t := by
        rw [hp₁, smul_t, smul_t]
        exact div_le_div_of_nonneg_left p.t_pos.le (denom_pos _ _) (hmin _ hE)
      rw [map_mul, mul_smul, ← hqp] at hle
      linarith
  obtain ⟨j, hj⟩ := exists_cong_sheet_mul hN
  have hmem : toSL (sheet j * (transl m * M₀)) • p ∈ octahedron := by
    rw [map_mul, mul_smul, ← hqp]
    exact sheet_smul_mem_octahedron j hq_mem
  rcases cong_iff_mem.mp hj with hW | hW
  · exact ⟨_, hW, hmem⟩
  · refine ⟨_, hW, ?_⟩
    rw [toSL_neg_smul]
    exact hmem

end Hyperbolic.Whitehead

end
