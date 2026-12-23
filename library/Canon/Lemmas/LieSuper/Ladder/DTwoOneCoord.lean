import Canon.Lemmas.LieSuper.DTwoOneForm
import Canon.LieSuper.HomogeneousBasis

/-!
# Coordinates on `D(2,1;α)`

The space `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)` of the Lie superalgebra
`LieSuperalgebraB.dTwoOne σ₁ σ₂ σ₃` has seventeen coordinates: for each of the three traceless
matrices its entries at `(0, 1)`, `(1, 0)` and `(0, 0)`, and the eight entries of the tensor.
In these coordinates the bracket and the invariant form are explicit bilinear expressions.

## Main definitions

* `LieSuperalgebraB.dTwoOneCoord`: the coordinates, a linear equivalence with `Fin 17 → R`.
* `LieSuperalgebraB.dTwoOneBracketCoord`: the bracket in coordinates.
* `LieSuperalgebraB.dTwoOneBasis`: the homogeneous basis of the coordinates: the matrices
  `e`, `f`, `h` in each of the three copies of `sl(2)` and the eight basis tensors.

## Main results

* `LieSuperalgebraB.dTwoOneCoord_bracket`: the coordinates of a bracket.
* `LieSuperalgebraB.dTwoOneForm_eq_coord`: the form in coordinates.
-/

namespace LieSuperalgebraB

open Matrix

variable {R : Type*} [CommRing R]

/-- The seventeen coordinates of an element `(A, B, C, T)` of
`sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)`: the entries of `A`, of `B` and of `C` at `(0, 1)`,
`(1, 0)` and `(0, 0)`, then the entries of `T` in lexicographic order. -/
def dTwoOneCoord (R : Type*) [CommRing R] : dTwoOneSubmodule R ≃ₗ[R] (Fin 17 → R) where
  toFun x := ![x.1.1.1 0 1, x.1.1.1 1 0, x.1.1.1 0 0, x.1.1.2.1 0 1, x.1.1.2.1 1 0,
    x.1.1.2.1 0 0, x.1.1.2.2 0 1, x.1.1.2.2 1 0, x.1.1.2.2 0 0, x.1.2 0 0 0, x.1.2 0 0 1,
    x.1.2 0 1 0, x.1.2 0 1 1, x.1.2 1 0 0, x.1.2 1 0 1, x.1.2 1 1 0, x.1.2 1 1 1]
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    funext i
    fin_cases i <;> rfl
  invFun c := ⟨((!![c 2, c 0; c 1, -c 2], !![c 5, c 3; c 4, -c 5], !![c 8, c 6; c 7, -c 8]),
    ![![![c 9, c 10], ![c 11, c 12]], ![![c 13, c 14], ![c 15, c 16]]]),
    mem_dTwoOneSubmodule.2 (by simp)⟩
  left_inv x := by
    obtain ⟨⟨⟨A, B, C⟩, T⟩, hx⟩ := x
    obtain ⟨hA, hB, hC⟩ := mem_dTwoOneSubmodule.1 hx
    have hA' : A 1 1 = -A 0 0 := by linear_combination hA
    have hB' : B 1 1 = -B 0 0 := by linear_combination hB
    have hC' : C 1 1 = -C 0 0 := by linear_combination hC
    refine Subtype.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hA']
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hB']
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hC']
    · funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  right_inv c := by
    funext i
    fin_cases i <;> rfl

/-- The coordinates of an element, written out. -/
theorem dTwoOneCoord_apply (x : dTwoOneSubmodule R) :
    dTwoOneCoord R x = ![x.1.1.1 0 1, x.1.1.1 1 0, x.1.1.1 0 0, x.1.1.2.1 0 1, x.1.1.2.1 1 0,
      x.1.1.2.1 0 0, x.1.1.2.2 0 1, x.1.1.2.2 1 0, x.1.1.2.2 0 0, x.1.2 0 0 0, x.1.2 0 0 1,
      x.1.2 0 1 0, x.1.2 0 1 1, x.1.2 1 0 0, x.1.2 1 0 1, x.1.2 1 1 0, x.1.2 1 1 1] :=
  rfl

/-- The bracket of `dTwoOne σ₁ σ₂ σ₃` in the coordinates `dTwoOneCoord`: the coordinates of
`[x, y]` in terms of the coordinates `u` of `x` and `v` of `y`. -/
def dTwoOneBracketCoord (σ₁ σ₂ σ₃ : R) (u v : Fin 17 → R) : Fin 17 → R :=
  ![-2 * u 0 * v 2 + 2 * u 2 * v 0 + σ₁ * (2 * u 9 * v 12 - 2 * u 10 * v 11 - 2 * u 11 * v 10 +
      2 * u 12 * v 9),
    2 * u 1 * v 2 - 2 * u 2 * v 1 + σ₁ * (-2 * u 13 * v 16 + 2 * u 14 * v 15 + 2 * u 15 * v 14 -
      2 * u 16 * v 13),
    u 0 * v 1 - u 1 * v 0 + σ₁ * (-u 9 * v 16 + u 10 * v 15 + u 11 * v 14 - u 12 * v 13 -
      u 13 * v 12 + u 14 * v 11 + u 15 * v 10 - u 16 * v 9),
    -2 * u 3 * v 5 + 2 * u 5 * v 3 + σ₂ * (2 * u 9 * v 14 - 2 * u 10 * v 13 - 2 * u 13 * v 10 +
      2 * u 14 * v 9),
    2 * u 4 * v 5 - 2 * u 5 * v 4 + σ₂ * (-2 * u 11 * v 16 + 2 * u 12 * v 15 + 2 * u 15 * v 12 -
      2 * u 16 * v 11),
    u 3 * v 4 - u 4 * v 3 + σ₂ * (-u 9 * v 16 + u 10 * v 15 - u 11 * v 14 + u 12 * v 13 +
      u 13 * v 12 - u 14 * v 11 + u 15 * v 10 - u 16 * v 9),
    -2 * u 6 * v 8 + 2 * u 8 * v 6 + σ₃ * (2 * u 9 * v 15 - 2 * u 11 * v 13 - 2 * u 13 * v 11 +
      2 * u 15 * v 9),
    2 * u 7 * v 8 - 2 * u 8 * v 7 + σ₃ * (-2 * u 10 * v 16 + 2 * u 12 * v 14 + 2 * u 14 * v 12 -
      2 * u 16 * v 10),
    u 6 * v 7 - u 7 * v 6 + σ₃ * (-u 9 * v 16 - u 10 * v 15 + u 11 * v 14 + u 12 * v 13 +
      u 13 * v 12 + u 14 * v 11 - u 15 * v 10 - u 16 * v 9),
    u 0 * v 13 + u 2 * v 9 + u 3 * v 11 + u 5 * v 9 + u 6 * v 10 + u 8 * v 9 - u 9 * v 2 -
      u 9 * v 5 - u 9 * v 8 - u 10 * v 6 - u 11 * v 3 - u 13 * v 0,
    u 0 * v 14 + u 2 * v 10 + u 3 * v 12 + u 5 * v 10 + u 7 * v 9 - u 8 * v 10 - u 9 * v 7 -
      u 10 * v 2 - u 10 * v 5 + u 10 * v 8 - u 12 * v 3 - u 14 * v 0,
    u 0 * v 15 + u 2 * v 11 + u 4 * v 9 - u 5 * v 11 + u 6 * v 12 + u 8 * v 11 - u 9 * v 4 -
      u 11 * v 2 + u 11 * v 5 - u 11 * v 8 - u 12 * v 6 - u 15 * v 0,
    u 0 * v 16 + u 2 * v 12 + u 4 * v 10 - u 5 * v 12 + u 7 * v 11 - u 8 * v 12 - u 10 * v 4 -
      u 11 * v 7 - u 12 * v 2 + u 12 * v 5 + u 12 * v 8 - u 16 * v 0,
    u 1 * v 9 - u 2 * v 13 + u 3 * v 15 + u 5 * v 13 + u 6 * v 14 + u 8 * v 13 - u 9 * v 1 +
      u 13 * v 2 - u 13 * v 5 - u 13 * v 8 - u 14 * v 6 - u 15 * v 3,
    u 1 * v 10 - u 2 * v 14 + u 3 * v 16 + u 5 * v 14 + u 7 * v 13 - u 8 * v 14 - u 10 * v 1 -
      u 13 * v 7 + u 14 * v 2 - u 14 * v 5 + u 14 * v 8 - u 16 * v 3,
    u 1 * v 11 - u 2 * v 15 + u 4 * v 13 - u 5 * v 15 + u 6 * v 16 + u 8 * v 15 - u 11 * v 1 -
      u 13 * v 4 + u 15 * v 2 + u 15 * v 5 - u 15 * v 8 - u 16 * v 6,
    u 1 * v 12 - u 2 * v 16 + u 4 * v 14 - u 5 * v 16 + u 7 * v 15 - u 8 * v 16 - u 12 * v 1 -
      u 14 * v 4 - u 15 * v 7 + u 16 * v 2 + u 16 * v 5 + u 16 * v 8]

set_option maxHeartbeats 1000000 in
/-- The coordinates of a bracket in `dTwoOne σ₁ σ₂ σ₃`. -/
theorem dTwoOneCoord_bracket (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) (x y : dTwoOneSubmodule R) :
    dTwoOneCoord R ((dTwoOne σ₁ σ₂ σ₃ hσ).bracket x y) =
      dTwoOneBracketCoord σ₁ σ₂ σ₃ (dTwoOneCoord R x) (dTwoOneCoord R y) := by
  obtain ⟨⟨⟨A, B, C⟩, T⟩, hx⟩ := x
  obtain ⟨⟨⟨A', B', C'⟩, T'⟩, hy⟩ := y
  obtain ⟨hA, hB, hC⟩ := mem_dTwoOneSubmodule.1 hx
  obtain ⟨hA', hB', hC'⟩ := mem_dTwoOneSubmodule.1 hy
  have e1 : A 1 1 = -A 0 0 := by linear_combination hA
  have e2 : B 1 1 = -B 0 0 := by linear_combination hB
  have e3 : C 1 1 = -C 0 0 := by linear_combination hC
  have e4 : A' 1 1 = -A' 0 0 := by linear_combination hA'
  have e5 : B' 1 1 = -B' 0 0 := by linear_combination hB'
  have e6 : C' 1 1 = -C' 0 0 := by linear_combination hC'
  have hb : (((dTwoOne σ₁ σ₂ σ₃ hσ).bracket ⟨((A, B, C), T), hx⟩ ⟨((A', B', C'), T'), hy⟩ :
      dTwoOneSubmodule R) : DTwoOneSpace R) =
      dTwoOneBracket σ₁ σ₂ σ₃ ((A, B, C), T) ((A', B', C'), T') := rfl
  funext i
  fin_cases i <;>
    simp [dTwoOneCoord_apply, dTwoOneBracketCoord, hb, dTwoOneBracket, pairFirst_apply_zero,
      pairFirst_apply_one, contractFirst_apply, actFirst_apply, swapLeft, swapOuter,
      Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3, e4, e5, e6] <;> ring

/-- The form `dTwoOneForm σ₁ σ₂ σ₃` in the coordinates `dTwoOneCoord`, on the coordinates `u`
and `v` of two elements. -/
def dTwoOneFormCoord (σ₁ σ₂ σ₃ : R) (u v : Fin 17 → R) : R :=
  σ₂ * σ₃ * (u 0 * v 1 + u 1 * v 0 + 2 * u 2 * v 2) +
    σ₁ * σ₃ * (u 3 * v 4 + u 4 * v 3 + 2 * u 5 * v 5) +
    σ₁ * σ₂ * (u 6 * v 7 + u 7 * v 6 + 2 * u 8 * v 8) -
    2 * (σ₁ * σ₂ * σ₃) * (u 9 * v 16 - u 10 * v 15 - u 11 * v 14 + u 12 * v 13 - u 13 * v 12 +
      u 14 * v 11 + u 15 * v 10 - u 16 * v 9)

/-- The value of the form `dTwoOneForm σ₁ σ₂ σ₃` in coordinates. -/
theorem dTwoOneForm_eq_coord (σ₁ σ₂ σ₃ : R) (x y : dTwoOneSubmodule R) :
    dTwoOneForm σ₁ σ₂ σ₃ x y =
      dTwoOneFormCoord σ₁ σ₂ σ₃ (dTwoOneCoord R x) (dTwoOneCoord R y) := by
  obtain ⟨⟨⟨A, B, C⟩, T⟩, hx⟩ := x
  obtain ⟨⟨⟨A', B', C'⟩, T'⟩, hy⟩ := y
  obtain ⟨hA, hB, hC⟩ := mem_dTwoOneSubmodule.1 hx
  obtain ⟨hA', hB', hC'⟩ := mem_dTwoOneSubmodule.1 hy
  have e1 : A 1 1 = -A 0 0 := by linear_combination hA
  have e2 : B 1 1 = -B 0 0 := by linear_combination hB
  have e3 : C 1 1 = -C 0 0 := by linear_combination hC
  have e4 : A' 1 1 = -A' 0 0 := by linear_combination hA'
  have e5 : B' 1 1 = -B' 0 0 := by linear_combination hB'
  have e6 : C' 1 1 = -C' 0 0 := by linear_combination hC'
  simp [dTwoOneCoord_apply, dTwoOneForm_apply, dTwoOneAmbientForm_apply, dTwoOneFormCoord,
    tensorPairing,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3, e4, e5, e6]
  ring

/-- An element of `dTwoOne σ₁ σ₂ σ₃` whose last eight coordinates vanish is even. -/
theorem mem_dTwoOne_part_zero_of_coord (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0)
    {x : dTwoOneSubmodule R} (h : ∀ i : Fin 17, 9 ≤ i.val → dTwoOneCoord R x i = 0) :
    x ∈ (dTwoOne σ₁ σ₂ σ₃ hσ).part 0 := by
  refine mem_dTwoOnePart_zero.2 ?_
  funext a b d
  fin_cases a <;> fin_cases b <;> fin_cases d
  · exact h 9 (by decide)
  · exact h 10 (by decide)
  · exact h 11 (by decide)
  · exact h 12 (by decide)
  · exact h 13 (by decide)
  · exact h 14 (by decide)
  · exact h 15 (by decide)
  · exact h 16 (by decide)

/-- An element of `dTwoOne σ₁ σ₂ σ₃` whose first nine coordinates vanish is odd. -/
theorem mem_dTwoOne_part_one_of_coord (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0)
    {x : dTwoOneSubmodule R} (h : ∀ i : Fin 17, i.val < 9 → dTwoOneCoord R x i = 0) :
    x ∈ (dTwoOne σ₁ σ₂ σ₃ hσ).part 1 := by
  refine mem_dTwoOnePart_one.2 ?_
  obtain ⟨⟨⟨A, B, C⟩, T⟩, hx⟩ := x
  obtain ⟨hA, hB, hC⟩ := mem_dTwoOneSubmodule.1 hx
  have h0 : A 0 1 = 0 := h 0 (by decide)
  have h1 : A 1 0 = 0 := h 1 (by decide)
  have h2 : A 0 0 = 0 := h 2 (by decide)
  have h3 : B 0 1 = 0 := h 3 (by decide)
  have h4 : B 1 0 = 0 := h 4 (by decide)
  have h5 : B 0 0 = 0 := h 5 (by decide)
  have h6 : C 0 1 = 0 := h 6 (by decide)
  have h7 : C 1 0 = 0 := h 7 (by decide)
  have h8 : C 0 0 = 0 := h 8 (by decide)
  have hA' : A 1 1 = 0 := by linear_combination hA - h2
  have hB' : B 1 1 = 0 := by linear_combination hB - h5
  have hC' : C 1 1 = 0 := by linear_combination hC - h8
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [h2, h0, h1, hA']
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [h5, h3, h4, hB']
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [h8, h6, h7, hC']

/-- The homogeneous basis of `dTwoOne σ₁ σ₂ σ₃` of the coordinates `dTwoOneCoord`: the matrices
`e`, `f`, `h` of each of the three copies of `sl(2)`, which are even, and the eight basis
tensors, which are odd. -/
noncomputable def dTwoOneBasis (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).HomogeneousBasis (Fin 17) where
  basis := Module.Basis.ofEquivFun (dTwoOneCoord R)
  degree i := if i.val < 9 then 0 else 1
  mem_part i := by
    have hc : ∀ j, dTwoOneCoord R (Module.Basis.ofEquivFun (dTwoOneCoord R) i) j =
        if j = i then 1 else 0 := by
      intro j
      rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply, Pi.single_apply]
    by_cases hi : i.val < 9
    · rw [if_pos hi]
      refine mem_dTwoOne_part_zero_of_coord σ₁ σ₂ σ₃ hσ fun j hj => ?_
      rw [hc, if_neg]
      rintro rfl
      omega
    · rw [if_neg hi]
      refine mem_dTwoOne_part_one_of_coord σ₁ σ₂ σ₃ hσ fun j hj => ?_
      rw [hc, if_neg]
      rintro rfl
      omega

/-- The vectors of `dTwoOneBasis` are those with one coordinate `1` and the others `0`. -/
theorem dTwoOneBasis_basis (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) (i : Fin 17) :
    (dTwoOneBasis σ₁ σ₂ σ₃ hσ).basis i = (dTwoOneCoord R).symm (Pi.single i 1) := by
  rw [dTwoOneBasis, Module.Basis.coe_ofEquivFun]

/-- The coordinates of `dTwoOneBasis` are those of `dTwoOneCoord`. -/
theorem dTwoOneBasis_repr (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) (x : dTwoOneSubmodule R)
    (i : Fin 17) : (dTwoOneBasis σ₁ σ₂ σ₃ hσ).basis.repr x i = dTwoOneCoord R x i := by
  rw [dTwoOneBasis, Module.Basis.ofEquivFun_repr_apply]

/-- The first nine vectors of `dTwoOneBasis` are even and the last eight are odd. -/
theorem dTwoOneBasis_degree (σ₁ σ₂ σ₃ : R) (hσ : σ₁ + σ₂ + σ₃ = 0) (i : Fin 17) :
    (dTwoOneBasis σ₁ σ₂ σ₃ hσ).degree i = if i.val < 9 then 0 else 1 :=
  rfl

end LieSuperalgebraB
