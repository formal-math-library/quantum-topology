/-
Products of two reflections in the coordinates of Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.HermitianVector
import Canon.Lemmas.Hyperbolic.Turnover.Block
import Canon.Lemmas.Hyperbolic.Turnover.Relation

/-!
# The rotations about the edges of four planes

A vector of Minkowski space is a Hermitian matrix, and for unit spacelike `u`, `v` the matrix
`herm u * adj (herm v)` of `SL(2, ℂ)` is the product of the reflections in the two planes.  For
four unit normals the six such products form a block system, whose cosines are the pairings.

## Main results

* `Hyperbolic.Turnover.isBlockSystem_normalAxis`: the block system of four normals.
* `Hyperbolic.Turnover.sinh_half_dist_normalRotation_sq`: the displacement is `a² + b² + 2abc`
  for the pairings `a`, `b` of the point with the normals.
-/

open Matrix Complex UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Turnover

open Hyperbolic.UpperHalfSpace

/-- The adjugate of the Hermitian matrix of a vector. -/
theorem adjugate_herm (x : Fin 4 → ℝ) :
    (herm x).adjugate = !![(x 0 - x 3 : ℂ), -(x 1 + I * x 2); -(x 1 - I * x 2), x 0 + x 3] := by
  rw [herm, adjugate_fin_two_of]

/-- Polarisation of the determinant. -/
theorem herm_mul_adjugate_add (x y : Fin 4 → ℝ) :
    herm x * (herm y).adjugate + herm y * (herm x).adjugate =
      (2 * (minkowskiPairing x y : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [adjugate_herm, adjugate_herm, herm, herm, minkowskiPairing]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    first
      | linear_combination (2 * (x 2 : ℂ) * y 2) * I_sq
      | ring

/-- The product of the matrix and its adjugate. -/
theorem herm_mul_adjugate_self (x : Fin 4 → ℝ) :
    herm x * (herm x).adjugate = (minkowskiPairing x x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mul_adjugate, herm, det_fin_two_of, minkowskiPairing]
  congr 1
  push_cast
  linear_combination (x 2 : ℂ) ^ 2 * I_sq

/-- The reflection in the plane orthogonal to a unit spacelike vector. -/
def reflect (n x : Fin 4 → ℝ) : Fin 4 → ℝ := x + (2 * minkowskiPairing n x) • n

/-- The reflection in Hermitian coordinates. -/
theorem herm_reflect {n : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1) (x : Fin 4 → ℝ) :
    herm (reflect n x) = herm n * (herm x).adjugate * herm n := by
  rw [adjugate_herm, herm, herm, reflect, minkowskiPairing]
  have hn' : ((n 0 : ℂ) ^ 2 - n 1 ^ 2 - n 2 ^ 2 - n 3 ^ 2) = -1 := by
    rw [minkowskiPairing] at hn
    have : ((n 0 ^ 2 - n 1 ^ 2 - n 2 ^ 2 - n 3 ^ 2 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
      congr 1; linarith
    push_cast at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((x 0 : ℂ) + x 3) * hn' +
      ((x 0 : ℂ) * n 2 ^ 2 + x 3 * n 2 ^ 2 - 2 * n 2 * x 2 * (n 0 + n 3)) * I_sq
  · linear_combination ((x 1 : ℂ) + I * x 2) * hn' +
      ((x 1 : ℂ) * n 2 ^ 2 - I * x 2 * n 2 ^ 2 - 2 * x 2 * n 1 * n 2) * I_sq
  · linear_combination ((x 1 : ℂ) - I * x 2) * hn' +
      ((x 1 : ℂ) * n 2 ^ 2 + I * x 2 * n 2 ^ 2 - 2 * x 2 * n 1 * n 2) * I_sq
  · linear_combination ((x 0 : ℂ) - x 3) * hn' +
      ((x 0 : ℂ) * n 2 ^ 2 - x 3 * n 2 ^ 2 - 2 * n 2 * x 2 * (n 0 - n 3)) * I_sq

/-- Two vertices of a tetrahedron give the faces through the edge joining them, in the order of
an even permutation. -/
def faceThird : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 0, 0, 2], ![1, 3, 0, 0], ![2, 0, 1, 0]]

/-- The second face through an edge. -/
def faceFourth : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 0, 3, 0], ![3, 0, 0, 1], ![1, 2, 0, 0]]

/-- The faces through the edge of two corners complete an even permutation. -/
theorem faceThird_spec {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = 1) :
    faceThird (σ 0) (σ 1) = σ 2 ∧ faceFourth (σ 0) (σ 1) = σ 3 := by
  revert σ
  decide

/-- Reversing an edge exchanges the faces through it. -/
theorem faceThird_comm {i j : Fin 4} (h : i ≠ j) :
    faceThird j i = faceFourth i j ∧ faceFourth j i = faceThird i j := by
  revert i j
  decide

/-- The cosines of four normals at the edges. -/
def normalCos (n : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  minkowskiPairing (n (faceThird i j)) (n (faceFourth i j))

/-- The traceless parts of the products of the reflections. -/
def normalAxis (n : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  herm (n (faceThird i j)) * (herm (n (faceFourth i j))).adjugate - (normalCos n i j : ℂ) • 1

/-- The rotation about an edge: the product of the reflections in its two faces. -/
def normalRotation (n : Fin 4 → Fin 4 → ℝ) (hn : ∀ i, minkowskiPairing (n i) (n i) = -1)
    (i j : Fin 4) : SL(2, ℂ) :=
  ⟨herm (n (faceThird i j)) * (herm (n (faceFourth i j))).adjugate, by
    rw [det_mul, det_adjugate, det_herm, det_herm, hn, hn]
    simp⟩

variable {n : Fin 4 → Fin 4 → ℝ}

/-- The rotation is its cosine and its axis. -/
theorem coe_normalRotation (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) (i j : Fin 4) :
    (normalRotation n hn i j : Matrix (Fin 2) (Fin 2) ℂ) =
      (normalCos n i j : ℂ) • 1 + normalAxis n i j := by
  simp [normalRotation, normalAxis]

/-- The traceless part is traceless. -/
theorem trace_normalAxis (n : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : (normalAxis n i j).trace = 0 := by
  rw [normalAxis, normalCos, minkowskiPairing, adjugate_herm, herm]
  simp [trace_fin_two]
  linear_combination (2 * ((n (faceThird i j) 2 : ℂ) * n (faceFourth i j) 2)) * I_sq

/-- **The block system of four unit normals.** -/
theorem isBlockSystem_normalAxis (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) :
    IsBlockSystem (normalAxis n) fun i j => (normalCos n i j : ℂ) := by
  have hsymm : ∀ i j, i ≠ j → normalCos n j i = normalCos n i j := fun i j h => by
    rw [normalCos, normalCos, (faceThird_comm h).1, (faceThird_comm h).2, minkowskiPairing_comm]
  have hsq : ∀ i j, (normalCos n i j : ℂ) ^ 2 + dot (normalAxis n i j) (normalAxis n i j) = 1 := by
    intro i j
    have hd := (normalRotation n hn i j).det_coe
    rw [coe_normalRotation, det_fin_two] at hd
    rw [dot_eq (trace_normalAxis n i j) (trace_normalAxis n i j)]
    simp [apply_one_one (trace_normalAxis n i j)] at hd
    linear_combination hd
  refine ⟨fun i j h => ⟨trace_normalAxis n i j, ?_, congrArg ((↑) : ℝ → ℂ) (hsymm i j h), hsq i j⟩,
    fun σ hσ => ?_⟩
  · rw [normalAxis, normalAxis, hsymm i j h, (faceThird_comm h).1, (faceThird_comm h).2]
    have := herm_mul_adjugate_add (n (faceThird i j)) (n (faceFourth i j))
    rw [← normalCos] at this
    linear_combination (norm := (simp only [two_mul, add_smul]; abel)) this
  · obtain ⟨s12, s13⟩ := faceThird_spec hσ
    obtain ⟨s22, s23⟩ := faceThird_spec (σ := σ * (Equiv.swap 1 2 * Equiv.swap 2 3))
      (by rw [map_mul, hσ]; decide)
    obtain ⟨s32, s33⟩ := faceThird_spec (σ := σ * (Equiv.swap 2 3 * Equiv.swap 1 2))
      (by rw [map_mul, hσ]; decide)
    simp [Equiv.swap_apply_def] at s22 s23 s32 s33
    have hcancel : ∀ k, (herm (n k)).adjugate * herm (n k) =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun k => by
      rw [Matrix.adjugate_mul, det_herm, hn]
      simp
    have hprod : ((normalCos n (σ 0) (σ 1) : ℂ) • 1 + normalAxis n (σ 0) (σ 1)) *
        ((normalCos n (σ 0) (σ 2) : ℂ) • 1 + normalAxis n (σ 0) (σ 2)) *
        ((normalCos n (σ 0) (σ 3) : ℂ) • 1 + normalAxis n (σ 0) (σ 3)) = (-1 : ℂ) • 1 := by
      simp only [normalAxis, add_sub_cancel, s12, s13, s22, s23, s32, s33]
      calc herm (n (σ 2)) * (herm (n (σ 3))).adjugate *
            (herm (n (σ 3)) * (herm (n (σ 1))).adjugate) *
            (herm (n (σ 1)) * (herm (n (σ 2))).adjugate)
          = herm (n (σ 2)) * ((herm (n (σ 3))).adjugate * herm (n (σ 3))) *
            ((herm (n (σ 1))).adjugate * herm (n (σ 1))) * (herm (n (σ 2))).adjugate := by
            simp only [mul_assoc]
        _ = _ := by
            simp [hcancel, herm_mul_adjugate_self, hn]
    obtain ⟨d1, e1⟩ := dot_eq_of_turnover (trace_normalAxis n _ _) (trace_normalAxis n _ _)
      (trace_normalAxis n _ _) (hsq _ _) (by norm_num) hprod
    exact ⟨by rw [d1]; ring, by rw [e1]; simp⟩

/-- The rotation sends a vector to its image under the two reflections. -/
theorem sheetVector_normalRotation_smul (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) (i j : Fin 4)
    (X : UpperHalfSpace) :
    sheetVector (normalRotation n hn i j • X) =
      reflect (n (faceThird i j)) (reflect (n (faceFourth i j)) (sheetVector X)) := by
  refine herm_injective ?_
  rw [herm_sheetVector_smul, herm_reflect (hn _), herm_reflect (hn _)]
  have hH : ∀ x : Fin 4 → ℝ, (herm x)ᴴ = herm x := fun x => by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [herm, Matrix.conjTranspose_apply, sub_eq_add_neg]
  have hA : ∀ x : Fin 4 → ℝ, (herm x).adjugateᴴ = (herm x).adjugate := fun x => by
    rw [Matrix.adjugate_conjTranspose, hH]
  have hcard : Fintype.card (Fin 2) ≠ 1 := by simp
  show herm (n (faceThird i j)) * (herm (n (faceFourth i j))).adjugate *
      herm (sheetVector X) * (herm (n (faceThird i j)) * (herm (n (faceFourth i j))).adjugate)ᴴ = _
  simp [Matrix.conjTranspose_mul, hH, hA, adjugate_mul_distrib, adjugate_adjugate _ hcard,
    mul_assoc]

/-- The pairing of two images under reflections. -/
theorem minkowskiPairing_reflect_reflect (u v x : Fin 4 → ℝ) :
    minkowskiPairing x (reflect u (reflect v x)) =
      minkowskiPairing x x + 2 * minkowskiPairing x u ^ 2 + 2 * minkowskiPairing x v ^ 2 +
        4 * minkowskiPairing x u * minkowskiPairing x v * minkowskiPairing u v := by
  simp only [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right,
    minkowskiPairing_comm u x, minkowskiPairing_comm v x]
  ring

/-- **The displacement of the rotation about an edge.** -/
theorem sinh_half_dist_normalRotation_sq (hn : ∀ i, minkowskiPairing (n i) (n i) = -1)
    (i j : Fin 4) (X : UpperHalfSpace) :
    Real.sinh (dist X (normalRotation n hn i j • X) / 2) ^ 2 =
      minkowskiPairing (sheetVector X) (n (faceThird i j)) ^ 2 +
        minkowskiPairing (sheetVector X) (n (faceFourth i j)) ^ 2 +
        2 * minkowskiPairing (sheetVector X) (n (faceThird i j)) *
          minkowskiPairing (sheetVector X) (n (faceFourth i j)) * normalCos n i j := by
  have h := cosh_dist_eq_pairing X (normalRotation n hn i j • X)
  rw [sheetVector_normalRotation_smul, minkowskiPairing_reflect_reflect, sheetVector_self,
    ← normalCos, show dist X (normalRotation n hn i j • X) =
      2 * (dist X (normalRotation n hn i j • X) / 2) by ring, Real.cosh_two_mul,
    Real.cosh_sq'] at h
  linarith

end Turnover

end Hyperbolic
