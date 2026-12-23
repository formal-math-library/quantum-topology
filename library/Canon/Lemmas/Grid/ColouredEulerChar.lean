/-
The Euler characteristic of the hat grid homology of a link and the coloured Burau matrix.
-/
import Canon.Lemmas.Grid.ColouredJumpBurau
import Canon.Lemmas.Grid.ColouredStateSum
import Canon.Lemmas.Grid.EulerCharacteristic

/-!
# The Euler characteristic of hat grid homology and the coloured Burau matrix

Let `G` be a grid diagram of grid number `m + 1`.  The strands of the braid of `G` are coloured
by the inverses of the variables of their components.  The signed count of the grid states is a
determinant of weights, which is, up to the factors `t_c⁻¹ - 1` of the rows, a diagonal cofactor
of one minus the coloured Burau matrix of the reversed braid word of `G`
(`Grid.Diagram.rowColour_sub_one_mul_sum_single_alexander`).

Let the variables of a set `Z` of columns that meets every component be set to zero.  The graded
Euler characteristic of the homology, times the product of the `1 - t_c⁻¹` over the columns
outside `Z`, is the signed count of the grid states.  Cancelling the factors of the columns
outside `Z`: the Euler characteristic, times `t_c⁻¹ - 1` for the component `c` of the last
column, is, up to a sign and a monomial, the product of the `t_c⁻¹ - 1` over the columns of `Z`
times that cofactor (`Grid.Diagram.gradedEulerChar_gridHomology_mul_rowColour_sub_one`).
-/

open Finset Equiv AddMonoidAlgebra Module

namespace Grid

namespace Diagram

open Burau

/-- The factor `t_c⁻¹ - 1` of a component is not zero in the group ring of `ℚ ^ G.Component`. -/
theorem single_neg_single_sub_one_ne_zero {n : ℕ} (G : Diagram n) (c : G.Component) :
    (single (-(Pi.single c (1 : ℚ))) (1 : ℤ) - 1 : AddMonoidAlgebra ℤ (G.Component → ℚ)) ≠ 0 := by
  classical
  intro h
  have h1 : (single (-(Pi.single c (1 : ℚ))) (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      single 0 1 := sub_eq_zero.1 h
  have h2 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 h1
  have h3 := congrFun h2 c
  simp at h3

/-- The strand in the position of the row of the `O` of the last column has the colour of that
row. -/
theorem rowColour_strandRow_eq {m : ℕ} (G : Diagram (m + 1)) (q : Fin G.braidStrands)
    (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last m))) :
    G.rowColour (G.strandRow q) = G.rowColour (G.O (Fin.last m)) :=
  (G.strandColour_zero G.rowColour q).symm.trans (G.strandColour_zero_O_last G.rowColour q hq)

/-- **The signed count of the grid states as a cofactor of the coloured Burau matrix.**  Let `G`
be a grid diagram of grid number `m + 1`, every row coloured by the inverse of the variable of
its component, and every strand of the braid of `G` by the colour of its row.  The signed count
`∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states, times `t_c⁻¹ - 1` for the component `c` of the
last column, is `(-1) ^ m` times a monomial times the product of the `t_c⁻¹ - 1` over all rows,
`c` being the component of the row, times the diagonal cofactor of one minus the coloured Burau
matrix of the reversed braid word at the position `q` of the row of the last `O`. -/
theorem rowColour_sub_one_mul_sum_single_alexander {m : ℕ} (G : Diagram (m + 1))
    (q : Fin G.braidStrands) (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last m))) :
    ∃ K : G.Component → ℚ,
      ((G.rowColour (G.strandRow q) : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1) *
          ∑ x : Perm (Fin (m + 1)), single (G.alexander x) ((G.maslov x).negOnePow : ℤ) =
        (-1) ^ m * (single K (1 : ℤ) *
          (∏ j : Fin (m + 1), ((G.rowColour j : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1)) *
          (1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a)).adjugate
            q q) := by
  classical
  obtain ⟨K₁, hB⟩ := G.sum_single_alexander_eq_det
  have hC := G.det_colouredWeight_eq (R := AddMonoidAlgebra ℤ (G.Component → ℚ))
    G.rowColour_X q hq
  have hcol : G.strandColour G.rowColour 0 = fun a => G.rowColour (G.strandRow a) :=
    funext fun a => G.strandColour_zero G.rowColour a
  rw [hcol, ← Matrix.adjugate_apply, ← G.rowColour_strandRow_eq q hq] at hC
  -- the weights of the rows of the `O` form a monomial
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : G.Component → ℚ,
      (∏ a : Fin m, (G.colouredWeight G.rowColour ((a.castSucc : Fin (m + 1)) + 1)
        (G.O a.castSucc) : AddMonoidAlgebra ℤ (G.Component → ℚ))) = single K₂ 1 := by
    refine ⟨∑ a : Fin m, fun c =>
      -(G.compRankBefore c ((a.castSucc : Fin (m + 1)) + 1) (G.O a.castSucc) : ℚ), ?_⟩
    rw [Finset.prod_congr rfl fun a _ => G.colouredWeight_rowColour _ _,
      AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  refine ⟨K₁ + K₂, ?_⟩
  have h12 : (single (K₁ + K₂) (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      single K₁ 1 * single K₂ 1 := by
    rw [single_mul_single, mul_one]
  have hsign : (((Equiv.Perm.sign G.O : ℤˣ) : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)) *
      ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [zsmul_eq_mul] at hC
  rw [hK₂] at hC
  rw [hB, zsmul_eq_mul, h12]
  push_cast
  linear_combination
    (-1) ^ (m + 1 + 1) * ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) * single K₁ (1 : ℤ) * hC +
    (-1) ^ (m + 1 + 1) * single K₁ (1 : ℤ) *
      (∏ j : Fin (m + 1), ((G.rowColour j : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1)) *
      single K₂ (1 : ℤ) *
      (1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a)).adjugate q q *
      hsign

/-- **The Euler characteristic of hat grid homology as a cofactor of the coloured Burau
matrix.**  Let `G` be a grid diagram of grid number `m + 1`, `S` signs that can serve over the
Noetherian domain `k`, and `Z` a set of columns that meets every component.  The graded Euler
characteristic of the homology with the variables of `Z` set to zero, times `t_c⁻¹ - 1` for the
component `c` of the last column, is a sign times a monomial times the product of the
`t_c⁻¹ - 1` over the columns of `Z`, `c` being the component of the column, times the diagonal
cofactor of one minus the coloured Burau matrix of the reversed braid word at the position `q`
of the row of the last `O`; the strands are coloured by the inverses of the variables of their
components. -/
theorem gradedEulerChar_gridHomology_mul_rowColour_sub_one {m : ℕ} (G : Diagram (m + 1))
    (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k] {S : EmptyRectB (m + 1) → ℤˣ}
    (hS : IsSignFunction k S) (Z : Finset (Fin (m + 1)))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (q : Fin G.braidStrands)
    (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last m))) :
    ∃ K : G.Component → ℚ,
      gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) => G.gridHomology k S Z d s) *
          ((G.rowColour (G.strandRow q) : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1) =
        (-1) ^ (m + Zᶜ.card) * (single K (1 : ℤ) *
          (∏ z ∈ Z, (single (-(Pi.single (G.comp z) (1 : ℚ))) (1 : ℤ) - 1)) *
          (1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a)).adjugate
            q q) := by
  classical
  obtain ⟨K, hK⟩ := G.rowColour_sub_one_mul_sum_single_alexander q hq
  have hA := G.gradedEulerChar_gridHomology_mul_prod k hS Z hZ
  -- the product of the `t_c⁻¹ - 1` over all rows
  have hrows : (∏ j : Fin (m + 1),
      ((G.rowColour j : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1)) =
      (∏ z ∈ Z, (single (-(Pi.single (G.comp z) (1 : ℚ))) (1 : ℤ) - 1)) *
        ((-1) ^ Zᶜ.card *
          ∏ j ∈ Zᶜ, (1 - single (-(Pi.single (G.comp j) (1 : ℚ))) (1 : ℤ))) := by
    rw [← Equiv.prod_comp G.O, ← Finset.prod_mul_prod_compl Z, ← Finset.prod_neg]
    congr 1
    · refine Finset.prod_congr rfl fun z _ => ?_
      rw [rowColour_val, Equiv.symm_apply_apply]
    · refine Finset.prod_congr rfl fun z _ => ?_
      rw [rowColour_val, Equiv.symm_apply_apply, neg_sub]
  have hP : (∏ j ∈ Zᶜ, (1 - single (-(Pi.single (G.comp j) (1 : ℚ))) (1 : ℤ)) :
      AddMonoidAlgebra ℤ (G.Component → ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j _ h => ?_
    exact G.single_neg_single_sub_one_ne_zero (G.comp j) (by rw [← neg_sub, h, neg_zero])
  refine ⟨K, mul_right_cancel₀ hP ?_⟩
  rw [hrows] at hK
  linear_combination
    ((G.rowColour (G.strandRow q) : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1) * hA + hK

end Diagram

end Grid
