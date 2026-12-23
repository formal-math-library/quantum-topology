/-
The monodromy round a marked point in the normal forms of the triangles and crossings.
-/
import Canon.Lemmas.FockGoncharov.Atlas.SideTriple
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Turn
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.VertexFunctions

/-!
# The monodromy round a marked point

Let the crossings be the gluing elements of given edge functions.  A path round a corner crosses
the side after it and turns to the next side at the same marked point.  In the frames of the sides
one such step is upper triangular, and so is the product along a chain of steps: its diagonal is
the product of the levels crossed, given by the coordinates alone.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.IsTriangularClass`: triangular classes with a given diagonal.
* `GarsideBaxter.DonaldsonThomas.projFrame_rotate`,
  `GarsideBaxter.DonaldsonThomas.projFrame_rotate_mul_crossClass`: the matrices of a turn and of a
  step.
* `GarsideBaxter.DonaldsonThomas.isTriangularClass_step`: one step round a corner.
* `GarsideBaxter.DonaldsonThomas.isTriangularClass_chainProduct`: the product along a chain.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- A class with an upper triangular representative of diagonal `d`. -/
def IsTriangularClass (A : PGL(m, K)) (d : Fin m → K) : Prop :=
  ∃ B ∈ HigherTeichmuller.borelUpper m K, ProjGenLinGroup.mk B = A ∧
    ∀ i, (B : Matrix (Fin m) (Fin m) K) i i = d i

/-- The identity is triangular with unit diagonal. -/
theorem isTriangularClass_one : IsTriangularClass (1 : PGL(m, K)) fun _ => 1 :=
  ⟨1, one_mem _, map_one _, fun i => by simp⟩

/-- The diagonals of triangular classes multiply. -/
theorem IsTriangularClass.mul {A A' : PGL(m, K)} {d d' : Fin m → K} (h : IsTriangularClass A d)
    (h' : IsTriangularClass A' d') : IsTriangularClass (A * A') fun i => d i * d' i := by
  obtain ⟨B, hB, rfl, hd⟩ := h
  obtain ⟨B', hB', rfl, hd'⟩ := h'
  refine ⟨B * B', mul_mem hB hB', map_mul _ _ _, fun i => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp), hd, hd']
  rcases lt_or_gt_of_ne hk with h | h
  · rw [show (B : Matrix (Fin m) (Fin m) K) i k = 0 from hB h, zero_mul]
  · rw [show (B' : Matrix (Fin m) (Fin m) K) k i = 0 from hB' h, mul_zero]

/-- The levels of a rotated triple are those at the corresponding corner. -/
theorem levelProduct_rotate (G : Fin 3 → Flag K m) (k j : Fin 3) (n : ℕ) :
    levelProduct (fun a : TripleIndex m => vertexCoordinate (fun i => G (k + i)) a.1) j n =
      levelProduct (fun a : TripleIndex m => vertexCoordinate G a.1) (k + j) n := by
  have hmem : ∀ (k : Fin 3) (a : TripleIndex m), (fun i => a.1 (i - k)) ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := fun k a => by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
    refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, fun i => hpos _⟩
    exact (Fintype.sum_equiv (Equiv.subRight k) _ _ fun i => rfl).trans
      (Finset.Nat.mem_antidiagonalTuple.1 hs)
  refine Finset.prod_nbij' (fun a => ⟨_, hmem k a⟩) (fun a => ⟨_, hmem (-k) a⟩)
    (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_) fun a _ => ?_
  · simpa [add_sub_cancel_left] using ha
  · simpa [add_comm j k] using ha
  · exact Subtype.ext (funext fun i => by simp)
  · exact Subtype.ext (funext fun i => by simp)
  · obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
    exact vertexCoordinate_rotate G k hs hpos

/-- The table of forms of a generic triple, from its vertex functions. -/
def tripleTable (S : Fin 3 → Flag K m) : ℕ → ℕ → K :=
  tableFactor m (extendTriples fun a : TripleIndex m => vertexCoordinate S a.1)

/-- A generic triple has a table without zeros. -/
theorem isFullTable_tripleTable {S : Fin 3 → Flag K m} (hS : IsGenericTriple S) :
    IsFullTable m (tripleTable S) :=
  isFullTable_extendTriples (vertexCoordinate_ne_zero hS)

/-- The turn of a full table is invertible. -/
theorem det_turnMatrix_ne_zero {ρ : ℕ → ℕ → K} (hρ : IsFullTable m ρ) :
    (turnMatrix ρ : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  have e : (turnMatrix ρ : Matrix (Fin m) (Fin m) K) =
      diagonal (fun i : Fin m => (-1 : K) ^ (i : ℕ)) *
        ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * edgeMatrix ρ := by
    ext i j
    rw [Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [turnMatrix, revFrame]
    · intro k _ hk
      simp [revFrame, hk]
    · simp
  rw [e, det_mul, det_mul, det_diagonal]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    ((isUnit_iff_isUnit_det _).1 (revFrame : GL (Fin m) K).isUnit).ne_zero)
    (det_edgeMatrix_ne_zero hρ)

/-- **The matrix of the turn** from the first side of a generic triple to the next one. -/
theorem projFrame_rotate {S : Fin 3 → Flag K m} (hS : IsGenericTriple S) (hm : 0 < m) :
    projFrame (fun i => S (1 + i)) * (projFrame S)⁻¹ =
      matrixClass (turnMatrix (tripleTable S))
        (det_turnMatrix_ne_zero (isFullTable_tripleTable hS)) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (S i)
  obtain rfl : S = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  have hgen := (isGenericFrames_iff g).2 hS
  set g' : Fin 3 → Matrix (Fin m) (Fin m) K := fun i => (g i : Matrix (Fin m) (Fin m) K)
  have hrot : (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) = rotateFrames g' :=
    funext fun i => by simp [rotateFrames, g', add_comm]
  have hgen' : IsGenericFrames fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K) :=
    hrot ▸ hgen.rotate
  have htab : (edgeMatrix (tripleTable fun i => (g i : Flag K m)) : Matrix (Fin m) (Fin m) K) =
      edgeMatrix (tableFactor m (frameVertexRatio g')) := by
    funext i
    refine tableRow_congr (fun a c hac => congrArg Inv.inv (Finset.prod_congr rfl fun k hk => ?_))
      (by omega)
    have hk' := Finset.mem_range.1 hk
    have hmem : ![k + 1, m - 2 - c - k, c + 1] ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      refine ⟨by simp; omega, fun i => ?_⟩
      fin_cases i <;> simp; omega
    rw [extendTriples, dif_pos hmem, vertexCoordinate_eq_frameVertexRatio g _ (by simp; omega)
      (Finset.mem_filter.1 hmem).2]
    rfl
  obtain ⟨κ, hκ, hturn⟩ := frameMatrix_rotateFrames hgen hm
  rw [projFrame_mk g hm hgen, projFrame_mk (fun i => g (1 + i)) hm hgen', projFrameOf,
    dif_pos (det_frameMatrix_ne_zero hgen'), projFrameOf, dif_pos (det_frameMatrix_ne_zero hgen),
    matrixClass, ← map_inv, ← map_mul]
  refine frameMatrix_eq_smul (κ := κ) ?_ hm
  simp only [Units.val_mul, Matrix.coe_units_inv]
  show frameMatrix (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) * (frameMatrix g')⁻¹ =
    κ • turnMatrix (tripleTable fun i => (g i : Flag K m))
  rw [hrot, hturn, Matrix.smul_mul, Matrix.mul_assoc (turnMatrix _) (frameMatrix g'),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_frameMatrix_ne_zero hgen)), Matrix.mul_one]
  congr 1
  ext i j
  simp [turnMatrix, htab]

/-- **The matrix of a crossing followed by a turn.** -/
theorem projFrame_rotate_mul_crossClass {S : Fin 3 → Flag K m} (hS : IsGenericTriple S)
    (hm : 0 < m) {ξ : ℕ → K} (hξ : ∀ a, 0 < a → a < m → ξ a ≠ 0) :
    projFrame (fun i => S (1 + i)) * (projFrame S)⁻¹ * crossClass ξ =
      matrixClass ((turnMatrix (tripleTable S) : Matrix (Fin m) (Fin m) K) * crossMatrix ξ)
        (by
          rw [det_mul]
          exact mul_ne_zero (det_turnMatrix_ne_zero (isFullTable_tripleTable hS))
            (det_crossMatrix_ne_zero hξ)) := by
  rw [projFrame_rotate hS hm, crossClass, dif_pos (det_crossMatrix_ne_zero hξ), matrixClass,
    matrixClass, ← map_mul]
  exact congrArg _ (Units.ext rfl)

/-- **A crossing and a turn**, for the triple of the side that is reached. -/
theorem isTriangularClass_turn_mul_crossClass {S : Fin 3 → Flag K m} (hS : IsGenericTriple S)
    (hm : 0 < m) {ξ : ℕ → K} (hξ : ∀ a, 0 < a → a < m → ξ a ≠ 0) :
    IsTriangularClass (projFrame (fun i => S (1 + i)) * (projFrame S)⁻¹ * crossClass ξ)
      (stepDiagonal (fun a => vertexCoordinate S a.1) ξ 1) := by
  set r := extendTriples fun a : TripleIndex m => vertexCoordinate S a.1
  have hr : ∀ a b c, a + b + c + 3 = m → r (a + 1) (b + 1) (c + 1) ≠ 0 := fun a b c _ =>
    extendTriples_ne_zero (vertexCoordinate_ne_zero hS) _ _ _
  obtain ⟨c, hc, htri, hdiag⟩ := exists_turn_mul_crossMatrix hr ξ hm
  have hrw : (fun a : TripleIndex m => r (a.1 0) (a.1 1) (a.1 2)) =
      fun a : TripleIndex m => vertexCoordinate S a.1 := funext fun a => by
    have e : ![a.1 0, a.1 1, a.1 2] = a.1 := funext fun i => by fin_cases i <;> rfl
    simp only [r, extendTriples, e, dif_pos a.2]
  rw [hrw] at hdiag
  set U : Matrix (Fin m) (Fin m) K := turnMatrix (tableFactor m r) * crossMatrix ξ with hUdef
  set d := stepDiagonal (fun a : TripleIndex m => vertexCoordinate S a.1) ξ 1
  have hd : ∀ i, d i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun n hn =>
    mul_ne_zero (hξ _ n.succ_pos (by have := Finset.mem_range.1 hn; omega))
      (levelProduct_ne_zero (vertexCoordinate_ne_zero hS) _ _)
  have hU : (c⁻¹ • U).IsUpperTriangular := fun i j hij => by
    rw [Matrix.smul_apply, htri hij, smul_zero]
  have hUd : ∀ i, (c⁻¹ • U) i i = d i := fun i => by
    rw [Matrix.smul_apply, hdiag, smul_eq_mul, inv_mul_cancel_left₀ hc]
  have hdet : (c⁻¹ • U).det ≠ 0 := by
    rw [det_of_isUpperTriangular hU, Finset.prod_ne_zero_iff]
    exact fun i _ => hUd i ▸ hd i
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, hU, ?_, hUd⟩
  rw [projFrame_rotate_mul_crossClass hS hm hξ]
  exact frameMatrix_eq_smul (κ := c⁻¹) rfl hm

variable {F : Type*} {G : F → Fin 3 → Flag K m}

/-- **One step round a corner.** Crossing a side `q` with the edge functions `ξ` to the side `l` of
`g` and turning there to the side `l + 1` is, in the frames of `q` and `(g, l + 1)`, upper
triangular, with the levels at the corner `l + 1` of `g` on the diagonal. -/
theorem isTriangularClass_step (hG : ∀ f, IsGenericTriple (G f)) (hm : 0 < m) (q : F × Fin 3)
    (g : F) (l : Fin 3) {ξ : ℕ → K} (hξ : ∀ a, 0 < a → a < m → ξ a ≠ 0) :
    IsTriangularClass (projFrame (sideTriple G (g, l + 1)) *
        crossingElement (sideTriple G q) (sideTriple G (g, l)) ξ * (projFrame (sideTriple G q))⁻¹)
      (stepDiagonal (fun a => vertexCoordinate (G g) a.1) ξ (l + 1)) := by
  have h := isTriangularClass_turn_mul_crossClass ((hG g).rotate l) hm hξ
  have e : sideTriple G (g, l + 1) = fun i => G g (l + (1 + i)) :=
    funext fun i => congrArg (G g) (add_assoc l 1 i)
  have e1 :
      stepDiagonal (fun a : TripleIndex m => vertexCoordinate (fun i => G g (l + i)) a.1) ξ 1 =
      stepDiagonal (fun a => vertexCoordinate (G g) a.1) ξ (l + 1) := by
    funext i
    exact Finset.prod_congr rfl fun n _ => by rw [levelProduct_rotate]
  rw [e, crossingElement]
  rw [e1] at h
  convert h using 1
  group

/-- The product of the first `n` crossings of a chain, the later ones on the left. -/
def chainProduct (A : ℕ → PGL(m, K)) : ℕ → PGL(m, K)
  | 0 => 1
  | n + 1 => A n * chainProduct A n

/-- **The product along a chain of steps round a marked point** is upper triangular in the frames
of its ends; the diagonal is the product of those of the steps. -/
theorem isTriangularClass_chainProduct (hG : ∀ f, IsGenericTriple (G f)) (hm : 0 < m)
    {q q' : ℕ → F × Fin 3} (hq : ∀ t, q (t + 1) = ((q' t).1, (q' t).2 + 1)) {ξ : ℕ → ℕ → K}
    (hξ : ∀ t a, 0 < a → a < m → ξ t a ≠ 0) (n : ℕ) :
    IsTriangularClass (projFrame (sideTriple G (q n)) *
        chainProduct (fun t => crossingElement (sideTriple G (q t)) (sideTriple G (q' t)) (ξ t)) n *
        (projFrame (sideTriple G (q 0)))⁻¹)
      fun i => ∏ t ∈ Finset.range n,
        stepDiagonal (fun a => vertexCoordinate (G (q' t).1) a.1) (ξ t) ((q' t).2 + 1) i := by
  induction n with
  | zero =>
    simp only [chainProduct, mul_one, mul_inv_cancel, Finset.range_zero, Finset.prod_empty]
    exact isTriangularClass_one
  | succ n ih =>
    have h := (isTriangularClass_step hG hm (q n) (q' n).1 (q' n).2 (hξ n)).mul ih
    rw [← hq n] at h
    convert h using 1
    · simp only [chainProduct, Prod.mk.eta]
      group
    · funext i
      rw [Finset.prod_range_succ, mul_comm]

end GarsideBaxter.DonaldsonThomas
