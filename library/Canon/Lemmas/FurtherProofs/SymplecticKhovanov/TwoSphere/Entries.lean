/-
The matrices of the slice for two points.
-/
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Conjugation.Mirror
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootValues

/-!
# The slice for two points

For two points the slice consists of the matrices of trace zero with two rows, and its fibre over
the points `-1` and `1` of those with determinant `-1`.

## Main definitions

* `SeidelSmith.entry i j`: an entry of the matrix.
* `SeidelSmith.ofEntries`: the matrix with given entries.

## Main results

* `SeidelSmith.mem_fibre_one_iff`: the equation of the fibre.
* `SeidelSmith.mirror_one_eq_iff`: the Hermitian matrices are their own mirror images.
* `SeidelSmith.rootValue_one`: the values at the roots.
-/

open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith SymplecticKhovanov Polynomial
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace SeidelSmith

/-- An entry of a matrix of the slice for two points. -/
def entry (i j : Fin 2) : Slice 1 →L[ℂ] ℂ :=
  (EuclideanSpace.proj ((0 : Fin 1), i, j)).comp (sliceDirection 1).subtypeL

/-- The entries are coordinates of the slice. -/
theorem entry_apply (i j : Fin 2) (y : Slice 1) : entry i j y = y.1 (0, i, j) := rfl

/-- The trace is zero. -/
theorem entry_one_one (y : Slice 1) : entry 1 1 y = -entry 0 0 y :=
  eq_neg_of_add_eq_zero_right (y.2 0 rfl)

/-- The matrix with the entries `p.1` and `p.2.1` off the diagonal and `p.2.2` on it. -/
def ofEntries : (ℂ × ℂ × ℂ) →L[ℂ] Slice 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨WithLp.toLp 2 fun q => !![p.2.2, p.1; p.2.1, -p.2.2] q.2.1 q.2.2,
        fun i _ => add_neg_cancel p.2.2⟩
      map_add' := fun p q => Subtype.ext <| PiLp.ext fun k => by
        have h : !![(p + q).2.2, (p + q).1; (p + q).2.1, -(p + q).2.2] =
            !![p.2.2, p.1; p.2.1, -p.2.2] + !![q.2.2, q.1; q.2.1, -q.2.2] := by
          simp [add_comm]
        exact congrFun (congrFun h k.2.1) k.2.2
      map_smul' := fun c p => Subtype.ext <| PiLp.ext fun k => by
        have h : !![(c • p).2.2, (c • p).1; (c • p).2.1, -(c • p).2.2] =
            c • !![p.2.2, p.1; p.2.1, -p.2.2] := by
          simp
        exact congrFun (congrFun h k.2.1) k.2.2 }

/-- The first entry off the diagonal. -/
@[simp]
theorem entry_zero_one_ofEntries (p : ℂ × ℂ × ℂ) : entry 0 1 (ofEntries p) = p.1 := rfl

/-- The second entry off the diagonal. -/
@[simp]
theorem entry_one_zero_ofEntries (p : ℂ × ℂ × ℂ) : entry 1 0 (ofEntries p) = p.2.1 := rfl

/-- The diagonal entry. -/
@[simp]
theorem entry_zero_zero_ofEntries (p : ℂ × ℂ × ℂ) : entry 0 0 (ofEntries p) = p.2.2 := rfl

/-- Three entries determine the matrix. -/
theorem slice_one_ext {y z : Slice 1} (h₁ : entry 0 1 y = entry 0 1 z)
    (h₂ : entry 1 0 y = entry 1 0 z) (h₃ : entry 0 0 y = entry 0 0 z) : y = z := by
  refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
  obtain rfl := Subsingleton.elim i 0
  have h4 : entry 1 1 y = entry 1 1 z := by rw [entry_one_one, entry_one_one, h₃]
  fin_cases a <;> fin_cases b
  exacts [h₃, h₁, h₂, h4]

/-- The inner product. -/
theorem inner_slice_one (y z : Slice 1) : ⟪y, z⟫_ℂ = conj (entry 0 1 y) * entry 0 1 z +
    conj (entry 1 0 y) * entry 1 0 z + 2 * (conj (entry 0 0 y) * entry 0 0 z) := by
  have h1 := entry_one_one y
  have h2 := entry_one_one z
  rw [entry_apply, entry_apply] at h1 h2
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, RCLike.inner_apply, h1, h2, map_neg, entry_apply]
  ring

/-- The polynomial of a matrix. -/
theorem blockPolynomial_one (y : Slice 1) : blockPolynomial y =
    !![X - C (entry 0 0 y), -C (entry 0 1 y); -C (entry 1 0 y), X + C (entry 0 0 y)] := by
  have h : ∀ a b, tail y a b = C (entry a b y) := fun a b => by
    change ∑ i : Fin 1, monomial (1 - 1 - i.val) (y.1 (i, a, b)) = _
    simp [entry_apply]
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;> simp [blockPolynomial, h, entry_one_one]

/-- The two points. -/
theorem symmetricPoints_one : (fun k => (symmetricPoints 1 k : ℂ)) = ![-1, 1] := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [symmetricPoints]

/-- **The equation of the fibre** over the points `-1` and `1`. -/
theorem mem_fibre_one_iff {y : Slice 1} : y ∈ fibre 1 (fun k => (symmetricPoints 1 k : ℂ)) ↔
    entry 0 1 y * entry 1 0 y = 1 - entry 0 0 y ^ 2 := by
  change (sliceMatrix y).charpoly = _ ↔ _
  have h : ∏ k : Fin (2 * 1), (X - C ((symmetricPoints 1 k : ℂ) -
      (∑ j, (symmetricPoints 1 j : ℂ)) / (2 * (1 : ℕ)))) = X ^ 2 - 1 := by
    have h1 : ∀ k, (symmetricPoints 1 k : ℂ) = (![-1, 1] : Fin 2 → ℂ) k :=
      congrFun symmetricPoints_one
    simp only [h1]
    change ∏ k : Fin 2, (X - C ((![-1, 1] : Fin 2 → ℂ) k -
      (∑ j : Fin 2, (![-1, 1] : Fin 2 → ℂ) j) / (2 * (1 : ℕ)))) = _
    simp [Fin.prod_univ_two]
    ring
  rw [h, charpoly_sliceMatrix, blockPolynomial_one, Matrix.det_fin_two_of]
  have h2 : (X - C (entry 0 0 y)) * (X + C (entry 0 0 y)) - -C (entry 0 1 y) * -C (entry 1 0 y) =
      X ^ 2 - C (entry 0 0 y ^ 2 + entry 0 1 y * entry 1 0 y) := by
    rw [C_add, C_mul, C_pow]
    ring
  rw [h2, sub_right_inj, ← C_1, C_inj]
  constructor <;> intro h3 <;> linear_combination h3

/-- The matrices that are their own mirror images. -/
theorem mirror_one_eq_iff {y : Slice 1} : mirror 1 y = y ↔
    entry 1 0 y = conj (entry 0 1 y) ∧ (entry 0 0 y).im = 0 := by
  have h1 : entry 0 1 (mirror 1 y) = conj (entry 1 0 y) := by
    simp [entry_apply, mirror_apply]
  have h2 : entry 1 0 (mirror 1 y) = conj (entry 0 1 y) := by
    simp [entry_apply, mirror_apply]
  have h3 : entry 0 0 (mirror 1 y) = conj (entry 0 0 y) := by
    have := entry_one_one y
    rw [entry_apply] at this
    simp [entry_apply, mirror_apply, this]
  rw [← Complex.conj_eq_iff_im, ← h3, ← h2]
  refine ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h => slice_one_ext ?_ h.1.symm h.2⟩
  rw [h1, h.1, h2, Complex.conj_conj]

/-- The value at the first root. -/
theorem rootValue_one (y : Slice 1) : rootValue (fun k => (symmetricPoints 1 k : ℂ)) y 0 =
    !![-1 - entry 0 0 y, -entry 0 1 y; -entry 1 0 y, -1 + entry 0 0 y] := by
  have h : centred (fun k => (symmetricPoints 1 k : ℂ)) 0 = -1 := by
    rw [symmetricPoints_one]
    change -1 - (∑ j : Fin 2, (![-1, 1] : Fin 2 → ℂ) j) / (2 * (1 : ℕ)) = _
    simp
  rw [rootValue, h, value, blockPolynomial_one]
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;> simp

end SeidelSmith
