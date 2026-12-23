/-
The series of the weights of a completed sum of chord diagrams for a structure tensor.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.Jacobi.TensorColours.ConnectedSum
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The weight series with a representation for every circle

The series of a completed sum of chord diagrams has at `hᵈ` the weight of the term of degree `d`
times `zᵈ`.  If only scalars commute with the matrices of every circle it turns connected sums
into products, and it gives the powers of the diagram with one chord as powers of the Casimir
scalar.

## Main definitions and results

* `Jacobi.tensorSeries`
* `Jacobi.tensorSeries_connectedSum`, `Jacobi.tensorSeries_foldr_connectedSum`
* `Jacobi.tensorChordWeight_theta_pow`
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {p : ℕ}
  {f : ι → ι → ι → K} (hf : IsStructureTensor f) {J : Fin p → Type*} [∀ s, Fintype (J s)]
  [∀ s, DecidableEq (J s)] {X : ∀ s, ι → Matrix (J s) (J s) K} (hX : IsTensorFamily f X) (z : K)

/-- The series of the weights of the terms of a completed sum, scaled by powers of `z`. -/
def tensorSeries : ChordDiagram.Space.Completed K p →ₗ[K] PowerSeries K where
  toFun x := PowerSeries.mk fun n => z ^ n * tensorChordWeight hf hX (x.term n)
  map_add' x y := by
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_add,
      ← map_add]
    rfl
  map_smul' a x := by
    ext n
    rw [RingHom.id_apply, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_eq_mul,
      mul_left_comm, ← smul_eq_mul (a := a), ← map_smul]
    rfl

/-- The coefficients of the weight series. -/
theorem coeff_tensorSeries (x : ChordDiagram.Space.Completed K p) (n : ℕ) :
    PowerSeries.coeff n (tensorSeries hf hX z x) = z ^ n * tensorChordWeight hf hX (x.term n) :=
  (PowerSeries.coeff_mk n fun k => z ^ k * tensorChordWeight hf hX (x.term k) :)

/-- The weight series turns a connected sum into a product. -/
theorem tensorSeries_connectedSum (i : Fin p)
    (hsc : ∀ Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1)
    (a : ChordDiagram.Space.Completed K 1) (x : ChordDiagram.Space.Completed K p) :
    PowerSeries.C (Fintype.card (J i) : K) *
        tensorSeries hf hX z (ChordDiagram.Space.Completed.connectedSum i a x) =
      tensorSeries hf (hX.single i) z a * tensorSeries hf hX z x := by
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, coeff_tensorSeries,
    ChordDiagram.Space.Completed.term, ChordDiagram.Space.Completed.connectedSum_apply, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [coeff_tensorSeries, coeff_tensorSeries, ← Finset.mem_antidiagonal.1 hq, pow_add,
    mul_left_comm, tensorChordWeight_connectedSum hf hX i hsc]
  simp only [ChordDiagram.Space.Completed.term]
  ring

/-- The weight series of connected sums along all circles of a list. -/
theorem tensorSeries_foldr_connectedSum (hd : ∀ i, (Fintype.card (J i) : K) ≠ 0)
    (hsc : ∀ i Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1) (l : List (Fin p))
    (a : Fin p → ChordDiagram.Space.Completed K 1) (x : ChordDiagram.Space.Completed K p) :
    tensorSeries hf hX z
        (l.foldr (fun i y => ChordDiagram.Space.Completed.connectedSum i (a i) y) x) =
      (l.map fun i =>
          PowerSeries.C (Fintype.card (J i) : K)⁻¹ * tensorSeries hf (hX.single i) z (a i)).prod *
        tensorSeries hf hX z x := by
  induction l with
  | nil => rw [List.foldr_nil, List.map_nil, List.prod_nil, one_mul]
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc, ← ih, mul_assoc,
      ← tensorSeries_connectedSum hf hX z i (hsc i), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hd i),
      map_one, one_mul]

section OneCircle

variable {N : Type*} [Fintype N] [DecidableEq N] {Y : ι → Matrix N N K}
  (hY : IsTensorFamily f (S := Fin 1) (J := fun _ => N) fun _ => Y)

/-- The weight of the circle without chords is the dimension. -/
theorem tensorChordWeight_one : tensorChordWeight hf hY 1 = (Fintype.card N : K) := by
  rw [ChordDiagram.Space.one_eq_of,
    tensorChordWeight_of hf hY isCode_empty (show (flat fun _ : Fin 1 => []).toFinset = ∅ by rfl),
    Fintype.sum_unique, Fin.prod_univ_one]
  simp [stateFamily, Matrix.trace_one]

/-- The weight of a power of the diagram with one chord, if the Casimir element is the scalar
`c`. -/
theorem tensorChordWeight_theta_pow (hn : (Fintype.card N : K) ≠ 0) {c : K}
    (hc : ∑ a, Y a * Y a = c • 1) (hsc : ∀ Q, (∀ b, Commute Q (Y b)) → ∃ r : K, Q = r • 1)
    (k : ℕ) :
    tensorChordWeight hf hY
        (ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide)) ^ k) =
      (Fintype.card N : K) * c ^ k := by
  set θ : ChordDiagram.Space K 1 := ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide))
  have h1 : tensorChordWeight hf hY θ = (Fintype.card N : K) * c := by
    rw [tensorChordWeight_of hf hY _ (show (flat ![[0, 0]]).toFinset = {0} by decide)]
    have e : ∀ σ : ({0} : Finset ℕ) → ι,
        (stateFamily (fun _ : Fin 1 => Y) ![[0, 0]] σ 0).prod =
          Y (σ ⟨0, by simp⟩) * Y (σ ⟨0, by simp⟩) := fun σ => by
      simp [stateFamily]
    simp only [Fin.prod_univ_one, e]
    rw [← Equiv.sum_comp (Equiv.funUnique ({0} : Finset ℕ) (ι)).symm, ← Matrix.trace_sum,
      show ∑ a, Y ((Equiv.funUnique ({0} : Finset ℕ) (ι)).symm a ⟨0, by simp⟩) *
        Y ((Equiv.funUnique ({0} : Finset ℕ) (ι)).symm a ⟨0, by simp⟩) = c • 1 from
          (Finset.sum_congr rfl fun a _ => by simp).trans hc,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  induction k with
  | zero => rw [pow_zero, tensorChordWeight_one hf hY, pow_zero, mul_one]
  | succ k ih =>
    refine mul_left_cancel₀ hn ?_
    rw [pow_succ', ChordDiagram.Space.mul_eq_connectedSum,
      tensorChordWeight_connectedSum hf hY 0 hsc]
    change tensorChordWeight hf hY θ * _ = _
    rw [h1, ih, pow_succ]
    ring

end OneCircle

end Jacobi

end
