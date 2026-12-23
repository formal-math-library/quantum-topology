/-
Neumann–Zagier data with other quad types.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Renumber

/-!
# Neumann–Zagier data with other quad types

In each tetrahedron of a triangulation the quad type singles out the pair of opposite edges with the
parameter `z`.  Turned quad types give another datum of the same triangulation, with the parameters
`z''` in place of `z`; two turns give the third pair.

## Main results

* `FurtherTheory.QuadType.hasNeumannZagierRows_turnOn`: the turned matrices.
* `FurtherTheory.QuadType.withQuadTypes`: the turned datum.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift shift_spec)

namespace FurtherTheory.QuadType

/-- The quad types turned on the tetrahedra of `s`, so that there the pair of edges with parameter
`z''` takes the place of that with parameter `z`. -/
@[reducible] def turnOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι) : Fin 3 :=
  if t ∈ s then 2 else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Neumann–Zagier matrices with the quad types turned on `s`. -/
theorem hasNeumannZagierRows_turnOn {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (s : Finset ι) {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ} {ν : ι → ℤ}
    (h : T.HasNeumannZagierRows tet L A B ν) :
    (T.relabel 1 fun t => shift (turnOn s (tet.symm t))).HasNeumannZagierRows tet
      (L.relabel 1 fun t => shift (turnOn s (tet.symm t)))
      (Matrix.of fun i j => if j ∈ s then B i j - A i j else A i j)
      (Matrix.of fun i j => if j ∈ s then -A i j else B i j)
      fun i => ν i - ∑ j, if j ∈ s then A i j else 0 := by
  obtain ⟨e, i₀, h⟩ := h
  refine ⟨e.trans (T.relabelEdge 1 _), i₀, fun i =>
    ⟨fun hi => ⟨fun j => ?_, ?_⟩, fun hi => ⟨fun j => ?_, ?_⟩⟩⟩
  · obtain ⟨hA, hB⟩ := ((h i).1 hi).1 j
    simp only [Equiv.trans_apply, edgeCount_turn, Matrix.of_apply, hA, hB]
    by_cases hj : j ∈ s <;> simp [turnOn, hj]
  · simp only [Equiv.trans_apply, edgeCount_turn, ((h i).1 hi).2, ← tet.sum_comp fun t =>
      (T.edgeCount (e i) t _ : ℤ), sub_sub, ← sum_add_distrib, (((h i).1 hi).1 _).1]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s <;> simp [turnOn, hj]
  · obtain ⟨hA, hB⟩ := ((h i).2 hi).1 j
    simp only [cornerCount_turn, Matrix.of_apply, hA, hB]
    by_cases hj : j ∈ s <;> simp [turnOn, hj]
  · simp only [cornerCount_turn, ((h i).2 hi).2, ← tet.sum_comp fun t => L.cornerCount t _,
      (((h i).2 hi).1 _).1]
    rw [← neg_eq_iff_eq_neg, neg_sub, sub_neg_eq_add, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s <;> simp [turnOn, hj]

/-- The monomial of a turned shape. -/
theorem zpow_mul_zpow_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (a b : ℤ) :
    (1 - 1 / z) ^ (b - a) * (1 - 1 / (1 - 1 / z)) ^ (-a) =
      z ^ a * (1 - 1 / z) ^ b * (-1) ^ a := by
  have h0 := h.1
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 h.2
  have hu : 1 - 1 / z ≠ 0 := (edgeParameters_ne h 2).1
  have e : (1 - 1 / z) * (1 - 1 / (1 - 1 / z)) = (-z)⁻¹ := by field_simp; ring
  rw [show b - a = b + -a from sub_eq_add_neg b a, zpow_add₀ hu, mul_assoc, ← mul_zpow, e,
    inv_zpow', neg_neg, neg_eq_neg_one_mul, mul_zpow]
  ring

/-- The datum with **other quad types**: in the tetrahedra of `s` the pair of edges with the
parameter `z''` takes the place of the pair with the parameter `z`. -/
def withQuadTypes (D : NeumannZagierDatum ι) (s : Finset ι) : NeumannZagierDatum ι where
  A := Matrix.of fun i j => if j ∈ s then D.B i j - D.A i j else D.A i j
  B := Matrix.of fun i j => if j ∈ s then -D.A i j else D.B i j
  ν i := D.ν i - ∑ j, if j ∈ s then D.A i j else 0
  z j := if j ∈ s then 1 - 1 / D.z j else D.z j
  f j := if j ∈ s then D.f'' j else D.f j
  f'' j := if j ∈ s then 1 - D.f j - D.f'' j else D.f'' j
  attached :=
    let ⟨M, _, T, tet, L, hT, hL, h⟩ := D.attached
    ⟨M, _, T.relabel 1 fun t => shift (turnOn s (tet.symm t)), tet, L.relabel 1 _,
      hT.relabel (e := 1) fun _ => (shift_spec _).1,
      isPeripheralCurve_relabel (fun _ => (shift_spec _).1) hL, hasNeumannZagierRows_turnOn s h⟩
  z_ne j := by
    split_ifs
    · exact edgeParameters_ne (D.z_ne j) 2
    · exact D.z_ne j
  equation i := by
    have e (j : ι) : (if j ∈ s then 1 - 1 / D.z j else D.z j) ^
          (if j ∈ s then D.B i j - D.A i j else D.A i j) *
        (1 - 1 / if j ∈ s then 1 - 1 / D.z j else D.z j) ^
          (if j ∈ s then -D.A i j else D.B i j) =
        D.z j ^ D.A i j * (1 - 1 / D.z j) ^ D.B i j * (-1) ^ if j ∈ s then D.A i j else 0 := by
      by_cases hj : j ∈ s
      · simpa only [if_pos hj] using zpow_mul_zpow_turn (D.z_ne j) (D.A i j) (D.B i j)
      · simp [hj]
    have hp (u : Finset ι) (g : ι → ℤ) : ∏ j ∈ u, (-1 : ℂ) ^ g j = (-1) ^ ∑ j ∈ u, g j := by
      induction u using Finset.cons_induction with
      | empty => simp
      | cons t u ht ih => rw [prod_cons, sum_cons, ih, zpow_add₀ (by simp)]
    simp only [Matrix.of_apply, e, prod_mul_distrib, D.equation i, hp]
    rw [sub_eq_add_neg, zpow_add₀ (by simp), zpow_neg, ← inv_zpow, inv_neg_one]
  flattening := by
    funext i
    have hi := congrFun D.flattening i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← hi, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s
    · simp only [if_pos hj]
      ring
    · simp [hj]

end FurtherTheory.QuadType

end
