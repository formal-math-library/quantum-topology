/-
A neighbouring band on the diagram of the knot of Hayden and Sundberg gives no unlink.
-/
import Canon.Diagram.FoxColouring
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.PlanarTable
import Mathlib.Algebra.BigOperators.Fin

/-!
# A short band that does not give an unlink

The band between the arcs at the darts `(3, 2)` and `(7, 1)` of the diagram of seventeen crossings
keeps it a diagram of two components in the plane, but its result has only three Fox colourings
modulo three, where the unlink of two components has nine.

## Main results

* `KhovanovStudies.HaydenSundberg.numFoxColourings_variantPD_le`: at most three colourings.

This file contains lemmas and auxiliary definitions only.
-/

open Diagram

noncomputable section

namespace KhovanovStudies.HaydenSundberg

/-- The arcs after the neighbouring band. -/
def variantArcs : Fin 17 → ZMod 4 → Fin 17 × ZMod 4 :=
  ![
    ![(5, 1), (9, 1), (12, 3), (8, 3)], ![(10, 3), (13, 3), (5, 3), (14, 3)],
    ![(16, 2), (6, 1), (10, 1), (7, 2)], ![(16, 3), (3, 2), (3, 1), (16, 0)],
    ![(11, 3), (7, 3), (10, 0), (14, 2)], ![(9, 2), (0, 0), (14, 0), (1, 2)],
    ![(13, 1), (2, 1), (12, 0), (9, 0)], ![(11, 2), (15, 0), (2, 3), (4, 1)],
    ![(15, 2), (11, 0), (14, 1), (0, 3)], ![(6, 3), (0, 1), (5, 0), (13, 2)],
    ![(4, 2), (2, 2), (13, 0), (1, 0)], ![(8, 1), (15, 1), (7, 0), (4, 0)],
    ![(6, 2), (16, 1), (15, 3), (0, 2)], ![(10, 2), (6, 0), (9, 3), (1, 1)],
    ![(5, 2), (8, 2), (4, 3), (1, 3)], ![(7, 1), (11, 1), (8, 0), (12, 2)],
    ![(3, 3), (12, 1), (2, 0), (3, 0)]]

/-- The diagram after the neighbouring band. -/
def variantPD : PD :=
  haveI : Fact (IsPlanarPairing fun x : Fin 17 × ZMod 4 => variantArcs x.1 x.2) :=
    ⟨isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        22, 38, 48, 32, 40, 52, 20, 56, 67, 26, 42, 31, 64, 15, 14, 65, 44, 28, 41, 59, 39, 1,
        57, 7, 54, 10, 49, 37, 47, 61, 8, 18, 63, 45, 58, 0, 24, 2, 21, 55, 19, 11, 53, 5, 34,
        62, 29, 17, 27, 66, 60, 3, 43, 25, 36, 6, 23, 35, 16, 4, 30, 46, 33, 51, 12, 50, 9, 13] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel) (![0, 5, 6, 16, 14, 0, 9, 11, 0, 0, 1, 8, 0, 9, 5, 8, 12] : Fin 17 → Fin 17)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨17, fun x => variantArcs x.1 x.2, by decide +kernel, by decide +kernel,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- A step along an arc of a Fox colouring towards its first dart. -/
def variantStep (x : Fin 17 × ZMod 4) : Fin 17 × ZMod 4 :=
  let j := ([
      0, 1, 2, 1, 4, 5, 23, 5, 8, 9, 41, 9, 67, 13, 13, 13, 16, 17, 18, 17, 20, 0, 22, 21, 53,
      9, 26, 25, 28, 31, 11, 17, 32, 35, 57, 3, 27, 1, 20, 37, 18, 43, 42, 4, 33, 47, 28, 16,
      26, 51, 63, 2, 42, 55, 39, 5, 22, 59, 19, 7, 29, 45, 32, 61, 15, 49, 8, 65] : List ℕ).getD (PD.dartNumber x) 0
  (Fin.ofNat 17 (j / 4), ((j % 4 : ℕ) : ZMod 4))

/-- The arc of a Fox colouring through a dart. -/
def variantClass (x : Fin 17 × ZMod 4) : Fin 17 :=
  Fin.ofNat 17 (([
      0, 1, 2, 1, 3, 4, 0, 4, 5, 6, 3, 6, 2, 7, 7, 7, 8, 9, 10, 9, 11, 0, 12, 0, 4, 6, 13, 6,
      14, 9, 6, 9, 15, 1, 4, 1, 6, 1, 11, 1, 10, 3, 16, 3, 1, 8, 14, 8, 13, 2, 8, 2, 16, 4, 1,
      4, 12, 4, 9, 4, 9, 8, 15, 8, 7, 2, 5, 2] : List ℕ).getD (PD.dartNumber x) 0)

/-- The combinations of the seventeen rules that compare each arc with the first one. -/
def variantCombination : Fin 17 → Fin 17 → ZMod 3 :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 1, 0],
    ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 2, 0],
    ![1, 0, 0, 0, 2, 1, 1, 0, 1, 2, 1, 0, 2, 2, 2, 2, 0],
    ![2, 1, 0, 0, 1, 2, 2, 0, 2, 1, 2, 0, 1, 1, 1, 1, 0],
    ![2, 2, 1, 0, 0, 1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 0],
    ![0, 1, 0, 0, 1, 1, 0, 2, 2, 2, 2, 1, 0, 1, 2, 1, 0],
    ![1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 2, 0],
    ![1, 1, 0, 0, 1, 0, 1, 2, 0, 0, 2, 1, 2, 1, 0, 0, 0],
    ![1, 2, 0, 0, 2, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 0, 0],
    ![1, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 1, 2, 2, 0, 2, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 0, 1, 0, 0, 2, 2, 0],
    ![1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 1, 0, 1, 0],
    ![2, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 0, 2, 1, 0],
    ![1, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 0, 2, 1, 2, 1, 0]]

/-- The first dart of an arc. -/
def variantRep : Fin 17 → Fin 17 × ZMod 4 :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1), (4, 2), (5, 0), (5, 2), (6, 2), (7, 0), (8, 0), (10, 2)]

/-- The rule at a crossing, as a combination of the arcs. -/
def variantRule (k e : Fin 17) : ZMod 3 :=
  (if variantClass (k, 0) = e then 1 else 0) + (if variantClass (k, 2) = e then 1 else 0) -
    2 * (if variantClass (k, 1) = e then 1 else 0)

/-- **The neighbouring band leaves at most three Fox colourings modulo three.** -/
theorem numFoxColourings_variantPD_le : variantPD.numFoxColourings 3 ≤ 3 := by
  have hstep : ∀ x, variantStep x = x ∨ variantStep x = variantPD.edge x ∨
      (variantPD.isOver (variantStep x) = true ∧ x = variantPD.opp (variantStep x)) := by
    unfold variantPD
    decide +kernel
  have hrep : ∀ x, variantStep^[5] x = variantRep (variantClass x) := by decide +kernel
  have hcomb : ∀ j e, ∑ k, variantCombination j k * variantRule k e =
      (if j = e then 1 else 0) - (if (0 : Fin 17) = e then 1 else 0) := by decide +kernel
  have hunder : ∀ k : Fin 17, variantPD.isOver (k, 0) = false := by
    unfold variantPD
    decide +kernel
  have key : ∀ (c : variantPD.FoxColouring 3) x,
      c.dart x = c.dart (variantRep 0) := by
    intro c x
    have hiter : ∀ (n : ℕ) y, c.dart (variantStep^[n] y) = c.dart y := by
      intro n
      induction n with
      | zero => exact fun y => rfl
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply, ih]
        rcases hstep y with h | h | ⟨ho, hy⟩
        · rw [h]
        · rw [h]; exact c.dart_edge y
        · exact ((congrArg c.dart hy).trans (c.dart_opp _ ho)).symm
    have hw : ∀ y, c.dart y = c.dart (variantRep (variantClass y)) := fun y =>
      (hiter 5 y).symm.trans (congrArg c.dart (hrep y))
    have hrule : ∀ k, ∑ e, variantRule k e * c.dart (variantRep e) = 0 := by
      intro k
      simp only [variantRule, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact ((congrArg₂ (fun a b : ZMod 3 => a - 2 * b)
        (congrArg₂ (· + ·) (hw (k, 0)) (hw (k, 2))) (hw (k, 1))).symm.trans
          (sub_eq_zero.2 (c.dart_add (k, 0) (hunder k))))
    have h : ∑ e, (∑ k, variantCombination (variantClass x) k * variantRule k e) *
        c.dart (variantRep e) = 0 := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, hrule k, mul_zero]
    simp only [hcomb, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact (hw x).trans (sub_eq_zero.1 h)
  calc variantPD.numFoxColourings 3 ≤ Nat.card (ZMod 3) :=
        Nat.card_le_card_of_injective (fun c : variantPD.FoxColouring 3 => c.dart (variantRep 0))
          fun a b hab => PD.FoxColouring.ext
            (funext fun x => (key a x).trans (hab.trans (key b x).symm))
            (funext fun i => Fin.elim0 i)
    _ = 3 := Nat.card_zmod 3

end KhovanovStudies.HaydenSundberg
