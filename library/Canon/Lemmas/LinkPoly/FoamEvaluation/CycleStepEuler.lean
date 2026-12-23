/-
The bichrome surfaces and the degree of cycle steps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.PigmentLegs
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamDegree

/-!
# The bichrome surfaces of cycle steps

The surface that parts two pigments, one moved round the cycle and one not, has twice its Euler
characteristic equal to two less the legs of the cycle that part them.  A leg parts as many such
pairs as follow from the flows of the first web along the two sides next to it, so the sum over
all pairs, and with it the degree of the step, does not depend on the colouring.

* `GlFoam.IsCycleStep.eulerChar_bichrome`: by sides and corners.
* `GlFoam.IsCycleStep.two_mul_eulerChar_bichrome`: by legs.
* `GlFoam.IsCycleStep.two_mul_sum_eulerChar`, `GlFoam.IsCycleStep.hasWeightDegree`: the degree.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {left : Bool}

namespace IsCycleStep

variable {N : ℕ} (h : IsCycleStep Γ Γ' m P left) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (c : Colouring N h.foam)

open Classical in
/-- **The bichrome surfaces of a cycle step.** -/
theorem eulerChar_bichrome (i j : Fin N) :
    eulerChar (h.slab D).vertex (c.bichrome i j) =
      if (i ∈ c.1 h.membraneFacet ↔ j ∈ c.1 h.membraneFacet) then 0 else
        1 + ((Γ.bichromePairs ((h.slab D).bottomPigments c) i j ∩ polygonSides P).card : ℤ) -
          (Finset.univ.filter fun k => P k ∈ pairEnds
            (Γ.bichromePairs ((h.slab D).bottomPigments c) i j)).card := by
  show eulerChar (polygonVertex Γ Γ' P h.centre) (c.bichrome i j) = _
  rw [show c.bichrome i j = _ from congrArg (fun π : Fin (polygonSize Γ Γ' n) → Finset (Fin N) =>
      Finset.univ.filter fun t => ¬ (i ∈ π t ↔ j ∈ π t)) (h.pigments_eq D c)]
  exact eulerChar_pigmentStep h.flowStep.isFanTriangulation h.injective h.three_le
    ((h.slab D).isColouring_bottomPigments c) (h.isPigmentStep D c) i j

include h in
/-- Every side of the cycle joins in one of the webs. -/
theorem joins_side (k : Fin n) : Γ.Joins (P k) (P (k + 1)) ∨ Γ'.Joins (P k) (P (k + 1)) :=
  h.flowStep.joins_side rfl

open Classical in
/-- **Legs.**  Twice the Euler characteristic of the surface of two pigments, one of them moved,
is two less the legs that part them. -/
theorem two_mul_eulerChar_bichrome (i j : Fin N) :
    2 * eulerChar (h.slab D).vertex (c.bichrome i j) =
      if (i ∈ c.1 h.membraneFacet ↔ j ∈ c.1 h.membraneFacet) then 0 else
        2 - ((Finset.univ.filter fun k => turnFlow Γ ((h.slab D).bottomPigments c) P i k ≠
          turnFlow Γ ((h.slab D).bottomPigments c) P j k).card : ℤ) := by
  have e := two_mul_card_bichrome_sides h.injective h.three_le
    ((h.slab D).isColouring_bottomPigments c) h.valence h.joins_side i j
  rw [h.eulerChar_bichrome D c i j]
  split_ifs
  · rfl
  · linarith

/-- The flow of the first web along the sides of the cycle fixes the pigments of the membrane
that a leg carries, and so the pairs that it parts. -/
theorem card_parted_leg (k : Fin n) :
    (((pigmentPairs N).filter fun p => ¬ (p.1 ∈ c.1 h.membraneFacet ↔ p.2 ∈ c.1 h.membraneFacet) ∧
        turnFlow Γ ((h.slab D).bottomPigments c) P p.1 k ≠
          turnFlow Γ ((h.slab D).bottomPigments c) P p.2 k).card : ℤ) =
      legWeight N m (Γ.netFlow (P (k - 1)) (P k)) (Γ.netFlow (P k) (P (k + 1))) := by
  set γ := (h.slab D).bottomPigments c
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments c
  have hS := fun l => sum_pigmentFlow_membrane h.injective h.three_le hγ (h.isPigmentStep D c) l
  have habs := fun s => abs_sum_turnFlow h.injective h.three_le hγ h.valence h.joins_side s k
  rw [card_parted_turn (turnFlow_sign h.injective h.three_le hγ h.valence h.joins_side k),
    ← habs (c.1 h.membraneFacet), ← habs Finset.univ, h.card_membrane c]
  have hk := hS (k - 1)
  rw [sub_add_cancel, h.card_membrane c] at hk
  have hk' := hS k
  rw [h.card_membrane c] at hk'
  simp only [turnFlow, Finset.sum_sub_distrib, hk, hk', Γ.sum_pigmentFlow γ hγ.1, legWeight]

/-- **Degree.**  Twice the sum of the Euler characteristics of the bichrome surfaces. -/
theorem two_mul_sum_eulerChar :
    2 * ∑ p ∈ pigmentPairs N, eulerChar (h.slab D).vertex (c.bichrome p.1 p.2) =
      2 * ((m : ℤ) * ((N : ℤ) - m)) -
        ∑ k, legWeight N m (Γ.netFlow (P (k - 1)) (P k)) (Γ.netFlow (P k) (P (k + 1))) := by
  classical
  set S := c.1 h.membraneFacet with hS
  have hpar : (((pigmentPairs N).filter fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S)).card : ℤ) =
      (m : ℤ) * ((N : ℤ) - m) := by
    rw [show (pigmentPairs N).filter (fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S)) =
        (pigmentPairs N).filter (fun p => (p.1 ∈ S ∧ p.2 ∈ Sᶜ) ∨ (p.1 ∈ Sᶜ ∧ p.2 ∈ S)) from
      Finset.filter_congr fun p _ => by simp only [Finset.mem_compl]; tauto,
      card_parted_pairs disjoint_compl_right, Nat.cast_mul, h.card_membrane c]
    have := Finset.card_compl_add_card S
    rw [Fintype.card_fin, h.card_membrane c] at this
    congr 1
    omega
  rw [Finset.mul_sum, ← hpar]
  simp only [← h.card_parted_leg D c, h.two_mul_eulerChar_bichrome D c, ← hS]
  simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (p.1 ∈ S ↔ p.2 ∈ S)
  · simp [hp]
  · simp [hp]

/-- A cycle step with a decoration of degree `e` has weight degree `d` if twice `d` is four times
`e` less twice the pairs parted by the membrane plus those parted by the legs. -/
theorem hasWeightDegree {e : ℕ} (hD : D.1.IsHomogeneous e) {d : ℤ}
    (hd : 2 * d = 4 * (e : ℤ) - 2 * ((m : ℤ) * ((N : ℤ) - m)) +
      ∑ k, legWeight N m (Γ.netFlow (P (k - 1)) (P k)) (Γ.netFlow (P k) (P (k + 1)))) :
    SlabFoam.HasWeightDegree N (h.slab D) d := fun c => by
  refine ⟨e, ?_, ?_⟩
  · erw [h.numerator_slab D c]
    exact hD.rename_isHomogeneous
  · have := h.two_mul_sum_eulerChar D c
    change 2 * (e : ℤ) - ∑ p ∈ pigmentPairs N,
      eulerChar (h.slab D).vertex (Colouring.bichrome (F := h.foam) c p.1 p.2) = d
    linarith

end IsCycleStep

end GlFoam
