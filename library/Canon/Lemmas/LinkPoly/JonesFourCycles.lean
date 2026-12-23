import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.StateCircles.LoopExpansion
import Canon.LinkPoly.Jones
import Mathlib.Tactic.LinearCombination

/-!
# The Jones state sum as a Potts sum on the four-cycles of a code

Replace every crossing of a code `D : Diagram.PD` by a four-cycle: the graph has the darts of `D`
as vertices, an edge for every arc `{d, D.edge d}` and, at every crossing, the four edges
`{d, D.rot d}` that join consecutive darts. By the definition of `Diagram.PD.smooth` the edge
`{d, D.rot d}` is one of the two arcs of the `B`-smoothing of its crossing when `d` lies on the
overcrossing strand, and of the `A`-smoothing otherwise. Colour the darts by a finite set of `q`
colours and weight a colouring by `1 - q` for every arc with ends of the same colour and by
`1 + w d` for every edge `{d, D.rot d}` with ends of the same colour. If at every crossing the
four weights satisfy `w₀ w₁ w₂ + w₁ w₂ w₃ + w₂ w₃ w₀ + w₃ w₀ w₁ + w₀ w₁ w₂ w₃ = 0`, the sum over
all colourings is the loop model of the code with the weight `q - 1` on every closed curve
(`StateCircles.IsSmoothingPair.sum_colouring_eq_sum_states`); when the product of the two
weights of the `B`-smoothing of every crossing is `x` times the product of the two weights of
its `A`-smoothing and `-x - x⁻¹ = q - 1`, this is a monomial times the Jones state sum at `x`.
Nothing is assumed about the diagram beyond its code: it need not be alternating or connected.

## Main statements

* `Diagram.PD.sum_fourCycleColouring_eq_sum_states`: the sum over the colourings as a sum over
  the sets of crossings with the `A`-smoothing.
* `LinkPoly.pow_loops_mul_sum_finset_eq_jonesAt`: the loop model with the weight `-x - x⁻¹` on
  every closed curve and `x` on every `B`-smoothing is a monomial times the Jones state sum.
* `LinkPoly.pow_loops_mul_sum_fourCycleColouring_eq`: the sum over the colourings is a monomial
  times the Jones state sum.
-/

namespace Diagram.PD

open StateCircles

variable {R : Type*} [CommRing R]

/-- At a crossing whose dart `0` lies on the undercrossing strand, the `A`-smoothing joins the
dart `0` to the dart `1`, and the `B`-smoothing joins the dart `1` to the dart `2` and the dart
`0` to the dart `3`. -/
theorem smooth_zero_of_isOver_eq_false (D : PD) (c : D.Crossing) (h : D.isOver (c, 0) = false) :
    D.smooth (fun _ => false) (c, 0) = (c, 1) ∧ D.smooth (fun _ => true) (c, 1) = (c, 2) ∧
      D.smooth (fun _ => true) (c, 0) = (c, 3) := by
  have h1 : D.isOver (c, 1) = true := by
    have := D.isOver_rot c 0
    rw [h] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · unfold smooth
    rw [if_pos h]
    rfl
  · unfold smooth
    rw [if_pos h1]
    rfl
  · unfold smooth
    rw [if_neg (by rw [h]; exact Bool.noConfusion)]
    rfl

/-- At a crossing whose dart `0` lies on the overcrossing strand, the `A`-smoothing joins the
dart `0` to the dart `3`, and the `B`-smoothing joins the dart `3` to the dart `2` and the dart
`0` to the dart `1`. -/
theorem smooth_zero_of_isOver_eq_true (D : PD) (c : D.Crossing) (h : D.isOver (c, 0) = true) :
    D.smooth (fun _ => false) (c, 0) = (c, 3) ∧ D.smooth (fun _ => true) (c, 3) = (c, 2) ∧
      D.smooth (fun _ => true) (c, 0) = (c, 1) := by
  have h3 : D.isOver (c, 3) = false := by
    have := D.isOver_sub_one c 0
    rw [h] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · unfold smooth
    rw [if_neg (by rw [h]; exact Bool.noConfusion)]
    rfl
  · unfold smooth
    rw [if_neg (by rw [h3]; exact Bool.noConfusion)]
    rfl
  · unfold smooth
    rw [if_pos h]
    rfl

/-- A product over the darts of a code, taken crossing by crossing. -/
theorem prod_dart_eq_prod_crossing (D : PD) (f : D.Dart → R) :
    ∏ d : D.Dart, f d = ∏ c : D.Crossing, (f (c, 0) * f (c, 1) * f (c, 2) * f (c, 3)) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun c _ => ?_
  exact Fin.prod_univ_four fun i : Fin 4 => f (c, i)

/-- A set of darts that holds exactly one end of every arc holds half of the darts. -/
theorem card_arcs (D : PD) {P : Finset D.Dart} (hP : ∀ d, d ∈ P ↔ D.edge d ∉ P) :
    P.card = 2 * D.numCrossings := by
  have hc : Pᶜ = P.image D.edge := by
    ext d
    rw [Finset.mem_compl, Finset.mem_image]
    constructor
    · intro hd
      refine ⟨D.edge d, ?_, D.edge_edge d⟩
      rw [hP, D.edge_edge]
      exact hd
    · rintro ⟨e, he, rfl⟩
      exact (hP e).1 he
  have hinj : Function.Injective D.edge := fun d e h => by
    rw [← D.edge_edge d, h, D.edge_edge]
  have h1 := Finset.card_compl P
  rw [hc, Finset.card_image_of_injective P hinj, Fintype.card_prod, Fintype.card_fin,
    ZMod.card] at h1
  have h2 := Finset.card_le_univ P
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h2
  omega

/-- **The colourings of the four-cycles of a code as a sum over its states.** Let `P` hold one
end of every arc of a code `D`, and let the weights `w d` of the edges `{d, D.rot d}` satisfy
`w₀ w₁ w₂ + w₁ w₂ w₃ + w₂ w₃ w₀ + w₃ w₀ w₁ + w₀ w₁ w₂ w₃ = 0` at every crossing. The sum over the
colourings `τ` of the darts by `q` colours of the product of `1 - q` over the arcs with ends of
the same colour and of `1 + w d` over the edges `{d, D.rot d}` with ends of the same colour is
`(-q) ^ |P|` times the sum over the sets `T` of crossings of `q - 1` to the number of closed
curves of the state with the `A`-smoothing exactly on `T`, times the two weights of the
`A`-smoothing at every crossing of `T` and the two weights of the `B`-smoothing at every other
crossing. -/
theorem sum_fourCycleColouring_eq_sum_states (D : PD) {K : Type*} [Fintype K] [DecidableEq K]
    {P : Finset D.Dart} (hP : ∀ d, d ∈ P ↔ D.edge d ∉ P) (w : D.Dart → R)
    (hw : ∀ c : D.Crossing, w (c, 0) * w (c, 1) * w (c, 2) + w (c, 1) * w (c, 2) * w (c, 3) +
      w (c, 2) * w (c, 3) * w (c, 0) + w (c, 3) * w (c, 0) * w (c, 1) +
      w (c, 0) * w (c, 1) * w (c, 2) * w (c, 3) = 0) :
    ∑ τ : D.Dart → K, (∏ d ∈ P, (1 - if τ d = τ (D.edge d) then (Fintype.card K : R) else 0)) *
        ∏ d : D.Dart, (1 + if τ d = τ (D.rot d) then w d else 0) =
      (-(Fintype.card K : R)) ^ P.card *
        ∑ T : Finset D.Crossing, ((Fintype.card K : R) - 1) ^ StateCircles.numCircles D.edge
            (statePairing (D.smooth fun _ => false) (D.smooth fun _ => true)
              (Prod.fst : D.Dart → D.Crossing) T) *
          ((∏ c ∈ T, (if D.isOver (c, 0) then w (c, 3) * w (c, 1) else w (c, 0) * w (c, 2))) *
            ∏ c ∈ Tᶜ, (if D.isOver (c, 0) then w (c, 2) * w (c, 0) else w (c, 1) * w (c, 3))) := by
  have key := D.isSmoothingPair.sum_colouring_eq_sum_states (K := K) (R := R)
    D.smooth_false_ne_smooth_true hP (fun c => (c, 0)) (fun c => rfl)
    (fun c => if D.isOver (c, 0) then w (c, 3) else w (c, 0))
    (fun c => if D.isOver (c, 0) then w (c, 2) else w (c, 1))
    (fun c => if D.isOver (c, 0) then w (c, 1) else w (c, 2))
    (fun c => if D.isOver (c, 0) then w (c, 0) else w (c, 3))
    (fun c => by
      have := hw c
      by_cases h : D.isOver (c, 0) = true
      · simp only [h, if_true]
        linear_combination this
      · have h' : D.isOver (c, 0) = false := by simpa using h
        simp only [h', Bool.false_eq_true, if_false]
        linear_combination this)
  have hL : ∀ τ : D.Dart → K, ∏ d : D.Dart, (1 + if τ d = τ (D.rot d) then w d else 0) =
      ∏ c : D.Crossing,
        ((1 + if τ (c, 0) = τ (D.smooth (fun _ => false) (c, 0)) then
            (if D.isOver (c, 0) then w (c, 3) else w (c, 0)) else 0) *
          (1 + if τ (D.smooth (fun _ => false) (c, 0)) =
              τ (D.smooth (fun _ => true) (D.smooth (fun _ => false) (c, 0))) then
            (if D.isOver (c, 0) then w (c, 2) else w (c, 1)) else 0) *
          (1 + if τ (D.smooth (fun _ => true) (D.smooth (fun _ => false) (c, 0))) =
              τ (D.smooth (fun _ => true) (c, 0)) then
            (if D.isOver (c, 0) then w (c, 1) else w (c, 2)) else 0) *
          (1 + if τ (D.smooth (fun _ => true) (c, 0)) = τ (c, 0) then
            (if D.isOver (c, 0) then w (c, 0) else w (c, 3)) else 0)) := by
    intro τ
    rw [D.prod_dart_eq_prod_crossing]
    refine Finset.prod_congr rfl fun c _ => ?_
    have r0 : D.rot (c, 0) = (c, 1) := rfl
    have r1 : D.rot (c, 1) = (c, 2) := rfl
    have r2 : D.rot (c, 2) = (c, 3) := rfl
    have r3 : D.rot (c, 3) = (c, 0) := rfl
    rw [r0, r1, r2, r3]
    by_cases h : D.isOver (c, 0) = true
    · obtain ⟨e1, e2, e3⟩ := D.smooth_zero_of_isOver_eq_true c h
      rw [e1, e2, e3]
      simp only [h, if_true]
      rw [if_congr (eq_comm (a := τ (c, 0)) (b := τ (c, 3))) rfl rfl,
        if_congr (eq_comm (a := τ (c, 3)) (b := τ (c, 2))) rfl rfl,
        if_congr (eq_comm (a := τ (c, 2)) (b := τ (c, 1))) rfl rfl,
        if_congr (eq_comm (a := τ (c, 1)) (b := τ (c, 0))) rfl rfl]
      ring
    · have h' : D.isOver (c, 0) = false := by simpa using h
      obtain ⟨e1, e2, e3⟩ := D.smooth_zero_of_isOver_eq_false c h'
      rw [e1, e2, e3]
      simp only [h', Bool.false_eq_true, if_false]
  rw [Finset.sum_congr rfl fun τ _ => by rw [hL τ], key]
  refine congrArg _ (Finset.sum_congr rfl fun T _ => ?_)
  congr 2
  · refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs <;> rfl
  · refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs <;> ring

end Diagram.PD

namespace LinkPoly

open Diagram StateCircles

variable {R : Type*} [CommRing R]

/-- **The loop model of a code against its Jones state sum.** For a code `D` with at least one
component and `δ = -x - x⁻¹`: `δ` to the number of components without crossings, times the sum
over the sets `T` of crossings of `δ` to the number of closed curves of the state with the
`A`-smoothing exactly on `T`, times `x` for every other crossing, is
`δ * (-1) ^ n * x⁻¹ ^ p * x ^ (2 * m)` times the value at `x` of the Jones state sum, with `n`
crossings, `p` of them positive and `m` negative. -/
theorem pow_loops_mul_sum_finset_eq_jonesAt (D : PD) (o : D.Orientation)
    (hD : 0 < D.numComponentsB) (x : Rˣ) :
    (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ D.loops *
        ∑ T : Finset D.Crossing,
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ numCircles D.edge
              (statePairing (D.smooth fun _ => false) (D.smooth fun _ => true)
                (Prod.fst : D.Dart → D.Crossing) T) *
            (x : R) ^ (D.numCrossings - T.card) =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) *
        ((-1) ^ D.numCrossings *
          ((x⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          (x : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) *
        jonesAt x D o := by
  unfold jonesAt
  set δ : R := -(x : R) - ((x⁻¹ : Rˣ) : R) with hδ
  have hxx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  have hsum : δ * ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        δ ^ (D.numCircles s - 1) =
      δ ^ D.loops * ∑ T : Finset D.Crossing,
        δ ^ numCircles D.edge (statePairing (D.smooth fun _ => false) (D.smooth fun _ => true)
          (Prod.fst : D.Dart → D.Crossing) T) * (x : R) ^ (D.numCrossings - T.card) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv D.aSetEquiv _ _ fun s => ?_
    have hpos := D.one_le_numCircles hD s
    have hc := D.numCircles_eq_aSet s
    rw [D.card_filter_true_aSet s]
    have e : δ * δ ^ (D.numCircles s - 1) =
        δ ^ D.loops * δ ^ numCircles D.edge (statePairing (D.smooth fun _ => false)
          (D.smooth fun _ => true) (Prod.fst : D.Dart → D.Crossing) (D.aSetEquiv s)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    linear_combination (x : R) ^ (D.numCrossings - (D.aSetEquiv s).card) * e
  rw [← hsum]
  have h1 : ((-1 : R) ^ D.numCrossings) * (-1) ^ D.numCrossings = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : ∀ k : ℕ, ((x⁻¹ : Rˣ) : R) ^ k * (x : R) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_comm, hxx, one_pow]
  have h3 : ∀ k : ℕ, (x : R) ^ k * ((x⁻¹ : Rˣ) : R) ^ k = 1 := fun k => by
    rw [← mul_pow, hxx, one_pow]
  set S := ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        δ ^ (D.numCircles s - 1)
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card
  set m := (Finset.univ.filter fun c => D.sign o c = -1).card
  linear_combination (-(δ * S * ((x⁻¹ : Rˣ) : R) ^ p * (x : R) ^ p * ((x : R) ^ (2 * m) *
      ((x⁻¹ : Rˣ) : R) ^ (2 * m)))) * h1 - (δ * S * ((x : R) ^ (2 * m) *
      ((x⁻¹ : Rˣ) : R) ^ (2 * m))) * h2 p - δ * S * h3 (2 * m)

/-- **The Jones state sum as a Potts sum on the four-cycles of a code.** Let `D` be a code with
at least one component, `K` a finite set of `q` colours and `x` a unit with `-x - x⁻¹ = q - 1`.
Let `P` hold one end of every arc, and let the weights `w d` of the edges `{d, D.rot d}` satisfy
`w₀ w₁ w₂ + w₁ w₂ w₃ + w₂ w₃ w₀ + w₃ w₀ w₁ + w₀ w₁ w₂ w₃ = 0` at every crossing, with the product
`ρ` of the two weights of the `A`-smoothing (`d` on the undercrossing strand) and the product
`x * ρ` of the two weights of the `B`-smoothing (`d` on the overcrossing strand). Then
`(q - 1)` to the number of components without crossings, times the sum over the colourings of
the darts of the product of `1 - q` over the arcs with ends of the same colour and of `1 + w d`
over the edges `{d, D.rot d}` with ends of the same colour, is
`(-q) ^ (2 * n) * ρ ^ n * (q - 1) * (-1) ^ n * x⁻¹ ^ p * x ^ (2 * m)` times the value at `x` of
the Jones state sum, with `n` crossings, `p` of them positive and `m` negative. -/
theorem pow_loops_mul_sum_fourCycleColouring_eq (D : PD) (o : D.Orientation)
    (hD : 0 < D.numComponentsB) {K : Type*} [Fintype K] [DecidableEq K] (x : Rˣ)
    (hx : -(x : R) - ((x⁻¹ : Rˣ) : R) = (Fintype.card K : R) - 1)
    {P : Finset D.Dart} (hP : ∀ d, d ∈ P ↔ D.edge d ∉ P) (w : D.Dart → R)
    (hw : ∀ c : D.Crossing, w (c, 0) * w (c, 1) * w (c, 2) + w (c, 1) * w (c, 2) * w (c, 3) +
      w (c, 2) * w (c, 3) * w (c, 0) + w (c, 3) * w (c, 0) * w (c, 1) +
      w (c, 0) * w (c, 1) * w (c, 2) * w (c, 3) = 0)
    (ρ : R) (hA : ∀ d, D.isOver d = false → w d * w (D.opp d) = ρ)
    (hB : ∀ d, D.isOver d = true → w d * w (D.opp d) = (x : R) * ρ) :
    ((Fintype.card K : R) - 1) ^ D.loops *
        ∑ τ : D.Dart → K,
          (∏ d ∈ P, (1 - if τ d = τ (D.edge d) then (Fintype.card K : R) else 0)) *
            ∏ d : D.Dart, (1 + if τ d = τ (D.rot d) then w d else 0) =
      (-(Fintype.card K : R)) ^ (2 * D.numCrossings) * ρ ^ D.numCrossings *
        (((Fintype.card K : R) - 1) *
          ((-1) ^ D.numCrossings *
            ((x⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
            (x : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) *
          jonesAt x D o) := by
  rw [D.sum_fourCycleColouring_eq_sum_states hP w hw, D.card_arcs hP, ← hx,
    ← pow_loops_mul_sum_finset_eq_jonesAt D o hD x]
  have hT : ∀ T : Finset D.Crossing,
      (∏ c ∈ T, (if D.isOver (c, 0) then w (c, 3) * w (c, 1) else w (c, 0) * w (c, 2))) *
        ∏ c ∈ Tᶜ, (if D.isOver (c, 0) then w (c, 2) * w (c, 0) else w (c, 1) * w (c, 3)) =
      ρ ^ D.numCrossings * (x : R) ^ (D.numCrossings - T.card) := by
    intro T
    have hTA : ∀ c ∈ T, (if D.isOver (c, 0) then w (c, 3) * w (c, 1)
        else w (c, 0) * w (c, 2)) = ρ := by
      intro c _
      by_cases h : D.isOver (c, 0) = true
      · rw [if_pos h]
        have h3 : D.isOver (c, 3) = false := by
          have := D.isOver_sub_one c 0
          rw [h] at this
          exact this
        exact hA (c, 3) h3
      · have h' : D.isOver (c, 0) = false := by simpa using h
        rw [if_neg h]
        exact hA (c, 0) h'
    have hTB : ∀ c ∈ Tᶜ, (if D.isOver (c, 0) then w (c, 2) * w (c, 0)
        else w (c, 1) * w (c, 3)) = (x : R) * ρ := by
      intro c _
      by_cases h : D.isOver (c, 0) = true
      · rw [if_pos h]
        have h2 : D.isOver (c, 2) = true := by
          have e1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
          have e2 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
          rw [e2, e1, h]
          rfl
        exact hB (c, 2) h2
      · have h' : D.isOver (c, 0) = false := by simpa using h
        rw [if_neg h]
        have h1 : D.isOver (c, 1) = true := by
          have := D.isOver_rot c 0
          rw [h'] at this
          exact this
        exact hB (c, 1) h1
    rw [Finset.prod_congr rfl hTA, Finset.prod_congr rfl hTB, Finset.prod_const,
      Finset.prod_const, Finset.card_compl, Fintype.card_fin, mul_pow]
    have hle : T.card ≤ D.numCrossings := by
      have := Finset.card_le_univ T
      rwa [Fintype.card_fin] at this
    have e : ρ ^ T.card * ρ ^ (D.numCrossings - T.card) = ρ ^ D.numCrossings := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination (x : R) ^ (D.numCrossings - T.card) * e
  simp only [hT]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

end LinkPoly
