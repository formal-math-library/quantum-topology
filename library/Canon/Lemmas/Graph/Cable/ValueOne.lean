import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Graph.Cable.Basic
import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.LinkPoly.JonesFourCycles

/-!
# The Jones state sum as the Potts sum with four colours of the first cable of a code

The first cable `Graph.Cable.ofCode D` of the code of a diagram has the `4 * n` darts as
vertices, an edge of weight `-4` for every arc and, around every crossing, the four corner
edges from a dart to the next one, with the weights `Graph.Cable.weight x` of their classes:
`1` and `r = (x + 2) / 3` on the two corner edges that the `A`-smoothing keeps, `1` and `x * r`
on the two that the `B`-smoothing keeps. When `x ^ 2 + 3 * x + 1 = 0` the loop value
`-x - x⁻¹` is `3 = 4 - 1` and the four weights of every crossing are balanced, so the sum over
the colourings of the darts by four colours is the loop model of the code
(`LinkPoly.pow_loops_mul_sum_fourCycleColouring_eq`), a monomial times the Jones state sum at
`x`; by the expansion of Fortuin and Kasteleyn (`Graph.Classed.sum_prod_eq_pow_mul_pottsConn`)
the same sum is `4 ^ k(E)` times the cluster sum of the cable at `q = 4`.

## Main statements

* `Graph.Cable.prod_map_graph`: a product over the edges of a cable graph, as a product over
  the arcs times a product over the darts.
* `Graph.Cable.sum_prod_ofCode`: the sum over the colourings of the first cable, on the darts
  of the code.
* `Graph.Cable.jonesAt_eq_mono_mul_pottsConn`: the Jones state sum at `x` is
  `Graph.Cable.mono x D o * 4 ^ k(E)` times the cluster sum of the first cable at `q = 4`.
-/

namespace Graph.Cable

open Diagram

/-- The product of a function over the edges of a cable graph: the arcs, listed at their
smaller ends, and the corner edges from the darts. -/
theorem prod_map_graph {N r : ℕ} {R : Type*} [CommMonoid R] (ε ρ : Fin N → Fin N) (c₀ : Fin r)
    (cl : Fin N → Fin r) (F : (Fin N × Fin N) × Fin r → R) :
    ((graph ε ρ c₀ cl).2.map F).prod =
      (∏ d ∈ Finset.univ.filter (fun d => d < ε d), F ((d, ε d), c₀)) *
        ∏ d, F ((d, ρ d), cl d) := by
  have h1 : (graph ε ρ c₀ cl).2 =
      (((List.finRange N).filter fun d => d < ε d).map fun d => ((d, ε d), c₀)) ++
        (List.finRange N).map fun d => ((d, ρ d), cl d) := rfl
  rw [h1, List.map_append, List.prod_append, List.map_map, List.map_map]
  rfl

/-- The class of the corner edge from a dart, from its place at its crossing. -/
theorem cornerClass_dartNumber (o : Bool) {n : ℕ} (c : Fin n) (i : ZMod 4) :
    cornerClass o (PD.dartNumber (c, i)) =
      if o then (if i = 0 ∨ i = 3 then 3 else 4) else (if i = 0 ∨ i = 3 then 1 else 2) := by
  have h : PD.dartNumber (c, i) % 4 = ZMod.val i := by
    have := ZMod.val_lt i
    simp only [PD.dartNumber]
    omega
  unfold cornerClass
  rw [h]
  fin_cases i <;> rfl

/-- The classes of the corner edges from the four darts of a crossing, in their order around
the crossing: `1`, `4`, `2`, `3` when the strand through the darts `1` and `3` is the over
strand, and `3`, `2`, `4`, `1` otherwise. -/
theorem cornerClass_crossing (D : PD) (c : D.Crossing) :
    (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0)) = 1 ∧
        cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1)) = 4 ∧
        cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2)) = 2 ∧
        cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3)) = 3) ∨
      (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0)) = 3 ∧
        cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1)) = 2 ∧
        cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2)) = 4 ∧
        cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3)) = 1) := by
  simp only [cornerClass_dartNumber, D.isOver_eq]
  generalize D.oddOver c = t
  revert t
  decide

/-- The corner edges from a dart and from the opposite dart of its crossing have the classes
`1` and `2` when the dart is on the under strand, and the classes `3` and `4` when it is on the
over strand. -/
theorem cornerClass_opp (D : PD) (d : D.Dart) :
    (D.isOver d = false →
      (cornerClass (D.isOver d) (PD.dartNumber d) = 1 ∧
          cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d)) = 2) ∨
        (cornerClass (D.isOver d) (PD.dartNumber d) = 2 ∧
          cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d)) = 1)) ∧
      (D.isOver d = true →
        (cornerClass (D.isOver d) (PD.dartNumber d) = 3 ∧
            cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d)) = 4) ∨
          (cornerClass (D.isOver d) (PD.dartNumber d) = 4 ∧
            cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d)) = 3)) := by
  obtain ⟨c, i⟩ := d
  rw [show D.opp (c, i) = (c, i + 2) from rfl]
  simp only [cornerClass_dartNumber, D.isOver_eq]
  generalize D.oddOver c = t
  revert t i
  decide

/-- The sum over the colourings of the darts by four colours of the product over the edges of
the first cable of a code: the arcs, one for every dart with a smaller number than the other
end of its arc, have the weight `-4`, and the corner edge from a dart `d` to `D.rot d` has the
weight of its class. -/
theorem sum_prod_ofCode {M : Type*} [Field M] (x : M) (D : PD) :
    ∑ σ : Fin (ofCode D).1 → Fin 4,
        ((ofCode D).2.map fun e => 1 + if σ e.1.1 = σ e.1.2 then weight x e.2 else 0).prod =
      ∑ τ : D.Dart → Fin 4,
        (∏ d ∈ Finset.univ.filter (fun d => D.dartEquiv d < D.dartEquiv (D.edge d)),
            (1 - if τ d = τ (D.edge d) then (4 : M) else 0)) *
          ∏ d : D.Dart, (1 + if τ d = τ (D.rot d) then
            weight x (cornerClass (D.isOver d) (PD.dartNumber d)) else 0) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr D.dartEquiv.symm (Equiv.refl (Fin 4))) _ _
    fun σ => ?_
  have hσ : ∀ d, (Equiv.arrowCongr D.dartEquiv.symm (Equiv.refl (Fin 4))) σ d =
      σ (D.dartEquiv d) := fun d => rfl
  refine (prod_map_graph (edgeFin D) (rotFin D) 0 (classFin D)
    fun e => 1 + if σ e.1.1 = σ e.1.2 then weight x e.2 else 0).trans ?_
  congr 1
  · refine (Finset.prod_equiv D.dartEquiv (fun d => ?_) fun d _ => ?_).symm
    · rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, edgeFin, Equiv.symm_apply_apply]
    · simp only [hσ, edgeFin, Equiv.symm_apply_apply]
      have h0 : weight x 0 = -4 := rfl
      rw [h0]
      split_ifs
      · ring
      · rw [add_zero, sub_zero]
  · refine (Fintype.prod_equiv D.dartEquiv _ _ fun d => ?_).symm
    simp only [hσ, rotFin, classFin, Equiv.symm_apply_apply, PD.rotPerm_apply,
      PD.coe_dartEquiv]

variable {M : Type*} [Field M] [CharZero M]

/-- **The Jones state sum as a cluster sum of the first cable.** Let `x` be a unit of a field
of characteristic zero with `x ^ 2 + 3 * x + 1 = 0`, and `D` an oriented diagram with at least
one component. The value at `t ^ (1 / 2) = x` of the Jones state sum of `D` is the factor
`Graph.Cable.mono x D o`, times `4` to the number of components of the first cable of the code
of `D`, times the cluster sum of the first cable at `q = 4` with the weights
`Graph.Cable.weight x`. -/
theorem jonesAt_eq_mono_mul_pottsConn (x : Mˣ) (hx : (x : M) ^ 2 + 3 * x + 1 = 0) (D : PD)
    (o : D.Orientation) (hD : 0 < D.numComponentsB) :
    LinkPoly.jonesAt x D o =
      mono x D o * 4 ^ edgeListComponents (ofCode D).edges Finset.univ *
        (ofCode D).pottsConn 4 (weight (x : M)) := by
  have hab : (x : M) * ((x⁻¹ : Mˣ) : M) = 1 := Units.mul_inv x
  have h3 : (3 : M) ≠ 0 := three_ne_zero
  have hr : 3 * weight (x : M) 2 = x + 2 := by
    have : weight (x : M) 2 = (x + 2) / 3 := rfl
    rw [this]
    field_simp
  have hr0 : weight (x : M) 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    have h2 : (x : M) = -2 := by linear_combination -hr
    rw [h2] at hx
    norm_num at hx
  have hp : weight (x : M) 4 = x * weight (x : M) 2 := by
    have h4 : weight (x : M) 4 = x * (x + 2) / 3 := rfl
    have h2 : weight (x : M) 2 = (x + 2) / 3 := rfl
    rw [h4, h2, mul_div_assoc]
  have h1 : weight (x : M) 1 = 1 := rfl
  have h1' : weight (x : M) 3 = 1 := rfl
  have hbal : 3 * ((x : M) * weight (x : M) 2) * weight (x : M) 2 + x * weight (x : M) 2 +
      weight (x : M) 2 = 0 := by
    linear_combination weight (x : M) 2 * hx + ((x : M) * weight (x : M) 2) * hr
  have hcard : ((Fintype.card (Fin 4) : ℕ) : M) = 4 := by
    rw [Fintype.card_fin]
    push_cast
    rfl
  have hspin := Classed.sum_prod_eq_pow_mul_pottsConn (Fin 4) (weight (x : M)) (ofCode D)
  rw [sum_prod_ofCode, hcard] at hspin
  have hP : ∀ d, d ∈ Finset.univ.filter (fun d => D.dartEquiv d < D.dartEquiv (D.edge d)) ↔
      D.edge d ∉ Finset.univ.filter (fun d => D.dartEquiv d < D.dartEquiv (D.edge d)) := by
    intro d
    rw [Finset.mem_filter, Finset.mem_filter, D.edge_edge]
    simp only [Finset.mem_univ, true_and, not_lt]
    have hne : D.dartEquiv (D.edge d) ≠ D.dartEquiv d := fun h =>
      D.edge_ne d (D.dartEquiv.injective h)
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
  have hw : ∀ c : D.Crossing,
      weight (x : M) (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0))) *
            weight (x : M) (cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1))) *
            weight (x : M) (cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2))) +
          weight (x : M) (cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1))) *
            weight (x : M) (cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2))) *
            weight (x : M) (cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3))) +
          weight (x : M) (cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2))) *
            weight (x : M) (cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3))) *
            weight (x : M) (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0))) +
          weight (x : M) (cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3))) *
            weight (x : M) (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0))) *
            weight (x : M) (cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1))) +
          weight (x : M) (cornerClass (D.isOver (c, 0)) (PD.dartNumber (c, 0))) *
            weight (x : M) (cornerClass (D.isOver (c, 1)) (PD.dartNumber (c, 1))) *
            weight (x : M) (cornerClass (D.isOver (c, 2)) (PD.dartNumber (c, 2))) *
            weight (x : M) (cornerClass (D.isOver (c, 3)) (PD.dartNumber (c, 3))) = 0 := by
    intro c
    rcases cornerClass_crossing D c with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · rw [e0, e1, e2, e3, h1, h1', hp]
      linear_combination hbal
    · rw [e0, e1, e2, e3, h1, h1', hp]
      linear_combination hbal
  have hA : ∀ d, D.isOver d = false →
      weight (x : M) (cornerClass (D.isOver d) (PD.dartNumber d)) *
        weight (x : M) (cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d))) =
          weight (x : M) 2 := by
    intro d hd
    rcases (cornerClass_opp D d).1 hd with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2, h1, one_mul]
    · rw [a1, a2, h1, mul_one]
  have hB : ∀ d, D.isOver d = true →
      weight (x : M) (cornerClass (D.isOver d) (PD.dartNumber d)) *
        weight (x : M) (cornerClass (D.isOver (D.opp d)) (PD.dartNumber (D.opp d))) =
          (x : M) * weight (x : M) 2 := by
    intro d hd
    rcases (cornerClass_opp D d).2 hd with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2, h1', hp, one_mul]
    · rw [a1, a2, h1', hp, mul_one]
  have hx' : -(x : M) - ((x⁻¹ : Mˣ) : M) = ((Fintype.card (Fin 4) : ℕ) : M) - 1 := by
    rw [hcard]
    linear_combination (-((x⁻¹ : Mˣ) : M)) * hx + ((x : M) + 3) * hab
  have main := LinkPoly.pow_loops_mul_sum_fourCycleColouring_eq D o hD (K := Fin 4) x hx' hP
    (fun d => weight (x : M) (cornerClass (D.isOver d) (PD.dartNumber d))) hw
    (weight (x : M) 2) hA hB
  rw [hcard, hspin] at main
  have h16 : (16 * weight (x : M) 2)⁻¹ ^ D.numCrossings *
      ((-4) ^ (2 * D.numCrossings) * weight (x : M) 2 ^ D.numCrossings) = 1 := by
    rw [pow_mul, ← mul_pow, ← mul_pow, show ((-4 : M)) ^ 2 = 16 by norm_num,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) hr0), one_pow]
  have hm1 : ((-1 : M) ^ D.numCrossings) * (-1) ^ D.numCrossings = 1 := by
    rw [← mul_pow]
    norm_num
  have hp2 : ∀ k : ℕ, (x : M) ^ k * ((x⁻¹ : Mˣ) : M) ^ k = 1 := fun k => by
    rw [← mul_pow, hab, one_pow]
  have h33 : (3 : M)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
  refine mul_left_cancel₀ (pow_ne_zero D.loops h3) ?_
  unfold mono
  generalize (16 * weight (x : M) 2)⁻¹ ^ D.numCrossings = e at h16 ⊢
  generalize (-4 : M) ^ (2 * D.numCrossings) = f at h16 main
  generalize weight (x : M) 2 ^ D.numCrossings = g at h16 main
  generalize (3 : M)⁻¹ = t at h33 ⊢
  have hq := hp2 (2 * (Finset.univ.filter fun c => D.sign o c = -1).card)
  have hq' := hp2 (Finset.univ.filter fun c => D.sign o c = 1).card
  generalize (Finset.univ.filter fun c => D.sign o c = 1).card = p at hq' main ⊢
  generalize (Finset.univ.filter fun c => D.sign o c = -1).card = m at hq main ⊢
  generalize LinkPoly.jonesAt x D o = J at main ⊢
  generalize (x : M) = a at hq hq' main ⊢
  generalize ((x⁻¹ : Mˣ) : M) = b at hq hq' main ⊢
  linear_combination (-(3 ^ D.loops * ((-1) ^ D.numCrossings * a ^ p * b ^ (2 * m) * t * e))) *
    main - 3 ^ D.loops * J * h33 - 3 ^ D.loops * J * (t * 3) * h16 -
    3 ^ D.loops * J * (t * 3) * (e * (f * g)) * hm1 -
    3 ^ D.loops * J * (t * 3) * (e * (f * g)) * ((-1) ^ D.numCrossings *
      (-1) ^ D.numCrossings) * hq' -
    3 ^ D.loops * J * (t * 3) * (e * (f * g)) * ((-1) ^ D.numCrossings *
      (-1) ^ D.numCrossings) * (a ^ p * b ^ p) * hq

end Graph.Cable
