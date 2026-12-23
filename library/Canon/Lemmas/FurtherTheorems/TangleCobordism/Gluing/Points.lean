/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Diagram
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame

/-!
# The points of a link made of pieces

A point of a link made of pieces is given by a piece and a parameter.  Running on along the link,
one runs through a piece, and then through the next one.

## Main definitions

* `FurtherTheorems.TangleCobordism.piecePoint σ j u`: the point of parameter `u` of the piece `j`.
* `FurtherTheorems.TangleCobordism.piecePoint_add_int`: after a piece comes the next one.
* `FurtherTheorems.TangleCobordism.exists_piecePoint_eq`,
  `FurtherTheorems.TangleCobordism.piecePoint_injective`: the points of the link are those of its
  pieces.
-/

open Set

namespace FurtherTheorems.TangleCobordism

open Diagram (vertProj)

variable {J : Type*} [Finite J] (σ : Equiv.Perm J)

/-- The point of parameter `u` of the piece `j`, on its closed curve. -/
noncomputable def piecePoint (j : J) (u : ℝ) : CirclePoint (numCyc σ) :=
  circlePoint (cyc σ j) (par σ j u)

/-- A closed curve runs through its pieces with a constant speed. -/
theorem vadd_piecePoint (j : J) (u θ : ℝ) :
    (2 * Real.pi / len σ (cyc σ j) * θ) +ᵥ piecePoint σ j u = piecePoint σ j (u + θ) := by
  rw [piecePoint, vadd_circlePoint, piecePoint]
  refine congrArg _ ?_
  rw [par, par]
  ring

/-- After a piece comes the next one. -/
theorem piecePoint_add_int (j : J) (u : ℝ) (m : ℤ) :
    piecePoint σ j (u + m) = piecePoint σ ((σ ^ m) j) u := by
  have hc : cyc σ ((σ ^ m) j) = cyc σ j := cyc_zpow σ j m
  obtain ⟨z, hz⟩ : (len σ (cyc σ j) : ℤ) ∣ idx σ ((σ ^ m) j) - (m + idx σ j) := by
    rw [← zpow_rep_eq_iff]
    have h1 := zpow_idx σ ((σ ^ m) j)
    rw [hc] at h1
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h1, neg_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (σ ^ (-m)), ← zpow_add, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq, zpow_idx]
  have h0 : (len σ (cyc σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hz' : (idx σ ((σ ^ m) j) : ℝ) = m + idx σ j + len σ (cyc σ j) * z := by
    have : (idx σ ((σ ^ m) j) : ℝ) - (m + idx σ j) = len σ (cyc σ j) * z := by exact_mod_cast hz
    linarith
  refine circlePoint_eq_iff.2 ⟨hc.symm, -z, ?_⟩
  rw [par, par, hc, hz']
  push_cast
  field_simp
  ring

/-- Every point of the link is a point of a piece. -/
theorem exists_piecePoint_eq (x : CirclePoint (numCyc σ)) :
    ∃ j, ∃ u ∈ Ico (0 : ℝ) 1, piecePoint σ j u = x := by
  obtain ⟨i, θ, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨j, u, hu, h, -⟩ := exists_par_eq (V := ℝ) σ i θ
  exact ⟨j, u, hu, circlePoint_eq_iff.2 h⟩

variable {σ}

/-- Different points of the pieces are different points of the link. -/
theorem piecePoint_injective {j j' : J} {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (h : piecePoint σ j u = piecePoint σ j' u') : j = j' ∧ u = u' := by
  obtain ⟨hc, z, hz⟩ := circlePoint_eq_iff.1 h
  have h0 : (len σ (cyc σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hpi := Real.pi_ne_zero
  rw [par, par, ← hc] at hz
  have h1 : u' - u = ((idx σ j - idx σ j' - len σ (cyc σ j) * z : ℤ) : ℝ) := by
    push_cast
    field_simp at hz
    linarith
  have h2 : idx σ j - idx σ j' - len σ (cyc σ j) * z = 0 := by
    refine Int.abs_lt_one_iff.1 ?_
    have : |((idx σ j - idx σ j' - len σ (cyc σ j) * z : ℤ) : ℝ)| < 1 := by
      rw [← h1, abs_lt]
      constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
    exact_mod_cast this
  rw [h2, Int.cast_zero] at h1
  refine ⟨?_, by linarith⟩
  have h3 := (zpow_rep_eq_iff σ (cyc σ j) (idx σ j' - idx σ j)).2 ⟨-z, by linarith⟩
  have h4 := zpow_idx σ j'
  rw [← hc, ← sub_add_cancel (idx σ j') (idx σ j), add_comm, zpow_add, Equiv.Perm.mul_apply, h3,
    zpow_idx] at h4
  exact h4

/-- Closed pieces continue themselves. -/
theorem piecePoint_closed {j : J} (h : σ j = j) (s : ℝ) :
    piecePoint σ j s = piecePoint σ j (Int.fract s) := by
  rw [← Int.fract_add_floor s, piecePoint_add_int,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h, Int.fract_add_floor]

/-- The link and the velocity of its diagram at a point of a piece. -/
theorem glueLink_of_eq {c : J → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsWeave σ c)
    (hc : IsGenericWeave c) {i : Fin (numCyc σ)} {j : J} {θ u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (he : circlePoint i θ = piecePoint σ j u) : glueLink h i θ = c j u ∧
      ∃ r > (0 : ℝ), deriv (glueDiagram h hc i) θ = r • vertProj (deriv (c j) u) := by
  have h1 := circlePoint_eq_iff.1 he
  have h2 : 0 < (len σ (cyc σ j) / (2 * Real.pi) : ℝ) :=
    div_pos (Nat.cast_pos.2 (len_pos σ _)) Real.two_pi_pos
  exact ⟨(Diagram.PlaneDiagram.link_apply_eq_of_sameParam (glueLink h) h1).trans
    (glueLink_par_of_mem h j hu), _, h2,
    ((glueDiagram h hc).deriv_eq_of_sameParam h1).trans (deriv_glueDiagram_par h hc j hu)⟩

end FurtherTheorems.TangleCobordism
