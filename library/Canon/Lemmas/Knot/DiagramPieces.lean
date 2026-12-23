/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Lemmas.Knot.TangleCrossing
import Canon.Lemmas.Kontsevich.RoundUnknot
import Canon.Lemmas.TangleSkeleton.PieceStrands

/-!
# Diagrams with one crossing, one critical point, or neither

The diagram of the two-strand tangle `Tangle.crossing c` is the piece `X⁺_{1,2}` for `c > 0`,
where the strand rising to the right is in front, and `X⁻_{1,2}` for `c < 0`; it is no piece of
another kind and not a trivial one. The lower and the upper half-circle are the pieces `U_{1,2}`
and `V_{1,2}` and are not trivial. Vertical strands are a trivial piece. The crossing with a
vertical strand on its left is the piece `X⁺_{2,3}`.

## Main results

* `Tangle.IsCrossOver`, `TangleDiagram.IsCrossOver`: a two-strand tangle of height `1` whose
  strands project into the lines `x = 1 + z` and `x = 2 - z`, with a given strand in front; this
  is a property of the diagram, and it fixes the sign of the crossing
  (`Tangle.IsCrossOver.downSign_zero`, `Tangle.IsCrossOver.downSign_one`).
* `TangleDiagram.crossing_isXPiece_of_pos`, `TangleDiagram.crossing_isXPiece_of_neg`,
  `TangleDiagram.crossing_isXPiece_sign`: the crossing and the only sign it has.
* `Tangle.exists_velocity_two_eq_zero`: an arc with both ends on one line has a critical level.
* `TangleDiagram.crossingRightOfStrand_isXPiece`: the crossing with a strand on its left.
-/

open Function Set
open scoped ContDiff

namespace Tangle

variable (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- For `c > 0` the only crossing of `crossing c` is the middle of the first arc over the middle
of the second. -/
theorem crossing_passesOver_iff_pos (h0 : 0 < c) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).PassesOver p q ↔
      p = .inr ((0 : Fin 2), half) ∧ q = .inr ((1 : Fin 2), half) :=
  crossing_over_iff_of_pos c hc hc1 h0 p q

/-- For `c < 0` the only crossing of `crossing c` is the middle of the second arc over the middle
of the first. -/
theorem crossing_passesOver_iff_neg (h0 : c < 0) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).PassesOver p q ↔
      p = .inr ((1 : Fin 2), half) ∧ q = .inr ((0 : Fin 2), half) :=
  crossing_over_iff_of_neg c hc hc1 h0 p q

/-- The crossing is in general position: the velocities have vertical component `1`, and at the
only double point the projected velocities `(1, 1)` and `(-1, 1)` are independent. -/
theorem crossing_generalPosition : (crossing c hc hc1).IsInGeneralPosition := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun i => i.elim0, fun j s _ a => crossing_arc_regular c hc hc1 j s a,
    fun p q hpq => ?_, fun p q r hpq hqr => ?_⟩
  · rcases lt_or_gt_of_ne hc with h0 | h0
    · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_neg c hc hc1 h0 p q).1 hpq
      rw [crossing_velocity_one, crossing_velocity_zero]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_pos c hc hc1 h0 p q).1 hpq
      rw [crossing_velocity_one, crossing_velocity_zero]
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rcases lt_or_gt_of_ne hc with h0 | h0
    · obtain ⟨-, rfl⟩ := (crossing_passesOver_iff_neg c hc hc1 h0 p q).1 hpq
      obtain ⟨h, -⟩ := (crossing_passesOver_iff_neg c hc hc1 h0 _ r).1 hqr
      exact h01 (congrArg Prod.fst (Sum.inr.inj h))
    · obtain ⟨-, rfl⟩ := (crossing_passesOver_iff_pos c hc hc1 h0 p q).1 hpq
      obtain ⟨h, -⟩ := (crossing_passesOver_iff_pos c hc hc1 h0 _ r).1 hqr
      exact h01 (congrArg Prod.fst (Sum.inr.inj h)).symm

/-- No point of the crossing is at a critical level: both strands rise with vertical velocity
`1`. -/
theorem crossing_velocity_two_ne_zero (p : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).velocity p 2 ≠ 0 := by
  obtain ⟨j, s, rfl⟩ := crossing_point p
  have h : (crossing c hc hc1).velocity (.inr (j, s)) 2 = 1 := deriv_crossing_arc_two c hc hc1 j s
  rw [h]
  exact one_ne_zero

/-- No point of the crossing lies strictly left of the double point at its level: the two points
of the level `1/2` are the two middles, over the double point itself. -/
theorem crossing_leftCount_half (j : Fin 2) :
    (crossing c hc hc1).leftCount (.inr (j, half)) = 0 := by
  have h : {r | ((crossing c hc hc1).projection r).2 =
      ((crossing c hc hc1).projection (.inr (j, half))).2 ∧
      ((crossing c hc hc1).projection r).1 <
        ((crossing c hc hc1).projection (.inr (j, half))).1} = ∅ := by
    ext r
    obtain ⟨j', s', rfl⟩ := crossing_point r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt,
      crossing_projection]
    intro hs
    have hs' : (s' : ℝ) = 1 / 2 := hs
    fin_cases j <;> fin_cases j' <;> simp [half, hs'] <;> norm_num
  rw [leftCount, h, ncard_empty]

/-- At the double point the first strand, which rises to the right, crosses the second with the
sign `+1` when it is in front. -/
theorem crossing_downSign_zero_one :
    (crossing c hc hc1).downSign (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) = 1 := by
  rw [downSign]
  simp only [crossing_velocity_zero, crossing_velocity_one]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- At the double point the second strand, which rises to the left, crosses the first with the
sign `-1` when it is in front. -/
theorem crossing_downSign_one_zero :
    (crossing c hc hc1).downSign (.inr ((1 : Fin 2), half)) (.inr ((0 : Fin 2), half)) = -1 := by
  rw [downSign]
  simp only [crossing_velocity_zero, crossing_velocity_one]
  norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

end Tangle

namespace TangleSkeleton

variable {X : TangleSkeleton}

/-- A reparametrisation maps every arc onto itself. -/
theorem Reparam.exists_toFun_inr (σ : X.Reparam) (j : Fin X.arcs) (t : unitInterval) :
    ∃ s : unitInterval, σ.toFun (.inr (j, s)) = .inr (j, t) := by
  have hsub : Icc (σ.arc j 0) (σ.arc j 1) ⊆ σ.arc j '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one (σ.arc_continuous j).continuousOn
  obtain ⟨s, hs, hst⟩ := hsub (by rw [σ.arc_zero, σ.arc_one]; exact t.2)
  refine ⟨⟨s, hs⟩, ?_⟩
  show Sum.inr (j, projIcc 0 1 zero_le_one (σ.arc j s)) = _
  rw [hst, projIcc_val]

end TangleSkeleton

namespace TangleDiagram

/-- Whether a two-strand diagram has a crossing: some point of a tangle representing it passes
over another. This does not depend on the representing tangle. -/
def HasCrossing : TangleDiagram (TangleSkeleton.twist 2) → Prop :=
  Quot.lift (fun T => ∃ p q, T.1.PassesOver p q) fun T T' h => propext <| by
    obtain ⟨-, σ, -, hσ⟩ := h
    constructor
    · rintro ⟨p, q, hpq⟩
      exact ⟨σ.toFun p, σ.toFun q, (hσ p q).2 hpq⟩
    · rintro ⟨p', q', hpq⟩
      obtain ⟨j, t, rfl⟩ := Tangle.crossing_point p'
      obtain ⟨j', t', rfl⟩ := Tangle.crossing_point q'
      obtain ⟨s, hs⟩ := σ.exists_toFun_inr j t
      obtain ⟨s', hs'⟩ := σ.exists_toFun_inr j' t'
      rw [← hs, ← hs'] at hpq
      exact ⟨_, _, (hσ _ _).1 hpq⟩

/-- The diagram of a tangle has a crossing exactly when the tangle has one. -/
theorem hasCrossing_mk (T : {T : Tangle (TangleSkeleton.twist 2) // T.IsInGeneralPosition}) :
    HasCrossing (mk T) ↔ ∃ p q, T.1.PassesOver p q :=
  Iff.rfl

end TangleDiagram

/-! ### The sign of the crossing does not depend on the representing tangle -/

namespace Tangle

variable {X : TangleSkeleton}

/-- A coordinate of the velocity at a point of an arc is the derivative of that coordinate. -/
theorem velocity_inr_apply (T : Tangle X) (j : Fin X.arcs) (s : unitInterval) (i : Fin 3) :
    T.velocity (.inr (j, s)) i = deriv (fun t => T.arc j t i) s := by
  have hf : HasDerivAt (T.arc j) (deriv (T.arc j) s) s :=
    ((T.arc_contDiff j).differentiable (by simp) _).hasDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (s : ℝ) hf).deriv.symm

/-- Where the projection of an arc runs on the line `x = a + b z`, its velocity has
`v₀ = b v₂`. -/
theorem velocity_zero_of_line (T : Tangle X) (j : Fin X.arcs) (a b : ℝ)
    (h : ∀ s : unitInterval,
      (T.projection (.inr (j, s))).1 = a + b * (T.projection (.inr (j, s))).2)
    (s : unitInterval) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) :
    T.velocity (.inr (j, s)) 0 = b * T.velocity (.inr (j, s)) 2 := by
  rw [velocity_inr_apply, velocity_inr_apply]
  have hev : (fun t => T.arc j t 0) =ᶠ[nhds (s : ℝ)] fun t => a + b * T.arc j t 2 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact h ⟨t, ht.1.le, ht.2.le⟩
  have hd : DifferentiableAt ℝ (fun t => T.arc j t 2) (s : ℝ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (s : ℝ)
      ((T.arc_contDiff j).differentiable (by simp) _).hasDerivAt).differentiableAt
  rw [hev.deriv_eq, deriv_const_add', deriv_const_mul _ hd]

/-- The ends of an arc lie on the top line or on the bottom line. -/
theorem arc_end_two (T : Tangle X) (j : Fin X.arcs) (b : Bool) :
    T.arc j (if b then 1 else 0) 2 = T.height ∨ T.arc j (if b then 1 else 0) 2 = 0 := by
  rw [T.arc_end]
  rcases X.ends (j, b) with k | k
  · exact .inl rfl
  · exact .inr rfl

/-- A point of an arc strictly between the bottom and the top line is an inner point. -/
theorem mem_Ioo_of_arc_two (T : Tangle X) (j : Fin X.arcs) (s : unitInterval)
    (h0 : T.arc j s 2 ≠ 0) (h1 : T.arc j s 2 ≠ T.height) : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne s.2.1 fun h => ?_, lt_of_le_of_ne s.2.2 fun h => ?_⟩
  · rcases T.arc_end_two j false with e | e
    · exact h1 (by rw [← h]; exact e)
    · exact h0 (by rw [← h]; exact e)
  · rcases T.arc_end_two j true with e | e
    · exact h1 (by rw [h]; exact e)
    · exact h0 (by rw [h]; exact e)

/-- A two-strand tangle of height `1` is a cross with the strand `j` in front: the first strand
projects into the line `x = 1 + z`, the second into the line `x = 2 - z`, and wherever a point
passes over another, the upper point lies on the strand `j` and the lower one on the other. -/
def IsCrossOver (j : Fin 2) (T : Tangle (TangleSkeleton.twist 2)) : Prop :=
  T.height = 1 ∧
    (∀ s : unitInterval, (T.projection (.inr ((0 : Fin 2), s))).1 =
      1 + (T.projection (.inr ((0 : Fin 2), s))).2) ∧
    (∀ s : unitInterval, (T.projection (.inr ((1 : Fin 2), s))).1 =
      2 - (T.projection (.inr ((1 : Fin 2), s))).2) ∧
    ∀ p q, T.PassesOver p q → ∃ s s' : unitInterval, p = .inr (j, s) ∧ q = .inr (j.rev, s')

/-- A tangle with the same diagram as a cross with the strand `j` in front is one. -/
theorem IsCrossOver.of_sameDiagram {j : Fin 2} {T T' : Tangle (TangleSkeleton.twist 2)}
    (h : T.SameDiagram T') (hT : T.IsCrossOver j) : T'.IsCrossOver j := by
  obtain ⟨hh, σ, hproj, hover⟩ := h
  refine ⟨hh ▸ hT.1, fun s => ?_, fun s => ?_, fun p' q' hpq => ?_⟩
  · obtain ⟨s₀, hs₀⟩ := σ.exists_toFun_inr (0 : Fin 2) s
    have e := congrFun hproj (.inr ((0 : Fin 2), s₀))
    rw [comp_apply, hs₀] at e
    rw [e]
    exact hT.2.1 s₀
  · obtain ⟨s₀, hs₀⟩ := σ.exists_toFun_inr (1 : Fin 2) s
    have e := congrFun hproj (.inr ((1 : Fin 2), s₀))
    rw [comp_apply, hs₀] at e
    rw [e]
    exact hT.2.2.1 s₀
  · obtain ⟨j₁, t, rfl⟩ := crossing_point p'
    obtain ⟨j₂, t', rfl⟩ := crossing_point q'
    obtain ⟨s, hs⟩ := σ.exists_toFun_inr j₁ t
    obtain ⟨s', hs'⟩ := σ.exists_toFun_inr j₂ t'
    rw [← hs, ← hs'] at hpq
    obtain ⟨u, u', hu, hu'⟩ := hT.2.2.2 _ _ ((hover _ _).1 hpq)
    obtain rfl : j₁ = j := congrArg Prod.fst (Sum.inr.inj hu)
    obtain rfl : j₂ = j₁.rev := congrArg Prod.fst (Sum.inr.inj hu')
    exact ⟨t, t', rfl, rfl⟩

/-- A tangle whose diagram is that of a cross with the strand `j` in front is one. -/
theorem IsCrossOver.of_sameDiagram' {j : Fin 2} {T T' : Tangle (TangleSkeleton.twist 2)}
    (h : T.SameDiagram T') (hT : T'.IsCrossOver j) : T.IsCrossOver j := by
  obtain ⟨hh, σ, hproj, hover⟩ := h
  refine ⟨hh.trans hT.1, fun s => ?_, fun s => ?_, fun p q hpq => ?_⟩
  · rw [← hproj]
    exact hT.2.1 _
  · rw [← hproj]
    exact hT.2.2.1 _
  · obtain ⟨j₁, t, rfl⟩ := crossing_point p
    obtain ⟨j₂, t', rfl⟩ := crossing_point q
    obtain ⟨u, u', hu, hu'⟩ := hT.2.2.2 _ _ ((hover _ _).2 hpq)
    obtain rfl : j₁ = j := congrArg Prod.fst (Sum.inr.inj hu)
    obtain rfl : j₂ = j₁.rev := congrArg Prod.fst (Sum.inr.inj hu')
    exact ⟨t, t', rfl, rfl⟩

/-- The level `1/2` of the double point of a cross, and the parameters there are inner. -/
theorem IsCrossOver.mem_Ioo {j : Fin 2} {T : Tangle (TangleSkeleton.twist 2)}
    (hT : T.IsCrossOver j) {s s' : unitInterval}
    (h : T.projection (.inr ((0 : Fin 2), s)) = T.projection (.inr ((1 : Fin 2), s'))) :
    (s : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (s' : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hx : (T.projection (.inr ((0 : Fin 2), s))).1 = (T.projection (.inr ((1 : Fin 2), s'))).1 :=
    congrArg Prod.fst h
  have hz : (T.projection (.inr ((0 : Fin 2), s))).2 = (T.projection (.inr ((1 : Fin 2), s'))).2 :=
    congrArg Prod.snd h
  have e0 := hT.2.1 s
  have e1 := hT.2.2.1 s'
  have hzs : T.arc (0 : Fin 2) s 2 = 1 / 2 := by
    change (T.projection (.inr ((0 : Fin 2), s))).2 = 1 / 2
    linarith
  have hzs' : T.arc (1 : Fin 2) s' 2 = 1 / 2 := by
    change (T.projection (.inr ((1 : Fin 2), s'))).2 = 1 / 2
    linarith
  exact ⟨T.mem_Ioo_of_arc_two (0 : Fin 2) s (by rw [hzs]; norm_num) (by rw [hzs, hT.1]; norm_num),
    T.mem_Ioo_of_arc_two (1 : Fin 2) s' (by rw [hzs']; norm_num) (by rw [hzs', hT.1]; norm_num)⟩

/-- The velocities at the double point of a cross: `v₀ = v₂` on the first strand and `v₀ = -v₂`
on the second. -/
theorem IsCrossOver.velocity {j : Fin 2} {T : Tangle (TangleSkeleton.twist 2)}
    (hT : T.IsCrossOver j) {s s' : unitInterval}
    (h : T.projection (.inr ((0 : Fin 2), s)) = T.projection (.inr ((1 : Fin 2), s'))) :
    T.velocity (.inr ((0 : Fin 2), s)) 0 = T.velocity (.inr ((0 : Fin 2), s)) 2 ∧
      T.velocity (.inr ((1 : Fin 2), s')) 0 = -T.velocity (.inr ((1 : Fin 2), s')) 2 := by
  obtain ⟨hs, hs'⟩ := hT.mem_Ioo h
  have h0 := T.velocity_zero_of_line (0 : Fin 2) 1 1 (fun s => by rw [hT.2.1 s, one_mul]) s hs
  have h1 := T.velocity_zero_of_line (1 : Fin 2) 2 (-1) (fun s => by rw [hT.2.2.1 s]; ring) s' hs'
  rw [one_mul] at h0
  rw [neg_one_mul] at h1
  exact ⟨h0, h1⟩

/-- In a cross without critical level whose first strand, rising to the right, is in front, the
crossing has the sign `+1`. -/
theorem IsCrossOver.downSign_zero {T : Tangle (TangleSkeleton.twist 2)}
    (hT : T.IsCrossOver 0) (hv : ∀ p, T.velocity p 2 ≠ 0) {p q : (TangleSkeleton.twist 2).Point}
    (hpq : T.PassesOver p q) : T.downSign p q = 1 := by
  obtain ⟨s, s', rfl, hq⟩ := hT.2.2.2 p q hpq
  have hrev : (0 : Fin 2).rev = 1 := rfl
  rw [hrev] at hq
  subst hq
  obtain ⟨h0, h1⟩ := hT.velocity hpq.1
  have hne := hv (.inr ((0 : Fin 2), s))
  have hne' := hv (.inr ((1 : Fin 2), s'))
  rw [Tangle.downSign]
  simp only []
  rw [h0, h1, if_pos]
  have e : (T.velocity (.inr ((0 : Fin 2), s)) 2 * T.velocity (.inr ((1 : Fin 2), s')) 2 -
      T.velocity (.inr ((0 : Fin 2), s)) 2 * -T.velocity (.inr ((1 : Fin 2), s')) 2) *
      (T.velocity (.inr ((0 : Fin 2), s)) 2 * T.velocity (.inr ((1 : Fin 2), s')) 2) =
      2 * (T.velocity (.inr ((0 : Fin 2), s)) 2 * T.velocity (.inr ((1 : Fin 2), s')) 2) ^ 2 := by
    ring
  rw [e]
  positivity

/-- In a cross without critical level whose second strand, rising to the left, is in front, the
crossing has the sign `-1`. -/
theorem IsCrossOver.downSign_one {T : Tangle (TangleSkeleton.twist 2)}
    (hT : T.IsCrossOver 1) (hv : ∀ p, T.velocity p 2 ≠ 0) {p q : (TangleSkeleton.twist 2).Point}
    (hpq : T.PassesOver p q) : T.downSign p q = -1 := by
  obtain ⟨s', s, rfl, hq⟩ := hT.2.2.2 p q hpq
  have hrev : (1 : Fin 2).rev = 0 := rfl
  rw [hrev] at hq
  subst hq
  obtain ⟨h0, h1⟩ := hT.velocity hpq.1.symm
  have hne := hv (.inr ((0 : Fin 2), s))
  have hne' := hv (.inr ((1 : Fin 2), s'))
  rw [Tangle.downSign]
  simp only []
  rw [h0, h1, if_neg]
  have e : (-T.velocity (.inr ((1 : Fin 2), s')) 2 * T.velocity (.inr ((0 : Fin 2), s)) 2 -
      T.velocity (.inr ((1 : Fin 2), s')) 2 * T.velocity (.inr ((0 : Fin 2), s)) 2) *
      (T.velocity (.inr ((1 : Fin 2), s')) 2 * T.velocity (.inr ((0 : Fin 2), s)) 2) =
      -(2 *
        (T.velocity (.inr ((1 : Fin 2), s')) 2 * T.velocity (.inr ((0 : Fin 2), s)) 2) ^ 2) := by
    ring
  rw [e, not_lt, neg_nonpos]
  positivity

end Tangle

namespace TangleDiagram

/-- Whether a two-strand diagram of height `1` is a cross with the strand `j` in front
(`Tangle.IsCrossOver`): a property of the diagram, not of the tangle representing it. -/
def IsCrossOver (j : Fin 2) : TangleDiagram (TangleSkeleton.twist 2) → Prop :=
  Quot.lift (fun T => T.1.IsCrossOver j) fun _ _ h =>
    propext ⟨Tangle.IsCrossOver.of_sameDiagram h, Tangle.IsCrossOver.of_sameDiagram' h⟩

/-- The diagram of a tangle is a cross with the strand `j` in front exactly when the tangle
is. -/
theorem isCrossOver_mk (j : Fin 2)
    (T : {T : Tangle (TangleSkeleton.twist 2) // T.IsInGeneralPosition}) :
    IsCrossOver j (mk T) ↔ T.1.IsCrossOver j :=
  Iff.rfl

end TangleDiagram

namespace Tangle

variable (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- For `c > 0` the crossing is a cross with the first strand in front. -/
theorem crossing_isCrossOver_of_pos (h0 : 0 < c) :
    (crossing c hc hc1).IsCrossOver 0 := by
  refine ⟨rfl, fun s => ?_, fun s => ?_, fun p q hpq => ?_⟩
  · rw [crossing_projection]
    rfl
  · rw [crossing_projection]
    rfl
  · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_pos c hc hc1 h0 p q).1 hpq
    exact ⟨half, half, rfl, rfl⟩

/-- For `c < 0` the crossing is a cross with the second strand in front. -/
theorem crossing_isCrossOver_of_neg (h0 : c < 0) :
    (crossing c hc hc1).IsCrossOver 1 := by
  refine ⟨rfl, fun s => ?_, fun s => ?_, fun p q hpq => ?_⟩
  · rw [crossing_projection]
    rfl
  · rw [crossing_projection]
    rfl
  · obtain ⟨rfl, rfl⟩ := (crossing_passesOver_iff_neg c hc hc1 h0 p q).1 hpq
    exact ⟨half, half, rfl, rfl⟩

end Tangle

namespace TangleDiagram

variable (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- For `c > 0` the diagram of the crossing is `X⁺_{1,2}`: one crossing of sign `+1`, no critical
level, no point left of the crossing. -/
theorem crossing_isXPiece_of_pos (h0 : 0 < c) :
    (mk ⟨Tangle.crossing c hc hc1, Tangle.crossing_generalPosition c hc hc1⟩).IsXPiece 1 1 2 := by
  refine ⟨rfl, rfl, _, rfl, Tangle.crossing_velocity_two_ne_zero c hc hc1,
    .inr ((0 : Fin 2), Tangle.half), .inr ((1 : Fin 2), Tangle.half), ?_, ?_,
    Tangle.crossing_downSign_zero_one c hc hc1⟩
  · ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    exact Tangle.crossing_passesOver_iff_pos c hc hc1 h0 p q
  · rw [Tangle.crossing_leftCount_half]

/-- For `c < 0` the diagram of the crossing is `X⁻_{1,2}`: the strand rising to the left is in
front. -/
theorem crossing_isXPiece_of_neg (h0 : c < 0) :
    (mk ⟨Tangle.crossing c hc hc1, Tangle.crossing_generalPosition c hc hc1⟩).IsXPiece
      (-1) 1 2 := by
  refine ⟨rfl, rfl, _, rfl, Tangle.crossing_velocity_two_ne_zero c hc hc1,
    .inr ((1 : Fin 2), Tangle.half), .inr ((0 : Fin 2), Tangle.half), ?_, ?_,
    Tangle.crossing_downSign_one_zero c hc hc1⟩
  · ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    exact Tangle.crossing_passesOver_iff_neg c hc hc1 h0 p q
  · rw [Tangle.crossing_leftCount_half]

/-- The sign of the crossing as a piece is fixed by the strand in front. -/
theorem crossing_isXPiece_sign {ε : ℤˣ} {k n : ℕ}
    (h : (mk ⟨Tangle.crossing c hc hc1, Tangle.crossing_generalPosition c hc hc1⟩).IsXPiece
      ε k n) : ε = if 0 < c then 1 else -1 := by
  obtain ⟨-, -, T, hT, hv, p, q, hset, -, hsign⟩ := h
  have hpq : T.1.PassesOver p q := by
    have hmem : (p, q) ∈ {c | T.1.PassesOver c.1 c.2} := by rw [hset]; rfl
    exact hmem
  rw [← hsign]
  rcases lt_or_gt_of_ne hc with h0 | h0
  · have hI : (mk T).IsCrossOver 1 := by
      rw [hT]
      exact Tangle.crossing_isCrossOver_of_neg c hc hc1 h0
    rw [if_neg (not_lt.2 h0.le)]
    exact Tangle.IsCrossOver.downSign_one hI hv hpq
  · have hI : (mk T).IsCrossOver 0 := by
      rw [hT]
      exact Tangle.crossing_isCrossOver_of_pos c hc hc1 h0
    rw [if_pos h0]
    exact Tangle.IsCrossOver.downSign_zero hI hv hpq

/-- A piece `X` has as many points on the top line as on the bottom line, so it is not a piece
`U`. -/
theorem IsXPiece.not_isUPiece {X : TangleSkeleton} {D : TangleDiagram X} {ε : ℤˣ} {k n : ℕ}
    (h : D.IsXPiece ε k n) (k' n' : ℕ) : ¬ D.IsUPiece k' n' := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨h3, h4, -⟩ := h
  omega

/-- A piece `X` is not a piece `V`. -/
theorem IsXPiece.not_isVPiece {X : TangleSkeleton} {D : TangleDiagram X} {ε : ℤˣ} {k n : ℕ}
    (h : D.IsXPiece ε k n) (k' n' : ℕ) : ¬ D.IsVPiece k' n' := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨h3, h4, -⟩ := h
  omega

/-- A piece `U` is not a piece `V`. -/
theorem IsUPiece.not_isVPiece {X : TangleSkeleton} {D : TangleDiagram X} {k n : ℕ}
    (h : D.IsUPiece k n) (k' n' : ℕ) : ¬ D.IsVPiece k' n' := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨h3, h4, -⟩ := h
  omega

end TangleDiagram

namespace Tangle

open Kontsevich.RoundUnknot

variable {X : TangleSkeleton}

/-- An arc whose two ends lie at one height has a critical level (Rolle). -/
theorem exists_velocity_two_eq_zero (T : Tangle X) (j : Fin X.arcs)
    (h : T.arc j 0 2 = T.arc j 1 2) : ∃ p, T.velocity p 2 = 0 := by
  have hc : Continuous fun t => T.arc j t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (T.arc_contDiff j).continuous
  obtain ⟨s, hs, hd⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn h
  exact ⟨.inr (j, ⟨s, hs.1.le, hs.2.le⟩), (T.velocity_inr_apply j ⟨s, hs.1.le, hs.2.le⟩ 2).trans hd⟩

/-- Every tangle on the skeleton of a minimum has a critical level: the two ends of its arc lie
on the top line. -/
theorem exists_velocity_two_eq_zero_minSkel (T : Tangle minSkel) : ∃ p, T.velocity p 2 = 0 := by
  refine T.exists_velocity_two_eq_zero (0 : Fin 1) ?_
  have h0 := T.arc_end (0 : Fin 1) false
  have h1 := T.arc_end (0 : Fin 1) true
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [h0, h1]
  rfl

/-- Every tangle on the skeleton of a maximum has a critical level: the two ends of its arc lie
on the bottom line. -/
theorem exists_velocity_two_eq_zero_maxSkel (T : Tangle maxSkel) : ∃ p, T.velocity p 2 = 0 := by
  refine T.exists_velocity_two_eq_zero (0 : Fin 1) ?_
  have h0 := T.arc_end (0 : Fin 1) false
  have h1 := T.arc_end (0 : Fin 1) true
  simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
  rw [h0, h1]
  rfl

end Tangle

namespace Tangle

variable (n : ℕ)

/-- The vertical strands are in general position: they have no double point. -/
theorem verticalStrands_generalPosition : (verticalStrands n).toTangle.IsInGeneralPosition :=
  Kontsevich.RoundUnknot.isInGeneralPosition_of_flat _ (verticalStrands_flat n)
    (fun i => i.elim0) fun k s =>
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (verticalStrands_deriv n k s)).trans rfl

/-- The vertical strands have no critical level. -/
theorem verticalStrands_velocity_two_ne_zero
    (p : (TangleSkeleton.permStrands (verticalStrands n).perm).Point) :
    (verticalStrands n).toTangle.velocity p 2 ≠ 0 := by
  obtain ⟨k, s, rfl⟩ := (verticalStrands n).exists_eq_inr p
  have h : (verticalStrands n).toTangle.velocity (.inr (k, s)) 2 = 1 := by
    show deriv ((verticalStrands n).toTangle.arc k) s 2 = 1
    rw [verticalStrands_deriv]
    rfl
  rw [h]
  exact one_ne_zero

end Tangle

namespace Tangle

/-- The only double point of the picture is the crossing of the second and the third strand. -/
theorem crossingRightOfStrand_passesOver_iff (p q : (TangleSkeleton.permStrands
      crossingRightOfStrand.perm).Point) :
    crossingRightOfStrand.toTangle.PassesOver p q ↔
      p = .inr ((1 : Fin 3), half) ∧ q = .inr ((2 : Fin 3), half) := by
  constructor
  · obtain ⟨k, s, rfl⟩ := crossingRightOfStrand.exists_eq_inr p
    obtain ⟨l, t, rfl⟩ := crossingRightOfStrand.exists_eq_inr q
    rintro ⟨hp, hy⟩
    obtain rfl : s = t := Subtype.ext (congrArg Prod.snd hp)
    have hx : crossingRightOfStrand.x k s = crossingRightOfStrand.x l s := congrArg Prod.fst hp
    change crossingRightOfStrand.y k s < crossingRightOfStrand.y l s at hy
    obtain ⟨h0, h1⟩ := s.2
    fin_cases k <;> fin_cases l <;> simp [crossingRightOfStrand] at hx hy <;>
      try (exfalso; nlinarith)
    obtain rfl : s = half := Subtype.ext (show (s : ℝ) = 1 / 2 by linarith)
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨Prod.ext ?_ rfl, ?_⟩
    · show crossingRightOfStrand.x 1 half = crossingRightOfStrand.x 2 half
      simp [crossingRightOfStrand, half]
      norm_num
    · show crossingRightOfStrand.y 1 half < crossingRightOfStrand.y 2 half
      simp [crossingRightOfStrand, half]
      norm_num

/-- The crossing with a strand on its left is in general position. -/
theorem crossingRightOfStrand_generalPosition :
    crossingRightOfStrand.toTangle.IsInGeneralPosition where
  circ_regular i := i.elim0
  arc_regular k s _ c h := by
    change Fin 3 at k
    rw [deriv_crossingRightOfStrand] at h
    have h2 := congrArg (· 2) h
    have h1 := congrArg (· 1) h
    simp at h2
    simp [← h2] at h1
  transverse p q h := by
    obtain ⟨rfl, rfl⟩ := (crossingRightOfStrand_passesOver_iff p q).1 h
    show deriv (crossingRightOfStrand.toTangle.arc (1 : Fin 3)) half 0 *
      deriv (crossingRightOfStrand.toTangle.arc (2 : Fin 3)) half 2 ≠
      deriv (crossingRightOfStrand.toTangle.arc (1 : Fin 3)) half 2 *
      deriv (crossingRightOfStrand.toTangle.arc (2 : Fin 3)) half 0
    rw [deriv_crossingRightOfStrand, deriv_crossingRightOfStrand]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  no_triple p q r h h' := by
    obtain ⟨-, rfl⟩ := (crossingRightOfStrand_passesOver_iff p q).1 h
    obtain ⟨e, -⟩ := (crossingRightOfStrand_passesOver_iff _ r).1 h'
    exact absurd (congrArg Prod.fst (Sum.inr.inj e)) (by decide : (2 : Fin 3) ≠ 1)

/-- The points strictly left of the crossing at its level: the point of the vertical strand. -/
theorem crossingRightOfStrand_leftCount :
    crossingRightOfStrand.toTangle.leftCount (.inr ((1 : Fin 3), half)) = 1 := by
  rw [leftCount, ncard_eq_one]
  refine ⟨.inr ((0 : Fin 3), half), Set.ext fun r => ?_⟩
  obtain ⟨k, s, rfl⟩ := crossingRightOfStrand.exists_eq_inr r
  show (s : ℝ) = (half : ℝ) ∧ crossingRightOfStrand.x k s < crossingRightOfStrand.x 1 half ↔
    (Sum.inr (k, s) : (TangleSkeleton.permStrands crossingRightOfStrand.perm).Point) =
      Sum.inr ((0 : Fin 3), half)
  constructor
  · rintro ⟨hs, hx⟩
    obtain rfl : s = half := Subtype.ext hs
    fin_cases k
    · rfl
    · exact absurd hx (lt_irrefl _)
    · simp [crossingRightOfStrand, half] at hx
      norm_num at hx
  · intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    refine ⟨rfl, ?_⟩
    simp [crossingRightOfStrand, half]
    norm_num

end Tangle

namespace TangleDiagram

/-- The crossing with a strand on its left is `X⁺_{2,3}`. -/
theorem crossingRightOfStrand_isXPiece :
    (mk ⟨Tangle.crossingRightOfStrand.toTangle,
      Tangle.crossingRightOfStrand_generalPosition⟩).IsXPiece 1 2 3 := by
  refine ⟨rfl, rfl, _, rfl, fun p => ?_, .inr ((1 : Fin 3), Tangle.half),
    .inr ((2 : Fin 3), Tangle.half), ?_, ?_, ?_⟩
  · obtain ⟨k, s, rfl⟩ := Tangle.crossingRightOfStrand.exists_eq_inr p
    show deriv (Tangle.crossingRightOfStrand.toTangle.arc k) s 2 ≠ 0
    rw [Tangle.deriv_crossingRightOfStrand]
    simp
  · ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    exact Tangle.crossingRightOfStrand_passesOver_iff p q
  · rw [Tangle.crossingRightOfStrand_leftCount]
  · have e1 : Tangle.crossingRightOfStrand.toTangle.velocity (.inr ((1 : Fin 3), Tangle.half)) =
        !₂[(1 : ℝ), 0, 1] := by
      show deriv (Tangle.crossingRightOfStrand.toTangle.arc (1 : Fin 3)) _ = _
      rw [Tangle.deriv_crossingRightOfStrand]
      simp
    have e2 : Tangle.crossingRightOfStrand.toTangle.velocity (.inr ((2 : Fin 3), Tangle.half)) =
        !₂[(-1 : ℝ), 0, 1] := by
      show deriv (Tangle.crossingRightOfStrand.toTangle.arc (2 : Fin 3)) _ = _
      rw [Tangle.deriv_crossingRightOfStrand]
      simp [Tangle.half]
    rw [Tangle.downSign]
    simp only [e1, e2]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

open Kontsevich.RoundUnknot

end TangleDiagram
