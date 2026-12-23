/-
Plane diagrams moved along the rays from the origin.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet

/-!
# Plane diagrams moved along the rays from the origin

A plane diagram that avoids the origin may be moved along the rays from it, the distance `r`
becoming `1 + r / 4`.  All points are then farther than `1` from the origin, and the diagram keeps
its annular codes.

## Main definitions

* `Diagram.PlaneDiagram.outward`: the moved diagram.

## Main results

* `Diagram.AnnularPD.Presents.outward`: it has the same annular codes.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

variable {k : ℕ}

/-- The point moved along its ray from the distance `r` to the distance `1 + r / 4`. -/
def moveOutward (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖p‖⁻¹ + 1 / 4) • p

theorem moveOutward_factor_pos (p : EuclideanSpace ℝ (Fin 2)) : 0 < ‖p‖⁻¹ + 1 / 4 := by
  positivity

theorem norm_moveOutward {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ‖moveOutward p‖ = 1 + ‖p‖ / 4 := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [moveOutward, norm_smul, Real.norm_of_nonneg (moveOutward_factor_pos p).le]
  field_simp

theorem moveOutward_injective {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : moveOutward p = moveOutward q) : p = q := by
  have e : ‖p‖ = ‖q‖ := by
    have := congrArg norm h
    rw [norm_moveOutward hp, norm_moveOutward hq] at this
    linarith
  rw [moveOutward, moveOutward, e] at h
  exact smul_right_injective _ (moveOutward_factor_pos q).ne' h

/-- The differential of the motion at `p`, on the vector `v`. -/
def outwardVector (p v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖p‖⁻¹ + 1 / 4) • v - (inner ℝ p v / ‖p‖ ^ 3) • p

theorem hasDerivAt_moveOutward {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f v t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => moveOutward (f s)) (outwardVector (f t) v) t := by
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 : HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) v / ‖f t‖) t := by
    have h2 := (hf.norm_sq).sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    convert h2 using 1
    field_simp
  have h3 := ((h1.inv hn).add_const (1 / 4)).smul hf
  refine h3.congr_deriv ?_
  rw [outwardVector, sub_eq_add_neg, ← neg_smul, Pi.inv_apply]
  congr 2
  field_simp

/-- At one point the pairs of moved vectors have the signs of the pairs. -/
theorem planeDet_outwardVector {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (outwardVector p u) (outwardVector p v) =
      (‖p‖⁻¹ + 1 / 4) / 4 * planeDet u v := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have hi : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ p w = p 0 * w 0 + p 1 * w 1 := fun w => by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  simp only [planeDet, outwardVector, hi, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (16 * ‖p‖ ^ 2 + 4 * ‖p‖ ^ 3) * (u 0 * v 1 - u 1 * v 0) * h2

theorem outwardVector_ne_zero {p v : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (hv : v ≠ 0) :
    outwardVector p v ≠ 0 := fun h => hv <| by
  have h1 := planeDet_outwardVector hp v !₂[-v 1, v 0]
  rw [h, show planeDet 0 _ = 0 by simp [planeDet]] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left
    (div_pos (moveOutward_factor_pos p) four_pos).ne'
  have h3 : v 0 * v 0 + v 1 * v 1 = 0 := by simpa [planeDet] using h2
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h3
  ext a
  fin_cases a
  exacts [mul_self_eq_zero.1 h4, mul_self_eq_zero.1 h5]

theorem planeDet_outwardVector_moveOutward (p u : EuclideanSpace ℝ (Fin 2)) :
    planeDet (outwardVector p u) (moveOutward p) = (‖p‖⁻¹ + 1 / 4) ^ 2 * planeDet u p := by
  simp only [planeDet, outwardVector, moveOutward, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

namespace PlaneDiagram

/-- **A plane diagram moved outwards** along the rays from the origin, which it avoids: the distance
`r` becomes `1 + r / 4`. -/
def outward (D : PlaneDiagram k) (hX : ∀ i t, D i t ≠ 0) : PlaneDiagram k :=
  have hd (i : Fin k) (t : ℝ) :
      deriv (fun s => moveOutward (D i s)) t = outwardVector (D i t) (deriv (D i) t) :=
    (hasDerivAt_moveOutward ((D.contDiff i).differentiable (by simp) t).hasDerivAt (hX i t)).deriv
  have he {i j : Fin k} {s t : ℝ} (h : moveOutward (D i s) = moveOutward (D j t)) : D i s = D j t :=
    moveOutward_injective (hX i s) (hX j t) h
  { toFun := fun i t => moveOutward (D i t)
    contDiff' := fun i => by
      unfold moveOutward
      exact ((((D.contDiff i).norm ℝ (hX i)).inv fun t => norm_ne_zero_iff.2 (hX i t)).add
        contDiff_const).smul (D.contDiff i)
    periodic' := fun i t => congrArg moveOutward (D.periodic i t)
    deriv_ne_zero' := fun i t => by
      rw [hd]
      exact outwardVector_ne_zero (hX i t) (D.deriv_ne_zero i t)
    transversal' := fun i j s t h hne => linearIndependent_of_planeDet_ne_zero <| by
      rw [hd, hd, he h, planeDet_outwardVector (hX j t)]
      exact mul_ne_zero (div_pos (moveOutward_factor_pos _) four_pos).ne'
        (planeDet_ne_zero_of_linearIndependent (D.transversal (he h) hne))
    no_triple' := fun i j k s t u h h' => D.no_triple (he h) (he h')
    IsOver := D.IsOver
    isOver_periodic' := D.isOver_periodic'
    isOver_crossing' := fun i s h =>
      let ⟨j, t, e, hne⟩ := D.isOver_crossing' i s h
      ⟨j, t, congrArg moveOutward e, hne⟩
    isOver_xor' := fun i j s t h hne => D.isOver_xor' i j s t (he h) hne }

@[simp]
theorem outward_apply (D : PlaneDiagram k) (hX : ∀ i t, D i t ≠ 0) (i : Fin k) (t : ℝ) :
    D.outward hX i t = moveOutward (D i t) := rfl

variable {D : PlaneDiagram k} {hX : ∀ i t, D i t ≠ 0}

theorem deriv_outward (i : Fin k) (t : ℝ) :
    deriv (D.outward hX i) t = outwardVector (D i t) (deriv (D i) t) :=
  (hasDerivAt_moveOutward ((D.contDiff i).differentiable (by simp) t).hasDerivAt (hX i t)).deriv

/-- The moved points are equal when the points are. -/
theorem outward_eq_iff {i j : Fin k} {s t : ℝ} :
    D.outward hX i s = D.outward hX j t ↔ D i s = D j t :=
  ⟨moveOutward_injective (hX i s) (hX j t), congrArg moveOutward⟩

/-- The crossings are moved. -/
theorem outward_mem_crossings_iff {i : Fin k} {t : ℝ} :
    D.outward hX i t ∈ (D.outward hX).crossings ↔ D i t ∈ D.crossings :=
  ⟨fun ⟨j, l, s, u, h, h', hne⟩ => ⟨j, l, s, u, outward_eq_iff.1 h, outward_eq_iff.1 h', hne⟩,
    fun ⟨j, l, s, u, h, h', hne⟩ => ⟨j, l, s, u, outward_eq_iff.2 h, outward_eq_iff.2 h', hne⟩⟩

/-- At one point the pairs of velocities keep their signs. -/
theorem planeDet_deriv_outward_pos_iff {i j : Fin k} {s t : ℝ} (h : D i s = D j t) :
    0 < planeDet (deriv (D.outward hX i) s) (deriv (D.outward hX j) t) ↔
      0 < planeDet (deriv (D i) s) (deriv (D j) t) := by
  rw [deriv_outward, deriv_outward, h, planeDet_outwardVector (hX j t)]
  exact mul_pos_iff_of_pos_left (div_pos (moveOutward_factor_pos _) four_pos)

end PlaneDiagram

open PlaneDiagram

/-- **A diagram moved outwards keeps its annular codes.** -/
theorem AnnularPD.Presents.outward {A : AnnularPD} {o : A.toPD.Orientation} {D : PlaneDiagram k}
    (h : A.Presents o D) : A.Presents o (D.outward h.1) := by
  obtain ⟨hX, comp, par, loop, ⟨m1, m2, m3, m4, m5, m6, m7⟩, ⟨l1, l2⟩, α, hc, hp, g1, g2, g3, g4,
    g5⟩ := h
  have hturn (i : Fin k) (t : ℝ) : planeDet (deriv (D.outward hX i) t) (D.outward hX i t) =
      (‖D i t‖⁻¹ + 1 / 4) ^ 2 * planeDet (deriv (D i) t) (D i t) := by
    rw [deriv_outward, outward_apply, planeDet_outwardVector_moveOutward]
  have hpos (i : Fin k) (t : ℝ) : 0 < planeDet (deriv (D.outward hX i) t) (D.outward hX i t) ↔
      0 < planeDet (deriv (D i) t) (D i t) := by
    rw [hturn]
    exact mul_pos_iff_of_pos_left (pow_pos (moveOutward_factor_pos _) 2)
  have hray (r : ℝ) (c : ℝ) : c • rayPoint α r = rayPoint α (c * r) := by
    ext a
    fin_cases a <;> simp [rayPoint, mul_assoc]
  refine ⟨fun i t h0 => hX i t ?_, comp, par, loop, ⟨m1, fun c => ⟨outward_eq_iff.2 (m2 c).1,
    (m2 c).2⟩, m3, fun c => (m4 c).trans (planeDet_deriv_outward_pos_iff (m2 c).1).symm, ?_,
    fun d hd => ?_, ?_⟩, ⟨l1, fun l t => ?_⟩, α, hc, hp, fun a b hab => ?_, fun m => ?_,
    fun i t ⟨r, hr, e⟩ => ?_, fun m => ?_, fun m => ?_⟩
  · exact (smul_eq_zero.1 (show (‖D i t‖⁻¹ + 1 / 4) • D i t = 0 from h0)).resolve_left
      (moveOutward_factor_pos _).ne'
  · refine ⟨fun c _ => outward_mem_crossings_iff.2 (m5.1 (Set.mem_univ c)),
      fun c hc d hd e => m5.2.1 hc hd (outward_eq_iff.1 e), ?_⟩
    rintro _ ⟨i, j, s, t, rfl, e, hne⟩
    obtain ⟨c, -, e'⟩ := m5.2.2 ⟨i, j, s, t, rfl, outward_eq_iff.1 e, hne⟩
    exact ⟨c, Set.mem_univ c, outward_eq_iff.2 e'⟩
  · obtain ⟨δ, hδ, e, hfree⟩ := m6 d hd
    exact ⟨δ, hδ, e, fun θ hθ h => hfree θ hθ (outward_mem_crossings_iff.1 h)⟩
  · exact m7.trans <| Nat.card_congr (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr outward_mem_crossings_iff.symm)
  · exact fun h => l2 l t (outward_mem_crossings_iff.1 h)
  · have hlt := g1 hab
    simp only [outward_apply, norm_moveOutward (hX _ _)] at hlt ⊢
    linarith
  · obtain ⟨r, hr, e⟩ := g2 m
    exact ⟨_, mul_pos (moveOutward_factor_pos (D (hc m) (hp m))) hr,
      (congrArg (_ • ·) e).trans (hray r _)⟩
  · have hf := moveOutward_factor_pos (D i t)
    refine g3 i t ⟨_, mul_pos (inv_pos.2 hf) hr, ?_⟩
    rw [← hray, ← e, outward_apply, moveOutward, smul_smul, inv_mul_cancel₀ hf.ne', one_smul]
  · rw [hturn]
    exact mul_ne_zero (pow_pos (moveOutward_factor_pos _) 2).ne' (g4 m)
  · have h := g5 m
    revert h
    rcases A.gamma.get m with d | ⟨l, b⟩
    · simp only [IsMeeting, hpos]
      exact fun ⟨h1, h2, θ, hθ, h3, h4⟩ =>
        ⟨h1, h2, θ, hθ, h3, fun τ hτ h => h4 τ hτ (outward_mem_crossings_iff.1 h)⟩
    · simp only [IsMeeting, hpos]
      exact id

end Diagram

end
