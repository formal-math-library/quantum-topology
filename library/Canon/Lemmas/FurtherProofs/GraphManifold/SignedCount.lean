/-
The signed counts of the generators of bordered codes and of glued codes.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Generators
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeDirections
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeParity
import Canon.Lemmas.FurtherProofs.GraphManifold.GluedDeterminant

/-!
# Signed counts of generators

The generators of a bordered code on a side, counted with the signs of their parity, give up to one
common sign the determinant of the crossing matrix with the loop of this side.  So the determinant
of a code glued from two pieces is a combination of the signed counts of the pieces.

## Main results

* `FurtherProofs.GraphManifold.exists_parity`: the parity of a bordered code with its counts.
* `FurtherProofs.GraphManifold.exists_det_eq_loopDet`: the determinant of a glued code.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurveClassification BorderedFloer.CurvePairing FloerAnalysis FloerAnalysis.BDC
  FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.CodeSquare

section closed

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {s t : Fin m × ZMod 4 → ℤˣ}

/-- **Two orientations of a code** give determinants that agree up to sign. -/
theorem exists_det_eq_of_orientations (hc : CodeDarts.IsDartCode edge circ)
    (hs : IsEndOrientation edge s) (ht : IsEndOrientation edge t) :
    ∃ δ : ℤˣ, (crossingMatrix circ (crossingSign s)).det =
      δ * (crossingMatrix circ (crossingSign t)).det := by
  classical
  let r : Fin m × ZMod 4 → ℤˣ := fun d => s d * t d
  have hr : ∀ p j, r (p, j + 2) = r (p, j) := fun p j => by
    simp only [r, hs.neg_opposite, ht.neg_opposite, neg_mul_neg]
  have hstep : ∀ (k : ℕ) (d : Fin m × ZMod 4),
      r ((fun e => ((edge e).1, (edge e).2 + 2))^[k] d) = r d ∧
        CodeDarts.endColour ((fun e => ((edge e).1, (edge e).2 + 2))^[k] d) =
          CodeDarts.endColour d := fun k => by
    induction k with
    | zero => exact fun d => ⟨rfl, rfl⟩
    | succ k ih =>
      intro d
      rw [iterate_succ_apply', hr]
      refine ⟨?_, ?_⟩
      · rw [← (ih d).1]
        simp only [r, Prod.mk.eta, hs.neg_edge, ht.neg_edge, neg_mul_neg]
      · refine Eq.trans ?_ ((hc.colour_edge _).trans (ih d).2)
        exact (by decide : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3)) _
  -- the two orientations differ by a sign for each circle
  have hconst : ∀ p q (j : ZMod 4), circ (q, CodeDarts.endColour (p, j)) =
      circ (p, CodeDarts.endColour (p, j)) → r (q, j) = r (p, j) := fun p q j h => by
    obtain ⟨k, hk⟩ := hc.exists_iterate (p, j) q h
    obtain ⟨h₁, h₂⟩ := hstep k (p, j)
    generalize (fun e => ((edge e).1, (edge e).2 + 2))^[k] (p, j) = d at hk h₁ h₂
    obtain ⟨q', i⟩ := d
    obtain rfl : q' = q := hk
    rw [← h₁]
    rcases (by decide : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
      i = j ∨ i = j + 2) i j h₂ with rfl | rfl
    exacts [rfl, (hr _ _).symm]
  let c : Bool → Fin g → ℤˣ := fun b i =>
    if h : ∃ p, circ (p, b) = i then r (h.choose, if b then 1 else 0) else 1
  have hcr : ∀ b p, c b (circ (p, b)) = r (p, if b then 1 else 0) := fun b p => by
    have h : ∃ q, circ (q, b) = circ (p, b) := ⟨p, rfl⟩
    rw [show c b (circ (p, b)) = r (h.choose, if b then 1 else 0) from dif_pos h]
    refine hconst p h.choose _ ?_
    have hb : CodeDarts.endColour (p, (if b then 1 else 0 : ZMod 4)) = b := by cases b <;> rfl
    rw [hb]
    exact h.choose_spec
  have hst : ∀ p, crossingSign s p =
      c false (circ (p, false)) * (c true (circ (p, true)) * crossingSign t p) := fun p => by
    rw [hcr, hcr, crossingSign, crossingSign]
    simp only [r, Bool.false_eq_true, if_false, if_true]
    calc s (p, 0) * s (p, 1) = s (p, 0) * s (p, 1) * (t (p, 0) * t (p, 0)) *
        (t (p, 1) * t (p, 1)) := by simp [Int.units_mul_self]
      _ = _ := by ac_rfl
  have hM : crossingMatrix circ (crossingSign s) = Matrix.of fun i j =>
      (c false i : ℤ) * Matrix.of (fun i j => (c true j : ℤ) *
        crossingMatrix circ (crossingSign t) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, crossingMatrix_apply, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hp).2
    rw [hst, h₁, h₂, Units.val_mul, Units.val_mul]
  refine ⟨(∏ i, c false i) * ∏ j, c true j, ?_⟩
  rw [hM, Matrix.det_mul_column, Matrix.det_mul_row]
  push_cast
  ring

/-- The signed count of the generators through a crossing, by the determinants with the two signs
at this crossing. -/
theorem det_sub_det_update (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) (q : Fin m) :
    (crossingMatrix circ ε).det - (crossingMatrix circ (update ε q (-ε q))).det =
      2 * ∑ x with q ∈ x.1, (generatorSign circ ε x : ℤ) := by
  rw [det_crossingMatrix, det_crossingMatrix, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨⟨c, σ⟩, h, -⟩ := existsUnique_tuple x.2
  rw [generatorSign_eq x h, generatorSign_eq x h]
  split_ifs with hq
  · rw [prod_update_of_mem hq, ← mul_prod_erase x.1 ε hq, sdiff_singleton_eq_erase]
    push_cast
    ring
  · rw [prod_update_of_notMem hq, sub_self]

end closed

section bordered

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The determinant of the crossing matrix of a bordered code with the loop `k`. -/
def loopDet (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (u : Fin m × ZMod 4 → ℤˣ) (k : Fin 2) : ℤ :=
  (loopMatrix (fun p : {p // p ≠ p₀} => low p.1) (fun p => up p.1)
    (fun p => crossingSign u p.1) k).det

/-- The signed count of the generators on a side is one of the closed code. -/
theorem sum_sideSign (h : IsLoopCode p₀ edge low P)
    (t : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤˣ) (k : Fin 4) :
    ∑ x with generatorIdem low x.1 = sideIdem k, (sideSign low up t k x : ℤ) =
      ∑ x with sideCrossing p₀ k ∈ x.1,
        (generatorSign (closeCirc p₀ low up) (crossingSign t) x : ℤ) := by
  have H := isGluedCode_close (up := up) h
  refine sum_bij (fun x hx => ⟨closeGenerator p₀ x.1 k,
      isGenerator_closeGenerator h (mem_filter.1 hx).2.symm⟩) (fun x _ => ?_)
    (fun x _ y _ hxy => ?_) (fun y hy => ?_) fun x hx => ?_
  · exact mem_filter.2 ⟨mem_univ _, (sideCrossing_mem_iff x.1 k k).2 rfl⟩
  · have := congrArg (fun z => firstPart (closeVertex p₀) z.1) hxy
    simp only [closeGenerator, firstPart_joinGenerator x.2.1, firstPart_joinGenerator y.2.1] at this
    exact Subtype.ext this
  · obtain ⟨h₁, h₂, hi⟩ := H.isBorderedGenerator_firstPart y.2
    obtain ⟨l, hl⟩ := Peripheral.side_bijective.2 ⟨_, h₂⟩
    have hy' : closeGenerator p₀ (firstPart (closeVertex p₀) y.1) l = y.1 := by
      rw [closeGenerator, hl]
      exact joinGenerator_parts y.1
    obtain rfl : k = l := (sideCrossing_mem_iff _ l k).1 (by rw [hy']; exact (mem_filter.1 hy).2)
    refine ⟨⟨_, h₁⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, Subtype.ext hy'⟩
    rw [← Peripheral.generatorIdem_side, hl]
    exact hi
  · rw [sideSign_eq h (mem_filter.1 hx).2.symm]

/-- The determinant of the peripheral code with one loop. -/
theorem det_loopMatrix_peripheral (ε : {q : Fin 5 // q ≠ 0} → ℤˣ) (l : Fin 2) :
    (loopMatrix (fun q : {q : Fin 5 // q ≠ 0} => Peripheral.low q.1) (fun q => Peripheral.up q.1) ε
      l).det = ∑ q, if Peripheral.low q.1 = Sum.inr l then (ε q : ℤ) else 0 := by
  refine (Matrix.det_fin_one _).trans ?_
  rw [loopMatrix, Matrix.of_apply]
  refine sum_congr rfl fun q _ => if_congr ?_ rfl rfl
  rw [show loopRow l (0 : Fin (0 + 1)) = Sum.inr l from Fin.lastCases_last]
  exact and_iff_left rfl

/-- Changing the sign of one crossing in the signed count on a loop of the peripheral code. -/
theorem sum_change_sign (ε : {q : Fin 5 // q ≠ 0} → ℤˣ) (c : {q : Fin 5 // q ≠ 0}) (l : Fin 2) :
    (∑ q : {q : Fin 5 // q ≠ 0}, if Peripheral.low q.1 = Sum.inr l then
      ((if q = c then -ε c else ε q : ℤˣ) : ℤ) else 0) =
        (∑ q, if Peripheral.low q.1 = Sum.inr l then (ε q : ℤ) else 0) -
          if Peripheral.low c.1 = Sum.inr l then 2 * (ε c : ℤ) else 0 := by
  have h : (if Peripheral.low c.1 = Sum.inr l then 2 * (ε c : ℤ) else 0) =
      ∑ q, if q = c then (if Peripheral.low q.1 = Sum.inr l then 2 * (ε q : ℤ) else 0) else 0 := by
    rw [sum_ite_eq' univ c, if_pos (mem_univ c)]
  rw [h, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q = c
  · by_cases hl : Peripheral.low q.1 = Sum.inr l
    · rw [if_pos hl, if_pos hl, if_pos hl, if_pos hq, if_pos hq, ← hq, Units.val_neg]
      ring
    · simp [hl]
  · simp [hq]

/-- The sign with which the peripheral circle enters the signed count on the side `k`. -/
def peripheralSign (π : Fin 5 × ZMod 4 → ℤˣ) (k : Fin 2) : ℤˣ :=
  (if k = 0 then 1 else -1) * crossingSign π (Peripheral.crossing (-(k.val : ZMod 4)))

/-- **The signed count of the generators on a side** is the determinant with the loop of the side,
up to a sign that depends on the peripheral circle only and a common one. -/
theorem exists_sum_sideSign (h : IsLoopCode p₀ edge low P) (u : Fin m × ZMod 4 → ℤˣ)
    (π : Fin 5 × ZMod 4 → ℤˣ) : ∃ δ : ℤˣ, ∀ k : Fin 2,
      ∑ x with generatorIdem low x.1 = sideIdem (k.castLE (by decide)),
          (sideSign low up (gluedSign (closeVertex p₀) u π) (k.castLE (by decide)) x : ℤ) =
        δ * peripheralSign π k * loopDet p₀ low up u k := by
  have H := isGluedCode_close (up := up) h
  obtain ⟨δ, hδ⟩ := exists_det_glued (circ := closeCirc p₀ low up) H.circ_left H.circ_right
    H.circ_upper
  refine ⟨δ, fun k => ?_⟩
  set t := gluedSign (closeVertex p₀) u π
  have key := det_sub_det_update (closeCirc p₀ low up) (crossingSign t)
    (sideCrossing p₀ (k.castLE (by decide)))
  rw [← sum_sideSign h, hδ, hδ] at key
  have ht : ∀ p, crossingSign t (closeVertex p₀ (Sum.inl p)) = crossingSign u p.1 := fun p => by
    simp [t, crossingSign, gluedSign]
  have ht' : ∀ q, crossingSign t (closeVertex p₀ (Sum.inr q)) = crossingSign π q.1 := fun q => by
    simp [t, crossingSign, gluedSign]
  set c : {q : Fin 5 // q ≠ 0} := peripheralCrossing (-(k.val : ZMod 4))
  rw [show sideCrossing p₀ (k.castLE (by decide)) = closeVertex p₀ (Sum.inr c) from rfl, ht'] at key
  have hr : ∀ q : {q : Fin 5 // q ≠ 0}, update (crossingSign t) (closeVertex p₀ (Sum.inr c))
      (-crossingSign π c.1) (closeVertex p₀ (Sum.inr q)) =
        if q = c then -crossingSign π c.1 else crossingSign π q.1 := fun q => by
    by_cases hq : q = c
    · rw [hq, update_self, if_pos rfl]
    · rw [update_of_ne (by simpa using hq), if_neg hq, ht']
  have hl : ∀ p : {p // p ≠ p₀}, update (crossingSign t) (closeVertex p₀ (Sum.inr c))
      (-crossingSign π c.1) (closeVertex p₀ (Sum.inl p)) = crossingSign u p.1 := fun p => by
    rw [update_of_ne (by simp), ht]
  have hc : ∀ l, (Peripheral.low c.1 = Sum.inr l) = (l = k) := fun l => propext <|
    (by decide : ∀ k l : Fin 2,
      Peripheral.low (Peripheral.crossing (-(k.val : ZMod 4))) = Sum.inr l ↔ l = k) k l
  have hS := sum_change_sign (fun q => crossingSign π q.1) c
  beta_reduce at hS
  simp only [ht, ht', hl, hr, det_loopMatrix_peripheral, hS, hc] at key
  rw [peripheralSign, Units.val_mul, show Peripheral.crossing (-(k.val : ZMod 4)) = c.1 from rfl]
  change _ = _ * (_ * (crossingSign π c.1 : ℤ)) * _
  fin_cases k <;> simp [loopDet] at key ⊢ <;> linarith

/-- The directions of the curves of the peripheral code. -/
def peripheralDirections : Fin 5 × ZMod 4 → ℤˣ :=
  (exists_loopOrientation Peripheral.isLoopCode).choose

/-- **A parity of the generators of a bordered code** whose signed counts on the first two sides are
the determinants with the two loops, up to a common sign and two that do not depend on the code. -/
theorem exists_parity (h : IsCircleCode p₀ edge low up P)
    {N : TypeD (BorderedGenerators p₀ low up)} (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) {u : Fin m × ZMod 4 → ℤˣ}
    (hu : IsEndOrientation edge u) (hp : ∀ j, u (p₀, j) = pointSign j) :
    ∃ σ : Fin 4 → BorderedGenerators p₀ low up → ZMod 2, IsGraded N σ 1 (fun _ => 1) ∧
      ∃ δ : ℤˣ, ∀ k : Fin 2, ∑ x with N.idem x = sideIdem (k.castLE (by decide)),
        (-1 : ℤ) ^ (σ (k.castLE (by decide)) x).val =
          δ * peripheralSign peripheralDirections k * loopDet p₀ low up u k := by
  obtain ⟨hπ, hπ'⟩ := (exists_loopOrientation Peripheral.isLoopCode).choose_spec
  have ht := isEndOrientation_gluedSign (isGluedCode_close (up := up) h.toIsLoopCode)
    (isDartCode_close h) h.toIsLoopCode (low_ne_alphaLabel h) Peripheral.isLoopCode
    (fun j _ _ hj => absurd hj ((by decide : ∀ j, (Peripheral.edge (0, j)).1 ≠ 0) j)) hu hπ hp hπ'
  obtain ⟨δ, hs⟩ := exists_sum_sideSign (up := up) h.toIsLoopCode u peripheralDirections
  refine ⟨_, isGraded_codeParity h ht hi hδ, δ, fun k => ?_⟩
  rw [← hs]
  simp only [neg_one_pow_codeParity, hi]
  rfl

end bordered

section glued

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {u₁ : Fin m₁ × ZMod 4 → ℤˣ} {u₂ : Fin m₂ × ZMod 4 → ℤˣ}
  {s : Fin n × ZMod 4 → ℤˣ}

/-- **The determinant of a glued code** by those of the pieces with their loops. -/
theorem exists_det_eq_loopDet
    (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (hc : CodeDarts.IsDartCode edge circ) (h₁ : IsCircleCode p₁ edge₁ low₁ up₁ P₁)
    (h₂ : IsCircleCode p₂ edge₂ low₂ up₂ P₂) (hu₁ : IsEndOrientation edge₁ u₁)
    (hu₂ : IsEndOrientation edge₂ u₂) (hp₁ : ∀ j, u₁ (p₁, j) = pointSign j)
    (hp₂ : ∀ j, u₂ (p₂, j) = pointSign j) (hs : IsEndOrientation edge s) :
    ∃ δ : ℤˣ, (crossingMatrix circ (crossingSign s)).det = δ *
      (loopDet p₁ low₁ up₁ u₁ 0 * loopDet p₂ low₂ up₂ u₂ 0 -
        loopDet p₁ low₁ up₁ u₁ 1 * loopDet p₂ low₂ up₂ u₂ 1) := by
  obtain ⟨δ, hδ⟩ := exists_det_eq_of_orientations hc hs
    (isEndOrientation_gluedSign H hc h₁.toIsLoopCode (low_ne_alphaLabel h₁) h₂.toIsLoopCode
      (low_ne_alphaLabel h₂) hu₁ hu₂ hp₁ hp₂)
  obtain ⟨δ', hδ'⟩ := exists_det_glued H.circ_left H.circ_right H.circ_upper
  refine ⟨δ * δ', ?_⟩
  have h₁ : ∀ p, crossingSign (gluedSign e u₁ u₂) (e (Sum.inl p)) = crossingSign u₁ p.1 :=
    fun p => by simp [crossingSign, gluedSign]
  have h₂ : ∀ q, crossingSign (gluedSign e u₁ u₂) (e (Sum.inr q)) = crossingSign u₂ q.1 :=
    fun q => by simp [crossingSign, gluedSign]
  rw [hδ, hδ', Units.val_mul, mul_assoc]
  simp only [h₁, h₂, loopDet]

end glued

end FurtherProofs.GraphManifold
