/-
Weightings along the copies of the ball of a pattern.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Ball
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedMove

/-!
# Weightings along the copies of the ball of a pattern

Two systems that contain the two sides of the ball of a pattern in one place are a replacement of
each other.  So balanced exponents turn a weighting of the first into one of the second, and the two
have the same vertices if both sides have two tetrahedra at least.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isReplacement`: the replacement.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isCentreWeighting`: every system has weightings.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isCentreWeighting_copies`: weightings of both systems.
* `FurtherTheorems.GeneralisedOrbifolds.vertexPoints_copies`: the vertices.
-/

open Function Set CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.ModelBall (point)

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Existence

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- **Every system has weightings**: give the weight of every class to one of its edges. -/
theorem exists_isCentreWeighting (T : TetraSystem W B) : ∃ w, IsCentreWeighting T w := by
  classical
  have hex : ∀ x : T.edgeCentres, ∃ s : Fin T.card × Fin 4 × Fin 4, s.2.1 < s.2.2 ∧
      T.edgeCentre s.1 s.2.1 s.2.2 = x := fun x => by
    obtain ⟨t, a, b, hab, h⟩ := T.mem_edgeCentres.1 x.2
    exact ⟨(t, a, b), hab, h⟩
  choose s hs hsx using hex
  refine ⟨fun t a b => if ∃ x, s x = (t, a, b) then pointWeight B (T.edgeCentre t a b) else 0,
    fun x hx => ?_⟩
  have hx' := hsx ⟨x, hx⟩
  rw [centreShare, Finset.sum_eq_single (s ⟨x, hx⟩).1 (fun t _ ht => ?_)
    fun h => absurd (Finset.mem_univ _) h, centreShareAt,
    Finset.sum_eq_single (s ⟨x, hx⟩).2 (fun c _ hc => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [if_pos ⟨hs _, hx'⟩, if_pos ⟨_, rfl⟩, hx']
  · refine ite_eq_right_iff.2 fun h => if_neg ?_
    rintro ⟨y, hy⟩
    obtain rfl : y = ⟨x, hx⟩ := Subtype.ext ((hsx y).symm.trans (by rw [hy]; exact h.2))
    exact hc (congrArg Prod.snd hy).symm
  · refine Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h => if_neg ?_
    rintro ⟨y, hy⟩
    obtain rfl : y = ⟨x, hx⟩ := Subtype.ext ((hsx y).symm.trans (by rw [hy]; exact h.2))
    exact ht (congrArg Prod.fst hy).symm

end Existence

section Copies

variable {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}

/-- The places that the tetrahedra of a side miss. -/
theorem PatternBall.range_miss (Q : PatternBall σ P) (i : Bool) :
    range (Q.miss i) = (sideSet P i : Set (Fin 5)) := by
  cases i
  exacts [Q.range_false, Q.range_true.trans (Finset.coe_compl P).symm]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {W : Type} [TopologicalSpace W] {B : Set W} {m : ℕ} (R : Q.ball.Copies W B m)

/-- The coordinates of a pattern on a coloured ball. -/
theorem PatternBall.fiveCoordinates (D : Q.ball.Picture C) : D.ball.FiveCoordinates Q.miss :=
  ⟨Q.cell_eq_iff, Q.point_eq_of_frontier, Q.mem_frontier_iff⟩

/-- **A copy of a side of a pattern.** -/
theorem isPlainSide_copies (D : Q.ball.Picture C) {c : Fin 5 → stdSimplex ℝ (Fin 4) → Q.ball.space}
    (hc : ∀ i t y, c (Q.miss i t) y = (Q.ball.system i).cell t y)
    (hc' : ∀ p q y y', point p y = point q y' → c p y = c q y') (i : Bool)
    {cells : Fin 5 → Fin (R.system i).card} (hcells : ∀ t, cells (Q.miss i t) = R.inner i t) :
    IsPlainSide c R.embed {x | (x : ℝ × ℝ × ℝ) ∈ interior Q.ball.space} (R.system i) (sideSet P i)
      cells := by
  have hmem : ∀ {p}, p ∈ sideSet P i → ∃ t, Q.miss i t = p := fun hp =>
    (Q.range_miss i).symm.subset hp
  refine ⟨fun p hp y => ?_, fun _ _ _ _ _ _ => rfl, hc', fun p hp q hq y y' e => ?_,
    fun p hp a b ha hb hab => ?_, R.embed_injective, fun x hx t ht y => ?_⟩
  · obtain ⟨t, rfl⟩ := hmem hp
    rw [hcells, R.cell_inner, hc]
  · obtain ⟨t, rfl⟩ := hmem hp
    obtain ⟨t', rfl⟩ := hmem hq
    rw [hc, hc] at e
    exact (Q.cell_eq_iff i t t' y y').1 e
  · obtain ⟨t, rfl⟩ := hmem hp
    rw [hc]
    exact (PatternBall.fiveCoordinates D).middle_mem_interior_iff (Q.range_miss i) t ha hb hab
  · obtain ⟨o, rfl⟩ : t ∈ range (R.outside i) := by
      rw [R.range_outside]
      rintro ⟨s, rfl⟩
      exact ht ⟨Q.miss i s, (Q.range_miss i).subset ⟨s, rfl⟩, hcells s⟩
    exact R.cell_ne x hx i o y

/-- **The second system is a replacement of the first.** -/
theorem exists_isReplacement (D : Q.ball.Picture C) (hP : P.Nonempty)
    {old : Fin 5 → Fin (R.system false).card} (hold : ∀ t, old (Q.miss false t) = R.inner false t) :
    ∃ (c : Fin 5 → stdSimplex ℝ (Fin 4) → Q.ball.space) (new : Fin 5 → Fin (R.system true).card)
      (outside : Fin (R.system false).card → Fin (R.system true).card),
      IsReplacement c R.embed (R.system false) (R.system true) P old new outside ∧
        (∀ t, new (Q.miss true t) = R.inner true t) ∧
        (∀ o, outside (R.outside false o) = R.outside true o) ∧
        IsPlainSide c R.embed {x | (x : ℝ × ℝ × ℝ) ∈ interior Q.ball.space} (R.system false) P old ∧
        IsPlainSide c R.embed {x | (x : ℝ × ℝ × ℝ) ∈ interior Q.ball.space} (R.system true) Pᶜ
          new := by
  have hout : range (R.outside false) = (old '' ↑P)ᶜ := by
    rw [R.range_outside, ← Q.range_false, ← range_comp]
    exact congrArg (fun f => (range f)ᶜ) (funext hold).symm
  obtain ⟨c, new, outside, hrep, hnew, houtside, hc⟩ :=
    ModelBall.exists_isReplacement_of_cells (PatternBall.fiveCoordinates D) Q.range_false
      Q.range_true (fun t y => by rw [hold]; exact R.cell_inner false t y) hout
      (R.range_outside true) (R.cell_inner true) (R.cell_outside true false) hP
  exact ⟨c, new, outside, hrep, hnew, houtside,
    isPlainSide_copies R D hc hrep.coord_eq false hold,
    isPlainSide_copies R D hc hrep.coord_eq true hnew⟩

omit [RightRigidCategory C] [MonoidalCategory C] [Category.{v} C] in
/-- The tetrahedra of a side by the places that they miss. -/
theorem exists_cells (hP : P.Nonempty) : ∃ old : Fin 5 → Fin (R.system false).card,
    (∀ t, old (Q.miss false t) = R.inner false t) ∧ InjOn old P := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨t₀, -⟩ := Q.range_false.symm.subset hp
  refine ⟨extend (Q.miss false) (R.inner false) fun _ => R.inner false t₀,
    fun t => (Q.miss false).injective.extend_apply _ _ t, fun p hp q hq e => ?_⟩
  obtain ⟨t, rfl⟩ := Q.range_false.symm.subset hp
  obtain ⟨t', rfl⟩ := Q.range_false.symm.subset hq
  rw [(Q.miss false).injective.extend_apply, (Q.miss false).injective.extend_apply] at e
  rw [(R.inner false).injective e]

/-- **Balanced exponents give weightings of both systems.** -/
theorem exists_isCentreWeighting_copies (D : Q.ball.Picture C) (hP : P.Nonempty)
    {w : Fin (R.system false).card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting (R.system false) w)
    {m : Fin 5 → Fin 4 → Fin 4 → ℕ} (hm : IsBalanced P m)
    (hwm : ∀ t, w (R.inner false t) = m (Q.miss false t)) :
    ∃ w', IsCentreWeighting (R.system true) w' ∧ (∀ t, w' (R.inner true t) = m (Q.miss true t)) ∧
      ∀ o, w' (R.outside true o) = w (R.outside false o) := by
  classical
  obtain ⟨old, hold, hinj⟩ := exists_cells R hP
  obtain ⟨c, new, outside, hrep, hnew, hout, hside, hside'⟩ := exists_isReplacement R D hP hold
  have hne : ∀ t o, R.inner true t ≠ R.outside true o := fun t o h =>
    (R.range_outside true).subset ⟨o, rfl⟩ ⟨t, h⟩
  let w' : Fin (R.system true).card → Fin 4 → Fin 4 → ℕ := fun t =>
    if h : ∃ s, R.inner true s = t then m (Q.miss true h.choose)
    else if h : ∃ o, R.outside true o = t then w (R.outside false h.choose) else 0
  have hwi : ∀ t, w' (R.inner true t) = m (Q.miss true t) := fun t => by
    have h : ∃ s, R.inner true s = R.inner true t := ⟨t, rfl⟩
    simp only [w', dif_pos h]
    rw [(R.inner true).injective h.choose_spec]
  have hwo : ∀ o, w' (R.outside true o) = w (R.outside false o) := fun o => by
    have h : ∃ o', R.outside true o' = R.outside true o := ⟨o, rfl⟩
    simp only [w', dif_neg (show ¬∃ s, R.inner true s = R.outside true o from
      fun ⟨s, hs⟩ => hne s o hs), dif_pos h]
    rw [(R.outside true).injective h.choose_spec]
  refine ⟨w', isCentreWeighting_exchange hrep hside hside' hinj (fun z hz => R.embed_notMem z hz) hm
    hw (fun p hp => ?_) (fun q hq => ?_) fun t ht => ?_, hwi, hwo⟩
  · obtain ⟨t, rfl⟩ := Q.range_false.symm.subset hp
    rw [hold, hwm]
  · obtain ⟨t, rfl⟩ := Q.range_true.symm.subset (show q ∈ (P : Set (Fin 5))ᶜ from hq)
    rw [hnew, hwi]
  · obtain ⟨o, rfl⟩ : t ∈ range (R.outside false) := by
      rw [R.range_outside]
      rintro ⟨s, rfl⟩
      exact ht ⟨Q.miss false s, Q.range_false.subset ⟨s, rfl⟩, hold s⟩
    rw [hout, hwo]

/-- **The two systems have the same vertices.** -/
theorem vertexPoints_copies (D : Q.ball.Picture C) (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card) :
    vertexPoints (R.system true) = vertexPoints (R.system false) := by
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨old, hold, -⟩ := exists_cells R hne
  obtain ⟨c, new, outside, hrep, -⟩ := exists_isReplacement R D hne hold
  exact vertexPoints_exchange hrep hP hPc

end Copies

end FurtherTheorems.GeneralisedOrbifolds

end
