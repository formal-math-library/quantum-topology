/-
The curves of the reflected and capped code are connected.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Loop

/-!
# The curves of the reflected and capped code

Going straight along a reflected old curve reflects going straight along the old one; at the old
extra point a row runs through the piece and comes back, and the two loops of columns lie in the
piece.  So curves that are one cycle each stay so.

## Main statements

* `FloerTheory.DiagonalPiece.alpha_circle`, `FloerTheory.DiagonalPiece.beta_circle`: the curves.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer Function

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}

/-- The next end straight on along an arc. -/
abbrev straight {n : ℕ} (e : Fin n × ZMod 4 → Fin n × ZMod 4) (x : Fin n × ZMod 4) :
    Fin n × ZMod 4 :=
  ((e x).1, (e x).2 + 2)

/-- Straight on along a row, as long as it stays in the piece. -/
def rowStep : Option (Path × ZMod 4) → Option (Path × ZMod 4)
  | none => none
  | some s => Sum.elim (fun t => some (t.1, t.2 + 2)) (fun _ => none) (pathEdge s.1 s.2)

/-- Straight on along a column, through the new extra point. -/
def columnStep : Option (ZMod 4 ⊕ (Path × ZMod 4)) → Option (ZMod 4 ⊕ (Path × ZMod 4))
  | none => none
  | some (Sum.inl j) => some (Sum.inr ((topTarget j).1, (topTarget j).2 + 2))
  | some (Sum.inr s) => Sum.elim (fun t => some (Sum.inr (t.1, t.2 + 2)))
      (Sum.elim (fun i => some (Sum.inl (i + 2))) fun _ => none) (pathEdge s.1 s.2)

/-- The loop of an end at an extra point. -/
def loopOfEnd (j : ZMod 4) : Fin 2 :=
  if j = 0 ∨ j = 2 then 0 else 1

/-- The loop of a column end. -/
def columnLoop : ZMod 4 ⊕ (Path × ZMod 4) → Fin 2 :=
  Sum.elim loopOfEnd fun s => loopOfSide s.1.1.2

/-- The crossing of a column end. -/
def columnPoint : ZMod 4 ⊕ (Path × ZMod 4) → Option Path :=
  Sum.elim (fun _ => none) fun s => some s.1

/-- A row ends on the right. -/
theorem exists_rowStep_exit : ∀ s : Path × ZMod 4, ¬(s.2 = 0 ∨ s.2 = 2) →
    ∃ i : ZMod 4, ∃ k : Fin 8, rowStep^[k] (some s) = some (sideTarget i) ∧
      loopOfEnd i = loopOfSide s.1.1.1 := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A row that comes in at an end goes out at the opposite one. -/
theorem exists_rowStep_through : ∀ i : ZMod 4, ∃ k : Fin 8,
    rowStep^[k] (some ((sideTarget i).1, (sideTarget i).2 + 2)) = some (sideTarget (i + 2)) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- On the way it passes all crossings of its loop. -/
theorem exists_rowStep_pass : ∀ (q : Path) (i : ZMod 4), loopOfEnd i = loopOfSide q.1.1 →
    ∃ k : Fin 8, (rowStep^[k] (some ((sideTarget i).1, (sideTarget i).2 + 2))).map Prod.fst =
      some q := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A loop of columns is one cycle. -/
theorem exists_columnStep : ∀ a b : ZMod 4 ⊕ (Path × ZMod 4),
    Sum.elim (fun _ => True) (fun s => s.2 = 0 ∨ s.2 = 2) a → columnLoop a = columnLoop b →
      ∃ k : Fin 12, (columnStep^[k] (some a)).map columnPoint = some (columnPoint b) := by
  set_option synthInstance.maxSize 1000 in
    intro a b
    rcases a with j | ⟨q, j⟩ <;> rcases b with i | ⟨q', i⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> revert i <;> (try revert q') <;> revert j <;>
      (try revert q) <;> decide +kernel

/-- Steps in a row are steps of the new code. -/
theorem iterate_rowStep {s t : Path × ZMod 4} {k : ℕ} (h : rowStep^[k] (some s) = some t) :
    (straight (edge p₀ edge₀))^[k] (newPoint s.1, s.2) = (newPoint t.1, t.2) := by
  induction k generalizing t with
  | zero =>
    obtain rfl := Option.some.inj h
    rfl
  | succ k ih =>
    rw [iterate_succ_apply'] at h ⊢
    rcases hk : rowStep^[k] (some s) with _ | ⟨q, j⟩
    · simp [hk, rowStep] at h
    · rw [hk] at h
      simp only [rowStep] at h
      rw [ih hk]
      rcases hq : pathEdge q j with u | u <;> rw [hq] at h
      · obtain rfl := Option.some.inj h
        simp [straight, edge_inner hq]
      · simp at h

/-- A column end in the new code. -/
def placeEnd (p₀ : Fin m) : ZMod 4 ⊕ (Path × ZMod 4) → Fin (m + 8) × ZMod 4 :=
  Sum.elim (fun j => (oldPoint p₀, j)) fun s => (newPoint s.1, s.2)

/-- Steps in a column are steps of the new code. -/
theorem iterate_columnStep {s t : ZMod 4 ⊕ (Path × ZMod 4)} {k : ℕ}
    (h : columnStep^[k] (some s) = some t) :
    (straight (edge p₀ edge₀))^[k] (placeEnd p₀ s) = placeEnd p₀ t := by
  induction k generalizing t with
  | zero =>
    obtain rfl := Option.some.inj h
    rfl
  | succ k ih =>
    rw [iterate_succ_apply'] at h ⊢
    rcases hk : columnStep^[k] (some s) with _ | (j | ⟨q, j⟩)
    · simp [hk, columnStep] at h
    · rw [hk] at h
      obtain rfl := Option.some.inj h
      rw [ih hk]
      simp [straight, placeEnd, edge_extra]
    · rw [hk] at h
      simp only [columnStep] at h
      rw [ih hk]
      rcases hq : pathEdge q j with u | i | i <;> rw [hq] at h
      · obtain rfl := Option.some.inj h
        simp [straight, placeEnd, edge_inner hq]
      · obtain rfl := Option.some.inj h
        simp [straight, placeEnd, edge_top hq]
      · simp at h

/-- Straight on after a reflected arc away from the old extra point. -/
theorem straight_reflectEnd {t : Fin m × ZMod 4} (ht : (edge₀ t).1 ≠ p₀) :
    straight (edge p₀ edge₀) (reflectEnd p₀ t) = reflectEnd p₀ (straight edge₀ t) := by
  have key : ∀ k : ZMod 4, 1 - k + 2 = 1 - (k + 2) := by decide
  simp only [straight, edge_reflectEnd]
  rw [show reflectEnd p₀ (edge₀ t) = (oldPoint (edge₀ t).1, 1 - (edge₀ t).2) from
    reflectEnd_old ht _, reflectEnd_old ht, key]

/-- The kind of curve does not change straight on. -/
theorem isAlphaEnd_add_two (d : Fin m × ZMod 4) :
    IsAlphaEnd p₀ (d.1, d.2 + 2) ↔ IsAlphaEnd p₀ d := by
  have key : ∀ k : ZMod 4, (k + 2 = 0 ∨ k + 2 = 2) ↔ (k = 0 ∨ k = 2) := by decide
  exact or_congr Iff.rfl (key d.2)

/-- Straight on along an old α-curve the curve is kept. -/
theorem straight_alpha (h : IsLoopCode p₀ edge₀ low₀ P₀) {t : Fin m × ZMod 4}
    (ht : IsAlphaEnd p₀ t) :
    IsAlphaEnd p₀ (straight edge₀ t) ∧
      alphaLabel p₀ low₀ (straight edge₀ t) = alphaLabel p₀ low₀ t := by
  refine ⟨(isAlphaEnd_add_two _).2 (h.isAlphaEnd_edge t ht), ?_⟩
  rw [← h.alphaLabel_edge t ht]
  have key : ∀ k : ZMod 4, (if k + 2 = 0 ∨ k + 2 = 2 then (0 : Fin 2) else 1) =
      if k = 0 ∨ k = 2 then 0 else 1 := by decide
  simp only [alphaLabel, key]

/-- Several steps along an old α-curve keep it. -/
theorem iterate_straight_alpha (h : IsLoopCode p₀ edge₀ low₀ P₀) (k : ℕ) {t : Fin m × ZMod 4}
    (ht : IsAlphaEnd p₀ t) :
    IsAlphaEnd p₀ ((straight edge₀)^[k] t) ∧
      alphaLabel p₀ low₀ ((straight edge₀)^[k] t) = alphaLabel p₀ low₀ t := by
  induction k with
  | zero => exact ⟨ht, rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ⟨(straight_alpha h ih.1).1, (straight_alpha h ih.1).2.trans ih.2⟩

/-- Old steps are matched by new ones. -/
theorem exists_iterate_straight (k : ℕ) (t : Fin m × ZMod 4) :
    ∃ n, (straight (edge p₀ edge₀))^[n] (reflectEnd p₀ t) =
      reflectEnd p₀ ((straight edge₀)^[k] t) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    rw [iterate_succ_apply']
    generalize (straight edge₀)^[k] t = u at hn
    by_cases hp : (edge₀ u).1 = p₀
    · obtain ⟨i, hi⟩ : ∃ i, edge₀ u = (p₀, i) := ⟨_, Prod.ext hp rfl⟩
      obtain ⟨l, hl⟩ := exists_rowStep_through i
      refine ⟨l + (1 + n), ?_⟩
      rw [iterate_add_apply, iterate_add_apply, hn, iterate_one,
        show straight (edge p₀ edge₀) (reflectEnd p₀ u) =
          (newPoint (sideTarget i).1, (sideTarget i).2 + 2) by
          simp [straight, edge_reflectEnd, hi, reflectEnd_point],
        iterate_rowStep (edge₀ := edge₀) hl]
      simp [straight, hi, reflectEnd_point]
    · exact ⟨1 + n, by rw [iterate_add_apply, hn, iterate_one, straight_reflectEnd hp]⟩

/-- The β-circle of a reflected old α-end. -/
theorem up_reflectEnd (s : Fin m × ZMod 4) :
    up low₀ (reflectEnd p₀ s).1 = circleIndex (alphaLabel p₀ low₀ s) := by
  obtain ⟨p, k⟩ := s
  by_cases hp : p = p₀
  · subst hp
    rw [reflectEnd_point]
    simp [up, newPoint, alphaLabel, loopOfSide_sideTarget]
  · rw [reflectEnd_old hp]
    simp [up, oldPoint, alphaLabel, hp]

/-- **The β-circles of the new code are one cycle each.** -/
theorem beta_circle (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hold : ∀ d e, IsAlphaEnd p₀ d → IsAlphaEnd p₀ e →
      alphaLabel p₀ low₀ e = alphaLabel p₀ low₀ d →
        ∃ k : ℕ, ((straight edge₀)^[k] d).1 = e.1)
    (d e : Fin (m + 8) × ZMod 4) (hd : ¬IsAlphaEnd (oldPoint p₀) d)
    (he : ¬IsAlphaEnd (oldPoint p₀) e) (hde : up low₀ e.1 = up low₀ d.1) :
    ∃ k : ℕ, ((straight (edge p₀ edge₀))^[k] d).1 = e.1 := by
  obtain ⟨t, ht, n, hn, hlab⟩ : ∃ t, IsAlphaEnd p₀ t ∧ ∃ n,
      (straight (edge p₀ edge₀))^[n] d = reflectEnd p₀ t ∧
        up low₀ d.1 = circleIndex (alphaLabel p₀ low₀ t) := by
    rcases end_cases (p₀ := p₀) d with
      ⟨j, rfl⟩ | ⟨q, j, u, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
    · exact absurd (Or.inl rfl) hd
    · obtain ⟨i, k, hk, hloop⟩ := exists_rowStep_exit (q, j) fun e => hd (Or.inr e)
      refine ⟨(p₀, i), Or.inl rfl, k, ?_, ?_⟩
      · rw [iterate_rowStep (edge₀ := edge₀) hk, reflectEnd_point]
      · simp [up, newPoint, alphaLabel, ← hloop, loopOfEnd]
    · refine absurd (Or.inr ?_) hd
      exact (congrArg Prod.snd ((pathEdge_top q j i).1 hq)) ▸ (topTarget_kind i).1
    · exact ⟨t, not_not.1 fun e => hd ((isAlphaEnd_reflectEnd t).2 e), 0, rfl, up_reflectEnd t⟩
  obtain ⟨z, j⟩ := e
  rw [hlab] at hde
  have goal : ∀ x, (∃ k, ((straight (edge p₀ edge₀))^[k] (reflectEnd p₀ t)).1 = x) →
      ∃ k, ((straight (edge p₀ edge₀))^[k] d).1 = x := fun x ⟨k, hk⟩ =>
    ⟨k + n, by rw [iterate_add_apply, hn, hk]⟩
  refine goal _ ?_
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · have hp : p ≠ p₀ := fun e' => he (Or.inl (congrArg oldPoint e'))
    have hlow : alphaLabel p₀ low₀ (p, 0) = alphaLabel p₀ low₀ t := circleIndex.injective <| by
      rw [← hde]
      simp [up, oldPoint, alphaLabel, hp]
    obtain ⟨k, hk⟩ := hold t (p, 0) ht (Or.inr (Or.inl rfl)) hlow
    obtain ⟨n', hn'⟩ := exists_iterate_straight (p₀ := p₀) (edge₀ := edge₀) k t
    refine ⟨n', ?_⟩
    rw [hn', reflectEnd, if_neg (hk.trans_ne hp)]
    exact congrArg oldPoint hk
  · have hlow : alphaLabel p₀ low₀ t = Sum.inr (loopOfSide q.1.1) := circleIndex.injective <| by
      rw [← hde]
      simp [up, newPoint]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, loopOfEnd i₀ = loopOfSide q.1.1 := by
      have key : ∀ s, ∃ i₀, loopOfEnd i₀ = s := by decide
      exact key _
    obtain ⟨k, hk⟩ := hold (straight edge₀ t) (p₀, i₀) (straight_alpha h ht).1 (Or.inl rfl) (by
      rw [(straight_alpha h ht).2, hlow]
      simp [alphaLabel, ← hi₀, loopOfEnd])
    rw [← iterate_succ_apply, iterate_succ_apply'] at hk
    obtain ⟨n', hn'⟩ := exists_iterate_straight (p₀ := p₀) (edge₀ := edge₀) k t
    obtain ⟨hu, hul⟩ := iterate_straight_alpha h k ht
    generalize (straight edge₀)^[k] t = u at hk hn' hu hul
    obtain ⟨i, hi⟩ : ∃ i, edge₀ u = (p₀, i) := ⟨(edge₀ u).2, Prod.ext hk rfl⟩
    have hloop : loopOfEnd i = loopOfSide q.1.1 := by
      have := ((h.alphaLabel_edge u hu).trans hul).trans hlow
      rw [hi] at this
      simpa [alphaLabel, loopOfEnd] using this
    obtain ⟨l, hl⟩ := exists_rowStep_pass q i hloop
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
    refine ⟨l + (1 + n'), ?_⟩
    rw [iterate_add_apply, iterate_add_apply, hn', iterate_one,
      show straight (edge p₀ edge₀) (reflectEnd p₀ u) =
        (newPoint (sideTarget i).1, (sideTarget i).2 + 2) by
        simp [straight, edge_reflectEnd, hi, reflectEnd_point],
      iterate_rowStep (edge₀ := edge₀) hs]

/-- **The α-curves of the new code are one cycle each.** -/
theorem alpha_circle (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hold : ∀ d e, ¬IsAlphaEnd p₀ d → ¬IsAlphaEnd p₀ e → up₀ e.1 = up₀ d.1 →
      ∃ k : ℕ, ((straight edge₀)^[k] d).1 = e.1)
    (d e : Fin (m + 8) × ZMod 4) (hd : IsAlphaEnd (oldPoint p₀) d)
    (he : IsAlphaEnd (oldPoint p₀) e)
    (hde : alphaLabel (oldPoint p₀) (low up₀) e = alphaLabel (oldPoint p₀) (low up₀) d) :
    ∃ k : ℕ, ((straight (edge p₀ edge₀))^[k] d).1 = e.1 := by
  have hsort : ∀ x : Fin (m + 8) × ZMod 4, IsAlphaEnd (oldPoint p₀) x →
      (∃ t, x = reflectEnd p₀ t ∧ ¬IsAlphaEnd p₀ t ∧
          alphaLabel (oldPoint p₀) (low up₀) x = Sum.inl (up₀ t.1) ∧ x.1 = oldPoint t.1) ∨
        ∃ a, x = placeEnd p₀ a ∧ Sum.elim (fun _ => True) (fun s => s.2 = 0 ∨ s.2 = 2) a ∧
          alphaLabel (oldPoint p₀) (low up₀) x = Sum.inr (columnLoop a) := by
    rintro ⟨z, j⟩ hx
    rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : p = p₀
      · subst hp
        exact Or.inr ⟨Sum.inl j, rfl, trivial, by
          simp [alphaLabel, columnLoop, loopOfEnd]⟩
      · refine Or.inl ⟨(p, 1 - j), ?_, ?_, ?_, rfl⟩
        · rw [reflectEnd_old hp, sub_sub_cancel]
        · rw [← isAlphaEnd_reflectEnd, reflectEnd_old hp, sub_sub_cancel]
          exact hx
        · simp [alphaLabel, low, oldPoint, hp]
    · exact Or.inr ⟨Sum.inr (q, j), rfl, hx.resolve_left (oldPoint_ne_newPoint _ _).symm, by
        simp [alphaLabel, low, newPoint, oldPoint, columnLoop]⟩
  rcases hsort d hd with ⟨t, rfl, ht, hlt, -⟩ | ⟨a, rfl, ha, hla⟩
  · rcases hsort e he with ⟨t', rfl, ht', hlt', hpt'⟩ | ⟨b, rfl, -, hlb⟩
    · obtain ⟨k, hk⟩ := hold t t' ht ht' (Sum.inl_injective ((hlt'.symm.trans hde).trans hlt))
      have hkeep : ∀ i, ¬IsAlphaEnd p₀ ((straight edge₀)^[i] t) := fun i => by
        induction i with
        | zero => exact ht
        | succ i ih =>
          rw [iterate_succ_apply', isAlphaEnd_add_two]
          exact fun e' => ih (by simpa only [h.edge_edge] using h.isAlphaEnd_edge _ e')
      obtain ⟨n, hn⟩ := exists_iterate_straight (p₀ := p₀) (edge₀ := edge₀) k t
      refine ⟨n, ?_⟩
      rw [hn, hpt', reflectEnd, if_neg fun e' => hkeep k (Or.inl e')]
      exact congrArg oldPoint hk
    · simp [hlt, hlb] at hde
  · rcases hsort e he with ⟨t', rfl, -, hlt', -⟩ | ⟨b, rfl, -, hlb⟩
    · simp [hlt', hla] at hde
    · obtain ⟨k, hk⟩ := exists_columnStep a b ha
        (Sum.inr_injective ((hla.symm.trans hde.symm).trans hlb))
      obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 hk
      refine ⟨k, ?_⟩
      rw [iterate_columnStep hc]
      rcases c with i | ⟨q, i⟩ <;> rcases b with i' | ⟨q', i'⟩ <;>
        simp_all [columnPoint, placeEnd]

end FloerTheory.DiagonalPiece
