/-
The disc with a long rim cellulates the three-sphere.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimLattice

/-!
# The lattice with a long rim is a cellulation

The squares and the polygon leave one ball, and none of them runs along an edge twice.

## Main results

* `FurtherTheorems.WalkerWang.Rim.isCellulation_cells`, `FurtherTheorems.WalkerWang.Rim.eq_of_edge_eq`
-/

namespace FurtherTheorems.WalkerWang.Rim

open CombinatorialMapB LatticeConjectures

variable (n : ℕ)

/-- The piece of a gap of the surface cut along the curves of the two-cells. -/
def piece (g : (cells n).Gap) : Quot (cells n).AreAdjacent := Quot.mk _ g

/-- The piece of a corner. -/
def cornerPiece (d : Dart n) : Quot (cells n).AreAdjacent := piece n ⟨d, true, false, 0⟩

variable {n}

/-- Adjacent gaps belong to one piece. -/
theorem piece_eq {a b : (cells n).Gap} (h : (cells n).AreAdjacent a b) : piece n a = piece n b :=
  Quot.sound h

/-- The first and last gaps on the middle of an edge belong to the corners beside it. -/
theorem piece_ends (d : Dart n) (top : Bool) :
    piece n ⟨d, false, top, Fin.last _⟩ = cornerPiece n d ∧
      piece n ⟨rot n d, false, top, 0⟩ = cornerPiece n d := by
  have h : piece n ⟨d, true, top, 0⟩ = cornerPiece n d := by
    cases top
    · rfl
    · exact piece_eq (Or.inl rfl)
  exact ⟨(piece_eq (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩))).trans h,
    (piece_eq (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩)))).symm.trans h⟩

/-- A gap belongs to one piece as seen from either end of its edge. -/
theorem piece_flip (j : ZMod (n + 3)) (d : Leg) (top : Bool)
    (i : Fin (pointsOn false (edgeOf d) top + 1))
    (i' : Fin (pointsOn false (edgeOf (across d)) top + 1)) (h : (i' : ℕ) = i.rev) :
    piece n ⟨flipDart n (j, d), false, top, i'⟩ = piece n ⟨(j, d), false, top, i⟩ :=
  (congrArg (fun i => piece n ⟨flipDart n (j, d), false, top, i⟩) (Fin.ext h)).trans
    (piece_eq (a := ⟨(j, d), false, top, i⟩) (Or.inl rfl)).symm

/-- The two vertices of a row are joined. -/
theorem flipDart_zero (j : ZMod (n + 3)) (t : Bool) : flipDart n (j, t, 0) = (j, !t, 0) := by
  refine Prod.ext ?_ ((by decide : ∀ t : Bool, across (t, 0) = (!t, 0)) t)
  show j + ((0 : ℤ) : ZMod (n + 3)) = j
  rw [Int.cast_zero, add_zero]

/-- Below the disc all corners belong to one piece. -/
theorem cornerPiece_eq (d : Dart n) : cornerPiece n d = cornerPiece n (0, false, 0) := by
  have h₁ (d : Dart n) : cornerPiece n (rot n d) = cornerPiece n d :=
    (piece_ends (rot n d) false).1.symm.trans (piece_ends d false).2
  have h₂ (d : Dart n) : cornerPiece n (flipDart n d) = cornerPiece n d :=
    (piece_ends (flipDart n d) false).1.symm.trans
      ((piece_flip d.1 d.2 false (Fin.last 0) (Fin.last 0) rfl).trans (piece_ends d false).1)
  have h₃ (j : ZMod (n + 3)) (t : Bool) (k k' : Fin 3) :
      cornerPiece n (j, t, k) = cornerPiece n (j, t, k') := by
    obtain h | h | h := (by decide : ∀ k k' : Fin 3, k' = k ∨ k' = k + 1 ∨ k = k' + 1) k k'
    · rw [h]
    · rw [h]; exact (h₁ (j, t, k)).symm
    · rw [h]; exact h₁ (j, t, k')
  have h₄ (j : ZMod (n + 3)) : cornerPiece n (j, false, 0) = cornerPiece n (0, false, 0) := by
    have h (l : ℕ) : cornerPiece n (l, false, 0) = cornerPiece n (0, false, 0) := by
      induction l with
      | zero => rw [Nat.cast_zero]
      | succ l ih =>
        rw [← ih, h₃ l false 0 1, ← h₂ (l, false, 1), Nat.cast_succ, h₃ _ false 0 2]
        exact congrArg (fun j => cornerPiece n (j, false, 2)) (by simp)
    rw [← h j.val, ZMod.natCast_zmod_val]
  obtain ⟨j, _ | _, k⟩ := d
  · exact (h₃ _ _ _ _).trans (h₄ j)
  · rw [h₃ j true k 0, ← h₂, flipDart_zero]
    exact h₄ j

/-- The number of points on the middle of an edge at a chord to it. -/
theorem gap_cases : ∀ (d : Leg) (top : Bool) (i : Fin (pointsOn false (edgeOf d) top + 1)),
    i = 0 ∨ i = Fin.last _ ∨ top = true ∧ (i : ℕ) = 1 ∧ (d.1 = true ∨ d.2 = 0) := by
  decide +kernel

/-- The gaps at the two ends of a chord belong to one piece. -/
theorem piece_chord (j : ZMod (n + 3)) {x y : Point false} (h : partner false x = y) :
    piece n ⟨(j, x.1), x.2.1, x.2.2.1, x.2.2.2.succ⟩ =
      piece n ⟨(j, y.1), y.2.1, y.2.2.1, y.2.2.2.castSucc⟩ := by
  subst h
  exact piece_eq (Or.inr (Or.inr (Or.inr ⟨place j x, rfl, rfl⟩)))

/-- The rest of the sphere is one piece. -/
theorem piece_eq_cornerPiece (g : (cells n).Gap) : piece n g = cornerPiece n (0, false, 0) := by
  have hlt : ∀ d : Leg, d.1 = true ∨ d.2 = 0 → 1 < pointsOn false (edgeOf d) true + 1 := by decide
  let m (j : ZMod (n + 3)) (d : Leg) (h : d.1 = true ∨ d.2 = 0) :=
    piece n ⟨(j, d), false, true, ⟨1, hlt d h⟩⟩
  have hm : ∀ {j j' d d'} (h h'), (j, d) = (j', d') → m j d h = m j' d' h' := by
    rintro _ _ _ _ _ _ h
    cases h
    rfl
  have h₀ : (across (false, 0)).1 = true ∨ (across (false, 0)).2 = 0 := by decide
  have h₁ (j : ZMod (n + 3)) : m j (false, 0) (Or.inr rfl) = cornerPiece n (0, false, 0) :=
    (piece_chord j (x := ⟨(false, 0), false, true, ⟨0, by decide⟩⟩)
      (y := ⟨(false, 2), false, true, ⟨0, by decide⟩⟩) (by decide +kernel)).trans
      ((piece_ends (j, false, 1) true).2.trans (cornerPiece_eq _))
  have h₂ (j : ZMod (n + 3)) : m j (true, 0) (Or.inr rfl) = cornerPiece n (0, false, 0) :=
    (hm (Or.inr rfl) h₀ (flipDart_zero j false).symm).trans ((piece_flip j (false, 0) true
      ⟨1, hlt _ (Or.inr rfl)⟩ ⟨1, hlt _ h₀⟩ rfl).trans (h₁ j))
  have h₃ (j : ZMod (n + 3)) : m j (true, 0) (Or.inl rfl) = m j (true, 2) (Or.inl rfl) :=
    piece_chord j (x := ⟨(true, 0), false, true, ⟨0, by decide⟩⟩)
      (y := ⟨(true, 2), false, true, ⟨1, by decide⟩⟩) (by decide +kernel)
  have h₄ (j : ZMod (n + 3)) : m j (true, 2) (Or.inl rfl) = m j (true, 1) (Or.inl rfl) :=
    piece_chord j (x := ⟨(true, 2), false, true, ⟨0, by decide⟩⟩)
      (y := ⟨(true, 1), false, true, ⟨1, by decide⟩⟩) (by decide +kernel)
  obtain ⟨⟨j, d⟩, _ | _, top, i⟩ := g
  · obtain h | h | ⟨rfl, h, hd⟩ := gap_cases d top i
    · obtain ⟨d, rfl⟩ : ∃ d', d = turn 1 d' :=
        ⟨turn 2 d, (by decide : ∀ d, d = turn 1 (turn 2 d)) d⟩
      rw [show i = 0 from h]
      exact (piece_ends (j, d) top).2.trans (cornerPiece_eq _)
    · rw [show i = Fin.last _ from h]
      exact (piece_ends (j, d) top).1.trans (cornerPiece_eq _)
    · rw [show i = ⟨1, hlt d hd⟩ from Fin.ext h]
      show m j d hd = _
      obtain rfl | rfl | rfl | rfl := (by decide : ∀ d : Leg, d.1 = true ∨ d.2 = 0 →
        d = (false, 0) ∨ d = (true, 0) ∨ d = (true, 2) ∨ d = (true, 1)) d hd
      · exact h₁ j
      · exact h₂ j
      · exact (h₃ j).symm.trans (h₂ j)
      · exact (h₄ j).symm.trans ((h₃ j).symm.trans (h₂ j))
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [← cornerPiece_eq (j, d)]
    cases top
    · rfl
    · exact piece_eq (Or.inl rfl)

/-- The two-cells cellulate a closed manifold. -/
theorem isCellulation_cells : (cells n).IsCellulation := by
  refine ⟨fun d => ?_, ?_⟩
  · obtain ⟨h, h₁, h₂⟩ := (by decide +kernel : ∀ d : Leg,
      ∃ h : 0 < pointsOn false (edgeOf d) true, (partner false ⟨d, false, true, ⟨0, h⟩⟩).1 ≠ d ∧
        (partner false ⟨d, false, true, ⟨0, h⟩⟩).2.1 = false) d.2
    exact ⟨⟨d, false, true, ⟨0, h⟩⟩, 0, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), h₂,
      fun h => h₁ (congrArg Prod.snd h)⟩
  · have : Nat.card (Quot (cells n).AreAdjacent) = 1 := by
      have : Subsingleton (Quot (cells n).AreAdjacent) := ⟨fun a b => Quot.induction_on₂ a b
        fun g h => (piece_eq_cornerPiece g).trans (piece_eq_cornerPiece h).symm⟩
      have : Nonempty (Quot (cells n).AreAdjacent) := ⟨cornerPiece n (0, false, 0)⟩
      exact Nat.card_unique
    rw [this, Finite.card_option]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_bool,
      Fintype.card_fin]
    ring

/-- The curve of a two-cell enters a vertex at this point. -/
def isEntry (x : Point false) : Bool := x.1.2 = 1 ∨ x.1.2 = 0 ∧ (x.2.2.2 : ℕ) = 0

/-- A curve that enters two vertices along the same edge of a row does so at one point, or the
squares are neighbours. -/
theorem eq_of_edgeOf : ∀ x y : Point false, isEntry x = true → isEntry y = true →
    colour x = colour y → edgeOf x.1 = edgeOf y.1 → x = y ∨ colour x = 0 ∧
      (rows x - edgeShift x.1 = rows y - edgeShift y.1 + 1 ∨
        rows x - edgeShift x.1 + 1 = rows y - edgeShift y.1) := by
  decide +kernel

/-- A curve that enters a vertex goes on by entering the next one. -/
theorem isEntry_step : ∀ x : Point false, isEntry x = true → isEntry (step (0, x)).2 = true := by
  decide +kernel

/-- No two-cell runs along an edge twice. -/
theorem eq_of_edge_eq (p : Option (ZMod (n + 3))) {x y : Side n false} (hx : x ∈ (cells n).loop p)
    (hy : y ∈ (cells n).loop p) (he : (skeleton n).edge x.1 = (skeleton n).edge y.1) : x = y := by
  have key : ∀ x ∈ (cells n).loop p, label x = some p ∧ isEntry (inRow x) = true := by
    intro x hx
    obtain ⟨m, rfl⟩ := (cells n).mem_loop_iff_iterate.1 hx
    induction m with
    | zero => exact ⟨label_start p, by rcases p with _ | _ <;> rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₁, h₂⟩ := ih ((cells n).mem_loop_iff_iterate.2 ⟨m, rfl⟩)
      refine ⟨(label_next _).trans h₁, ?_⟩
      exact (congrArg (fun y => isEntry (inRow y)) (next_eq_spot _)).trans (isEntry_step _ h₂)
  obtain ⟨hx₁, hx₂⟩ := key x hx
  obtain ⟨hy₁, hy₂⟩ := key y hy
  have he₁ : x.1.1 + (edgeShift (inRow x).1 : ZMod (n + 3)) =
      y.1.1 + (edgeShift (inRow y).1 : ZMod (n + 3)) := congrArg Prod.fst he
  obtain ⟨hc, hr⟩ := of_label_eq hx₁
  obtain ⟨hc', hr'⟩ := of_label_eq hy₁
  obtain h₀ | ⟨h₁, h₂⟩ := eq_of_edgeOf (inRow x) (inRow y) hx₂ hy₂ (hc.trans hc'.symm)
    (congrArg Prod.snd he)
  · have hj : x.1.1 = y.1.1 := by
      rw [h₀] at he₁
      exact add_right_cancel he₁
    exact (congrArg (fun j => place j (inRow x)) hj).trans (congrArg (place y.1.1) h₀)
  · exfalso
    rcases p with _ | j
    · exact absurd (hc.symm.trans h₁) (by decide : (1 : Fin 3) ≠ 0)
    have hd : ((rows (inRow x) - edgeShift (inRow x).1 : ℤ) : ZMod (n + 3)) =
        ((rows (inRow y) - edgeShift (inRow y).1 : ℤ) : ZMod (n + 3)) := by
      have := congrArg₂ (fun a b => a - b) ((hr j rfl).trans (hr' j rfl).symm) he₁
      simpa only [add_sub_add_left_eq_sub, ← Int.cast_sub] using this
    have : Fact (1 < n + 3) := ⟨by omega⟩
    have h1 : (1 : ZMod (n + 3)) ≠ 0 := one_ne_zero
    rcases h₂ with h₂ | h₂
    · exact h1 (by rw [h₂] at hd; simp at hd)
    · exact h1 (by rw [← h₂] at hd; simp at hd)

end FurtherTheorems.WalkerWang.Rim
