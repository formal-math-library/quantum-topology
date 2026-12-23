/-
Every shaded annular diagram is the diagram of an annular Temperley–Lieb tangle.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Shading
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Composite

/-!
# Every shaded diagram is drawn by a tangle

Every annular diagram is drawn outwards from the radial one, and every such drawing is that of a
list of slices with one hole.

## Main results

* `FurtherNotions.AnnularLink.built`: every annular diagram is drawn outwards.
* `FurtherNotions.AnnularLink.exists_diagram_eq`: every shaded diagram is that of an annular tangle
  without circles that bound discs.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB Drawing

variable {n m p : ℕ}

/-- The drawings that are made outwards from the radial diagram by adding curves, joining
neighbouring points and turning the outer circle. -/
inductive Built : Drawing n → Prop
  | start : Built ⟨n, Diagram.id n, 0⟩
  | add (i : ℕ) {X : Drawing n} (h : i ≤ X.1) : Built X → Built (add i X)
  | join (i : ℕ) {X : Drawing n} (h : i + 2 ≤ X.1) : Built X → Built (join i X)
  | turn (c : ℤ) {X : Drawing n} : Built X → Built (turn c X)

/-- Drawings made outwards can be made around each other. -/
theorem Built.after {Y : Diagram n m × ℕ} {E : Drawing m} (hY : Built (⟨m, Y⟩ : Drawing n))
    (hE : Built E) : Built (after Y E) := by
  have hf := isInner_after Y
  induction hE with
  | start =>
    have h : Drawing.after Y ⟨m, Diagram.id m, 0⟩ = ⟨m, Y⟩ := congrArg (Sigma.mk _) (glue_id Y)
    rwa [h]
  | add i h _ ih => exact hf.add i _ ▸ ih.add i ((hf.size _).symm ▸ h)
  | join i h _ ih => exact hf.join i _ ▸ ih.join i ((hf.size _).symm ▸ h)
  | turn c _ ih => exact hf.turn c _ ▸ ih.turn c

/-- The last two points joined. -/
theorem lastCap_eq (n : ℕ) : Diagram.lastCap n = (newPair n n le_rfl).adjoint := by
  refine diagram_ext rfl fun x => ?_
  rcases x with x | x
  · rcases skip_cases le_rfl x with ⟨y, rfl⟩ | hx | hx
    · rw [adjoint_newPair_skip]
      exact Or.inl (by simp [Diagram.lastCap, skip])
    · rw [hx, adjoint_newPair_fst]
      exact Or.inl (by simp [Diagram.lastCap, place, Point.ultimate])
    · rw [hx, adjoint_newPair_snd]
      exact Or.inl (by simp [Diagram.lastCap, place, Point.penultimate])
  · rw [adjoint_newPair_inr]
    exact Or.inl (by simp [Diagram.lastCap, skip, Point.addTwo, Fin.ext_iff, Prod.ext_iff])

/-- Diagrams without marked points are determined by their essential circles. -/
theorem diagram_zero_ext {D D' : Diagram 0 0} (h : D.loops = D'.loops) : D = D' :=
  Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) h

/-- Essential circles are made outwards. -/
theorem built_concentric (e : ℕ) : Built (⟨0, Diagram.concentric e, 0⟩ : Drawing 0) := by
  have h₁ : Built (⟨0, Diagram.concentric 1, 0⟩ : Drawing 0) := by
    have h := (((Built.start (n := 0)).add 0 le_rfl).turn 1).join 0 le_rfl
    rw [add_mk le_rfl, Drawing.turn, join_mk le_rfl] at h
    convert h using 3
    · exact diagram_zero_ext (by decide)
    · decide
  induction e with
  | zero =>
    rw [show Diagram.concentric 0 = Diagram.id 0 from diagram_zero_ext rfl]
    exact Built.start
  | succ e ih =>
    have h := ih.after h₁
    obtain ⟨h₂, h₃⟩ := Diagram.concentric_comp_concentric e 1
    rw [Drawing.after, glue, h₂, h₃] at h
    exact h

/-- A diagram with a curve that returns to the inner circle is drawn around a turned circle with
two neighbours joined. -/
theorem exists_eq_comp_joinPair (D : Diagram (n + 2) p) (h : D.throughCount ≠ n + 2) :
    ∃ (a : ℤ) (E : Diagram n p),
      E.comp ((newPair n n le_rfl).adjoint.comp (Diagram.rotation (n + 2) a)) = D ∧
        E.circles ((newPair n n le_rfl).adjoint.comp (Diagram.rotation (n + 2) a)) = 0 := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  obtain ⟨a, E, harc, hc, he, hl₀, hl⟩ := Diagram.exists_cap_factorisation D hu
  refine ⟨a, E, ?_⟩
  rw [← lastCap_eq, (Diagram.comp_rotation _ a).1]
  refine ⟨Diagram.ext (funext harc) ?_, hc⟩
  show _ + E.loops + Gluing.essentialCircles E _ = D.loops
  rw [hl₀, he, hl]
  omega

/-- **Every annular diagram is made outwards by adding curves, joining neighbouring points and
turning.** -/
theorem built (D : Diagram n m) : Built (⟨m, D, 0⟩ : Drawing n) := by
  induction hN : n + m using Nat.strong_induction_on generalizing n m with
  | _ N ih =>
    subst hN
    by_cases hin : D.throughCount = n
    · by_cases hout : D.adjoint.throughCount = m
      · have hle := D.throughCount_le
        have hle' := D.adjoint.throughCount_le
        obtain rfl : n = m := by omega
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Diagram.eq_concentric D]
          exact built_concentric _
        · obtain ⟨c, rfl⟩ := D.exists_eq_rotation hn hin
          have h := (Built.start (n := n)).turn c
          rw [Drawing.turn, glue, Diagram.comp_id, Diagram.circles_id_right] at h
          exact h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
          (Oriented.two_le_of_throughCount_ne D.adjoint hout)
        obtain ⟨a, E, hE, -⟩ := exists_eq_comp_joinPair D.adjoint hout
        have hD := congrArg Diagram.adjoint hE
        rw [Diagram.adjoint_adjoint, Diagram.adjoint_comp, Diagram.adjoint_comp,
          Diagram.adjoint_adjoint, adjoint_rotation, Diagram.comp_assoc] at hD
        have h := ((ih _ (by omega) E.adjoint rfl).add k le_rfl).turn (-a)
        rw [add_mk le_rfl, Drawing.turn, glue, glue, (newPair_comp_circles _ _).1,
          (rotation_comp_circles _ _).1, hD] at h
        exact h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Oriented.two_le_of_throughCount_ne D hin)
      obtain ⟨a, E, hE, hE'⟩ := exists_eq_comp_joinPair D hin
      have h := ((Built.start (n := k + 2)).turn a).join k le_rfl
      rw [Drawing.turn, join_mk le_rfl, glue, glue, Diagram.comp_id, Diagram.circles_id_right,
        (Diagram.comp_rotation _ a).2] at h
      have h' := h.after (ih _ (by omega) E rfl)
      rw [Drawing.after, glue, hE, hE'] at h'
      exact h'

/-! ### Drawings as lists of slices -/

/-- The drawing `X` is that of a list of slices around `X₀` between an upper edge with `t` points
and a lower edge with `u` points. -/
def IsDrawn (a : ℕ) (X₀ : Drawing n) (t u : ℕ) (X : Drawing n) : Prop :=
  ∃ w : List HSlice, Rows t w u ∧ holes w = [a] ∧ around X₀ t w = X

namespace IsDrawn

variable {a t u : ℕ} {X₀ X : Drawing n} (hX₀ : X₀.1 = a + a)
include hX₀

/-- The number of outer points of a list of slices. -/
theorem size (h : IsDrawn a X₀ t u X) : X.1 = t + u := by
  obtain ⟨w, h₁, h₂, rfl⟩ := h
  exact size_around h₂ h₁ hX₀

/-- The last upper point moved to the lower edge. -/
theorem down (h : IsDrawn a X₀ (t + 1) u X) : IsDrawn a X₀ t (u + 1) X := by
  have hs := h.size hX₀
  obtain ⟨w, h₁, h₂, rfl⟩ := h
  have h₃ : Rows (t + 1 + 1) w (u + 1) := map_shift_zero w ▸ rows_shift h₁ 0 1
  refine ⟨(t, Sum.inl true) :: w, ⟨le_rfl, h₃⟩, h₂, ?_⟩
  show join t (around X₀ (t + 1 + 1) w) = _
  rw [← add_around hX₀ h₂ h₁, join_add_succ (by omega)]

/-- The last lower point moved to the upper edge. -/
theorem up (h : IsDrawn a X₀ t (u + 1) X) : IsDrawn a X₀ (t + 1) u X := by
  have hs := h.size hX₀
  obtain ⟨w, h₁, h₂, rfl⟩ := h
  have h₃ : Rows (t + 1) w (u + 1 + 1) := map_shift_zero w ▸ rows_shift h₁ 0 1
  have h₄ : Rows (u + 1 + 1) [((u, Sum.inl false) : HSlice)] u := ⟨le_rfl, rfl⟩
  refine ⟨w ++ [(u, Sum.inl false)], rows_append h₃ h₄, by rw [holes_append, h₂]; rfl, ?_⟩
  have hs' := size_add (i := t) (X := around X₀ t w) (by omega)
  rw [around_append hX₀ h₂ h₃ rfl h₄, ← add_around hX₀ h₂ h₁]
  show join ((add t (around X₀ t w)).1 - 2 - u) (add t (around X₀ t w)) = _
  rw [show (add t (around X₀ t w)).1 - 2 - u = t + 1 by omega, join_succ_add (by omega)]

/-- The outer points can be divided between the edges in every way. -/
theorem split {t' u' : ℕ} (h : IsDrawn a X₀ t u X) (h' : t' + u' = X.1) :
    IsDrawn a X₀ t' u' X := by
  have hs := h.size hX₀
  have h₀ : ∀ t u, IsDrawn a X₀ t u X → IsDrawn a X₀ 0 (t + u) X := by
    intro t
    induction t with
    | zero => exact fun u h => by rwa [Nat.zero_add]
    | succ t ih =>
      intro u h
      rw [Nat.add_right_comm]
      exact ih (u + 1) (h.down hX₀)
  have h₁ : ∀ t u, IsDrawn a X₀ 0 (t + u) X → IsDrawn a X₀ t u X := by
    intro t
    induction t with
    | zero => exact fun u h => by rwa [Nat.zero_add] at h
    | succ t ih =>
      intro u h
      rw [Nat.add_right_comm] at h
      exact (ih (u + 1) h).up hX₀
  refine h₁ t' u' ?_
  rw [h', hs]
  exact h₀ t u h

/-- A new curve as a cup of the list. -/
theorem add {i : ℕ} (h : IsDrawn a X₀ t u X) (hi : i ≤ X.1) :
    IsDrawn a X₀ (X.1 + 2) 0 (add i X) := by
  obtain ⟨w, h₁, h₂, h₃⟩ := h.split hX₀ (Nat.add_zero X.1)
  refine ⟨(i, Sum.inl false) :: w, ⟨Nat.add_le_add_right hi 2, h₁⟩, h₂, ?_⟩
  exact congrArg (Drawing.add i) h₃

/-- Joined points as a cap of the list. -/
theorem join {i : ℕ} (h : IsDrawn a X₀ t u X) (hi : i + 2 ≤ X.1) :
    IsDrawn a X₀ (X.1 - 2) 0 (join i X) := by
  obtain ⟨w, h₁, h₂, h₃⟩ := h.split hX₀ (Nat.add_zero X.1)
  have e : X.1 - 2 + 2 = X.1 := by omega
  refine ⟨(i, Sum.inl true) :: w, ⟨show i + 0 ≤ _ by omega, ?_⟩, h₂, ?_⟩
  · show Rows (X.1 - 2 + 2) w 0
    rwa [e]
  · show Drawing.join i (around X₀ (X.1 - 2 + 2) w) = _
    rw [e, h₃]

/-- A curve across the cut as a string on the left. -/
theorem wrap (h : IsDrawn a X₀ t u X) : IsDrawn a X₀ (t + 1) (u + 1) (wrap X) := by
  obtain ⟨w, h₁, h₂, rfl⟩ := h
  exact ⟨w.map (Slice.shift 1), rows_shift h₁ 1 0, (holes_map_shift w 1).trans h₂,
    (wrap_around hX₀ h₂ h₁).symm⟩

/-- A turned circle as strings that pass the hole. -/
theorem turn (h : IsDrawn a X₀ t u X) (c : ℤ) : IsDrawn a X₀ t u (turn c X) := by
  have hs := h.size hX₀
  rcases Nat.eq_zero_or_pos X.1 with h0 | h0
  · suffices e : Drawing.turn c X = X by rwa [e]
    obtain ⟨m, X⟩ := X
    obtain rfl : m = 0 := h0
    have e : Diagram.rotation 0 c = Diagram.id 0 := diagram_zero_ext rfl
    rw [Drawing.turn, e, glue_id]
  · have h₁ : ∀ {Y : Drawing n}, IsDrawn a X₀ t u Y → IsDrawn a X₀ t u (Drawing.turn 1 Y) := by
      intro Y hY
      have hY' := hY.size hX₀
      rw [← join_last_wrap (by omega)]
      have hw := size_wrap Y
      refine ((hY.wrap hX₀).join hX₀ (by omega)).split hX₀ ?_
      have := size_join (i := Y.1) (X := Drawing.wrap Y) (by omega)
      omega
    have h₂ : ∀ {Y : Drawing n}, IsDrawn a X₀ t u Y → IsDrawn a X₀ t u (Drawing.turn (-1) Y) := by
      intro Y hY
      have hY' := hY.size hX₀
      rw [← join_zero_wrap (by omega)]
      have hw := size_wrap Y
      refine ((hY.wrap hX₀).join hX₀ (by omega)).split hX₀ ?_
      have := size_join (i := 0) (X := Drawing.wrap Y) (by omega)
      omega
    induction c using Int.induction_on with
    | zero => rwa [turn_zero]
    | succ k ih => rw [add_comm, ← turn_turn]; exact h₁ ih
    | pred k ih => rw [sub_eq_neg_add, ← turn_turn]; exact h₂ ih

end IsDrawn

/-- Every drawing made outwards is that of a list of slices. -/
theorem Built.isDrawn {a : ℕ} (hn : n = a + a) {X : Drawing n} (h : Built X) {t u : ℕ}
    (htu : t + u = X.1) : IsDrawn a ⟨n, Diagram.id n, 0⟩ t u X := by
  have key : ∃ t u, IsDrawn a ⟨n, Diagram.id n, 0⟩ t u X := by
    clear htu
    induction h with
    | start =>
      refine ⟨a, a, [(0, Sum.inr ⟨a, none⟩)], ⟨(Nat.zero_add a).le, ?_⟩, rfl, ?_⟩
      · show a - a + a = a
        omega
      · show (beside a (a - 0 - a) _) = _
        rw [Nat.sub_zero, Nat.sub_self]
        rfl
    | add i h _ ih =>
      obtain ⟨t, u, ih⟩ := ih
      exact ⟨_, _, ih.add hn h⟩
    | join i h _ ih =>
      obtain ⟨t, u, ih⟩ := ih
      exact ⟨_, _, ih.join hn h⟩
    | turn c _ ih =>
      obtain ⟨t, u, ih⟩ := ih
      exact ⟨_, _, ih.turn hn c⟩
  obtain ⟨t', u', h'⟩ := key
  exact h'.split hn htu

/-- A list of slices without a hole consists of cups and caps. -/
theorem exists_plainWord {w : List HSlice} {N b : ℕ} (h : holes w = []) (hw : Rows N w b) :
    ∃ p : List (ℕ × Bool), w = plainWord p ∧ PlainValid N p b := by
  induction w generalizing N with
  | nil => exact ⟨[], rfl, hw⟩
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at h
    obtain ⟨h₁, h₂⟩ := hw
    obtain ⟨p, rfl, hp⟩ := ih h.2 h₂
    rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
    · exact ⟨(i, false) :: p, rfl, h₁, hp⟩
    · exact ⟨(i, true) :: p, rfl, h₁, hp⟩
    · exact absurd h.1 (by simp [Slice.hole])
    · exact x.elim

/-- A list of slices with one hole consists of cups and caps above and below it. -/
theorem exists_split {w : List HSlice} {N b a : ℕ} (h : holes w = [a]) (hw : Rows N w b) :
    ∃ (p : List (ℕ × Bool)) (i r : ℕ) (q : List (ℕ × Bool)),
      w = plainWord p ++ (i, Sum.inr ⟨a, none⟩) :: plainWord q ∧ PlainValid N p (i + a + r) ∧
        PlainValid (i + a + r) q b := by
  induction w generalizing N with
  | nil => simp [holes] at h
  | cons g w ih =>
    rw [holes_cons] at h
    obtain ⟨h₁, h₂⟩ := hw
    rcases g with ⟨i, e | ⟨k, _ | x⟩⟩
    · obtain ⟨p, j, r, q, rfl, hp, hq⟩ := ih h h₂
      rcases e with _ | _
      · exact ⟨(i, false) :: p, j, r, q, rfl, ⟨h₁, hp⟩, hq⟩
      · exact ⟨(i, true) :: p, j, r, q, rfl, ⟨h₁, hp⟩, hq⟩
    · obtain ⟨rfl, h'⟩ : k = a ∧ holes w = [] := by simpa [Slice.hole] using h
      obtain ⟨q, rfl, hq⟩ := exists_plainWord h' h₂
      have h₁' : i + k ≤ N := h₁
      have hq' : PlainValid (N - k + k) q b := hq
      exact ⟨[], i, N - i - k, q, rfl, show N = i + k + (N - i - k) by omega,
        hq'.cast (by omega) rfl⟩
    · exact x.elim

/-- The two shadings are different as bits. -/
theorem shadeBit_injective : Function.Injective shadeBit := by
  intro s s' h
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

/-- A list of slices that draws a shaded diagram is that of an annular tangle. -/
theorem exists_word_eq {a b : ShadedObj} {w : List HSlice} (h₁ : Rows b.weight w b.weight)
    (h₂ : holes w = [a.weight]) {D : Diagram a.size b.size} (hD : D.IsShaded a b) {k : ℕ}
    (h₃ : around ⟨a.size, Diagram.id a.size, 0⟩ b.weight w = ⟨b.size, D, k⟩) :
    ∃ T : AnnularTLTangle a b, T.word = w := by
  obtain ⟨p, i, r, q, rfl, hp, hq⟩ := exists_split h₂ h₁
  have hpar : parity (⟨b.size, D, k⟩ : Drawing a.size) = i := by
    rw [← h₃, parity_around]
    exact (congrArg (· + (i : ZMod 2)) (crossingParity_id _)).trans (zero_add _)
  have hs : shade (markShade b) i = markShade a := by
    refine shadeBit_injective ?_
    rw [shadeBit_shade, ← hpar, markShade_eq, markShade_eq]
    refine (congrArg _ ((Diagram.isShaded_iff D).1 hD).2).trans ?_
    rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact ⟨⟨i, r, p, q, hp, hq, hs⟩, rfl⟩

/-- **Every shaded annular diagram is the diagram of an annular tangle without contractible
circles.** -/
theorem exists_diagram_eq {a b : ShadedObj} (D : ShadedDiagram a b) :
    ∃ T : AnnularTLTangle a b, diagram T = D.1 ∧ circles T = 0 := by
  obtain ⟨w, h₁, h₂, h₃⟩ := (built D.1).isDrawn (two_mul a.weight) (two_mul b.weight).symm
  obtain ⟨T, rfl⟩ := exists_word_eq h₁ h₂ D.2 h₃
  have hT : drawing T = ⟨b.size, D.1, 0⟩ := h₃
  rw [drawing_eq] at hT
  have := eq_of_heq (Sigma.mk.inj hT).2
  exact ⟨T, congrArg Prod.fst this, congrArg Prod.snd this⟩

end FurtherNotions.AnnularLink
