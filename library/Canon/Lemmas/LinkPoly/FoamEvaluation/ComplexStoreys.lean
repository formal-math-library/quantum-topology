/-
The circles between the storeys of two steps at different crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneCircles

/-!
# The middle storeys of two steps

In a filled stack of two steps the circles run, between the heights `1/8` and `1/2`, over the
points at which the pigments part and along the sides of the two squares at `3/16` and `3/8`.
Every such path ends outside these heights, and moving the squares past each other carries the
paths of the one order to those of the other, fixing the outside.

* `GlFoam.DrawnDiagram.StoreyEdge`: these edges.
* `GlFoam.DrawnDiagram.StoreyEdge.exists_outside`: paths lead out.
* `GlFoam.DrawnDiagram.StoreyEdge.reachable_exchange`: the move to the other order.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

/-- The pigments on the pieces at a point. -/
def piecesAt (g : D.Piece → Finset (Fin N)) (p : ℝ × ℝ) : Set (Finset (Fin N)) :=
  {S | ∃ x, (D.pieceTail x = p ∨ D.pieceHead x = p) ∧ g x = S}

/-- The pigments that meet at a piece in the square of a step of the pigment `a`. -/
def piecesOn (g g' : D.Piece → Finset (Fin N)) (a : Fin N) (x : D.Piece) :
    Set (Finset (Fin N)) :=
  {g x, g' x, {a}}

/-- The four segments of a ladder along the square of its steps. -/
def IsSquarePiece (c : Fin D.numCrossings) (x : D.Piece) : Prop :=
  ∃ l : Fin 8, (l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) ∧ x = .inr (c, l)

/-- The corners of the square of a crossing. -/
def IsInner (c : Fin D.numCrossings) (p : ℝ × ℝ) : Prop :=
  ∃ l : Fin 8, 4 ≤ l ∧ D.node c l = p

/-- The edges of the circles of `i` and `j` between the outer parts of a filled stack of a step
at `c` moving `a` and then one at `d` moving `b`. -/
inductive StoreyEdge (c d : Fin D.numCrossings) (a b : Fin N)
    (g g₁ g'' : D.Piece → Finset (Fin N)) (i j : Fin N) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop
  | low₁ (p) : Parted (D.piecesAt g p) i j → StoreyEdge c d a b g g₁ g'' i j (p, 1 / 8) (p, 3 / 16)
  | high₁ (p) : Parted (D.piecesAt g₁ p) i j →
      StoreyEdge c d a b g g₁ g'' i j (p, 3 / 16) (p, 1 / 4)
  | low₂ (p) : Parted (D.piecesAt g₁ p) i j →
      StoreyEdge c d a b g g₁ g'' i j (p, 1 / 4) (p, 3 / 8)
  | high₂ (p) : Parted (D.piecesAt g'' p) i j →
      StoreyEdge c d a b g g₁ g'' i j (p, 3 / 8) (p, 1 / 2)
  | side₁ (x) : D.IsSquarePiece c x → Parted (D.piecesOn g g₁ a x) i j →
      StoreyEdge c d a b g g₁ g'' i j (D.pieceTail x, 3 / 16) (D.pieceHead x, 3 / 16)
  | side₂ (x) : D.IsSquarePiece d x → Parted (D.piecesOn g₁ g'' b x) i j →
      StoreyEdge c d a b g g₁ g'' i j (D.pieceTail x, 3 / 8) (D.pieceHead x, 3 / 8)

variable {D} {c d : Fin D.numCrossings} {a b : Fin N} {i j : Fin N} {r r₁ r₂ r' : D.State}
  {g g₁ g₂ g'' : D.Piece → Finset (Fin N)}

/-- A step read backwards. -/
theorem IsColourStep.symm {g' : D.Piece → Finset (Fin N)} (s : D.IsColourStep a r r' g g') :
    D.IsColourStep a r' r g' g := fun x k => by
  have := s x k
  split_ifs at * <;> omega

/-- A square piece has its ends at the corners of the square. -/
theorem IsSquarePiece.isInner {x : D.Piece} (hx : D.IsSquarePiece c x) :
    D.IsInner c (D.pieceTail x) ∧ D.IsInner c (D.pieceHead x) := by
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨⟨ladderSource l, by rcases hl with rfl | rfl | rfl | rfl <;> decide, rfl⟩,
    ⟨ladderTarget l, by rcases hl with rfl | rfl | rfl | rfl <;> decide, rfl⟩⟩

/-- The squares of two crossings have no corner in common. -/
theorem IsInner.not_isInner {p : ℝ × ℝ} (h : D.IsInner c p) (hcd : c ≠ d) : ¬ D.IsInner d p := by
  obtain ⟨l, hl, rfl⟩ := h
  rintro ⟨l', -, h'⟩
  exact hcd (D.inner_inj hl h'.symm).1

/-- The outer labels of a ladder do not depend on the thickness of its rung. -/
theorem ladderLabel_congr (a b s s' : ℕ) {l : Fin 8} (hl : ¬ (l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5)) :
    ladderLabel a b s l = ladderLabel a b s' l := by
  have h : ∀ s, ladderLabel a b s 0 = a ∧ ladderLabel a b s 1 = b ∧ ladderLabel a b s 6 = a ∧
      ladderLabel a b s 7 = b := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h₀, h₁, h₆, h₇⟩ := h s
  obtain ⟨h₀', h₁', h₆', h₇'⟩ := h s'
  fin_cases l
  exacts [h₀.trans h₀'.symm, h₁.trans h₁'.symm, absurd (by decide) hl, absurd (by decide) hl,
    absurd (by decide) hl, absurd (by decide) hl, h₆.trans h₆'.symm, h₇.trans h₇'.symm]

/-- A step changes thicknesses only in its square. -/
theorem isSquarePiece_of_thickness_ne (h₁ : ∀ e, e ≠ c → r₁ e = r e) {x : D.Piece}
    (hx : D.pieceThickness r₁ x ≠ D.pieceThickness r x) : D.IsSquarePiece c x := by
  obtain ⟨l, rfl⟩ := D.exists_inr_of_thickness_ne h₁ hx
  exact ⟨l, by_contra fun hl => hx (ladderLabel_congr _ _ _ _ hl), rfl⟩

/-- A step changes the pigments only at the corners of its square. -/
theorem piecesAt_eq_of_not_isInner (h₁ : ∀ e, e ≠ c → r₁ e = r e)
    (s : D.IsColourStep a r r₁ g g₁) {p : ℝ × ℝ} (hp : ¬ D.IsInner c p) :
    D.piecesAt g₁ p = D.piecesAt g p := by
  ext S
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [s.eq_of_thickness_eq (by_contra fun hne => hp ?_)]
  have hi := (isSquarePiece_of_thickness_ne h₁ hne).isInner
  rcases hx with rfl | rfl
  exacts [hi.1, hi.2]

open Classical in
/-- The pigment `i` at a corner: what comes in goes out. -/
theorem indicator_corner (hg : ∀ p k, ∑ x, (if k ∈ g x then (1 : ℤ) else 0) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0)
    (c : Fin D.numCrossings) (k : Fin N) {n : Fin 8} (hn : 4 ≤ n) :
    ∑ l : Fin 8, (if k ∈ g (.inr (c, l)) then (1 : ℤ) else 0) *
      ((if ladderTarget l = n then 1 else 0) - if ladderSource l = n then 1 else 0) = 0 := by
  have h := hg (D.node c n) k
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_add,
    Finset.sum_eq_single c] at h
  · simpa [pieceHead, pieceTail, (D.node_injective c).eq_iff] using h
  · intro e _ he
    have hne : ∀ m, D.node e m ≠ D.node c n := fun m h' => he (D.inner_inj hn h'.symm).1.symm
    exact Finset.sum_eq_zero fun l _ => by simp [pieceHead, pieceTail, hne]
  · simp
  · intro e _
    simp [pieceHead, pieceTail, Ne.symm (D.inner_ne_end c hn e).1,
      Ne.symm (D.inner_ne_end c hn e).2]

open Classical in
/-- At a parted side of the square the pigments part at a corner too, or at the next side. -/
theorem parted_corner (hg : ∀ p k, ∑ x, (if k ∈ g x then (1 : ℤ) else 0) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0)
    (s : D.IsColourStep a r r₁ g g₁) (hr : (r₁ c : ℕ) = r c + 1) {l : Fin 8}
    (hl : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5)
    (hp : Parted (D.piecesOn g g₁ a (.inr (c, l))) i j) :
    ∃ n : Fin 8, (Parted (D.piecesAt g (D.node c n)) i j ∨
        Parted (D.piecesAt g₁ (D.node c n)) i j) ∧
      (ladderSource l = n ∨ ladderTarget l = n ∨
        l = 2 ∧ n = 5 ∧ Parted (D.piecesOn g g₁ a (.inr (c, 4))) i j) := by
  have h1 := D.rung_le r₁ c
  have h3 := D.le_rung r c
  have ht : ∀ k : Fin N, ∀ m : Fin 8, (if k ∈ g₁ (.inr (c, m)) then (1 : ℤ) else 0) =
      (if k ∈ g (.inr (c, m)) then 1 else 0) +
        if a = k then ![0, 0, 1, -1, 1, 1, 0, 0] m else 0 := by
    intro k m
    rw [s _ k]
    have hs : D.rung r₁ c = D.rung r c + 1 := by simp only [rung]; omega
    fin_cases m <;> simp [pieceThickness, ladderLabel, hs] <;> split_ifs <;> omega
  have hat : ∀ (f : D.Piece → Finset (Fin N)) (n : Fin 8) (m m' : Fin 8),
      (ladderSource m = n ∨ ladderTarget m = n) → (ladderSource m' = n ∨ ladderTarget m' = n) →
      (i ∈ f (.inr (c, m)) ∧ j ∉ f (.inr (c, m))) →
      (j ∈ f (.inr (c, m')) ∧ i ∉ f (.inr (c, m'))) →
      Parted (D.piecesAt f (D.node c n)) i j := fun f n m m' hm hm' a₁ a₂ =>
    ⟨⟨_, ⟨_, hm.imp (fun e => by rw [← e]; rfl) fun e => by rw [← e]; rfl, rfl⟩, a₁⟩,
      ⟨_, ⟨_, hm'.imp (fun e => by rw [← e]; rfl) fun e => by rw [← e]; rfl, rfl⟩, a₂⟩⟩
  have b5i := indicator_corner hg c i (n := 5) (by decide)
  have b5j := indicator_corner hg c j (n := 5) (by decide)
  have b6i := indicator_corner hg c i (n := 6) (by decide)
  have b6j := indicator_corner hg c j (n := 6) (by decide)
  have b4i := indicator_corner hg c i (n := 4) (by decide)
  have b4j := indicator_corner hg c j (n := 4) (by decide)
  simp [Fin.sum_univ_eight, ladderTarget, ladderSource] at b5i b5j b6i b6j b4i b4j
  have t := fun m => And.intro (ht i m) (ht j m)
  simp [Parted, piecesOn] at hp
  rcases hl with rfl | rfl | rfl | rfl
  · have t2 := t 2; have t4 := t 4; have t0 := t 0
    simp at t2 t4 t0
    by_cases hn : Parted (D.piecesOn g g₁ a (.inr (c, 4))) i j
    · refine ⟨5, ?_, Or.inr (Or.inr ⟨rfl, rfl, hn⟩)⟩
      have t3 := t 3; have t1 := t 1
      simp at t3 t1
      simp [Parted, piecesOn] at hn
      have p13 := hat g 5 1 3 (by decide) (by decide)
      have p31 := hat g 5 3 1 (by decide) (by decide)
      have p14 := hat g 5 1 4 (by decide) (by decide)
      have p41 := hat g 5 4 1 (by decide) (by decide)
      have p34 := hat g 5 3 4 (by decide) (by decide)
      have p43 := hat g 5 4 3 (by decide) (by decide)
      have q13 := hat g₁ 5 1 3 (by decide) (by decide)
      have q31 := hat g₁ 5 3 1 (by decide) (by decide)
      have q14 := hat g₁ 5 1 4 (by decide) (by decide)
      have q41 := hat g₁ 5 4 1 (by decide) (by decide)
      have q34 := hat g₁ 5 3 4 (by decide) (by decide)
      have q43 := hat g₁ 5 4 3 (by decide) (by decide)
      grind
    · refine ⟨4, ?_, Or.inl rfl⟩
      simp [Parted, piecesOn] at hn
      have p04 := hat g 4 0 4 (by decide) (by decide)
      have p40 := hat g 4 4 0 (by decide) (by decide)
      have q04 := hat g₁ 4 0 4 (by decide) (by decide)
      have q40 := hat g₁ 4 4 0 (by decide) (by decide)
      grind
  · refine ⟨5, ?_, Or.inl rfl⟩
    have t3 := t 3; have t4 := t 4; have t1 := t 1
    simp at t3 t4 t1
    have p34 := hat g 5 3 4 (by decide) (by decide)
    have p43 := hat g 5 4 3 (by decide) (by decide)
    have q34 := hat g₁ 5 3 4 (by decide) (by decide)
    have q43 := hat g₁ 5 4 3 (by decide) (by decide)
    grind
  · refine ⟨5, ?_, Or.inl rfl⟩
    have t3 := t 3; have t4 := t 4; have t1 := t 1
    simp at t3 t4 t1
    have p34 := hat g 5 3 4 (by decide) (by decide)
    have p43 := hat g 5 4 3 (by decide) (by decide)
    have q34 := hat g₁ 5 3 4 (by decide) (by decide)
    have q43 := hat g₁ 5 4 3 (by decide) (by decide)
    grind
  · refine ⟨6, ?_, Or.inr (Or.inl rfl)⟩
    have t3 := t 3; have t5 := t 5; have t6 := t 6
    simp at t3 t5 t6
    have p35 := hat g 6 3 5 (by decide) (by decide)
    have p53 := hat g 6 5 3 (by decide) (by decide)
    have q35 := hat g₁ 6 3 5 (by decide) (by decide)
    have q53 := hat g₁ 6 5 3 (by decide) (by decide)
    grind

/-- The heights outside the middle storeys. -/
def outside : Set ((ℝ × ℝ) × ℝ) :=
  {v | v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2}

/-- Two edges of the middle storeys that meet outside are one. -/
theorem StoreyEdge.eq_of_outside {u v u' v' w : (ℝ × ℝ) × ℝ}
    (h : D.StoreyEdge c d a b g g₁ g'' i j u v) (h' : D.StoreyEdge c d a b g g₁ g'' i j u' v')
    (hw : w ∈ outside) (hu : w = u ∨ w = v) (hu' : w = u' ∨ w = v') :
    u = u' ∧ v = v' := by
  have key : ∀ {u v}, D.StoreyEdge c d a b g g₁ g'' i j u v → (w = u ∨ w = v) →
      (u = (w.1, 1 / 8) ∧ v = (w.1, 3 / 16) ∧ w.2 = 1 / 8) ∨
        (u = (w.1, 3 / 8) ∧ v = (w.1, 1 / 2) ∧ w.2 = 1 / 2) := by
    intro u v h hu
    cases h <;> rcases hu with rfl | rfl <;> simp [outside] at hw ⊢ <;> norm_num at hw
  rcases key h hu with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    rcases key h' hu' with ⟨f₁, f₂, f₃⟩ | ⟨f₁, f₂, f₃⟩ <;> subst e₁ e₂ f₁ f₂ <;>
    first
      | exact ⟨rfl, rfl⟩
      | (exfalso; rw [e₃] at f₃; norm_num at f₃)

variable {G : SimpleGraph ((ℝ × ℝ) × ℝ)}

/-- Where the pigments part at a corner, a circle leads out. -/
theorem exists_outside_of_parted
    (hG : ∀ u v, D.StoreyEdge c d a b g g₁ g'' i j u v → G.Reachable u v)
    (hcd : c ≠ d) (h₁ : ∀ e, e ≠ c → r₁ e = r e) (h₁' : ∀ e, e ≠ d → r' e = r₁ e)
    (s₁ : D.IsColourStep a r r₁ g g₁) (s₂ : D.IsColourStep b r₁ r' g₁ g'') (p : ℝ × ℝ) :
    (Parted (D.piecesAt g p) i j → ∃ w ∈ outside, G.Reachable (p, 3 / 16) w) ∧
      (Parted (D.piecesAt g₁ p) i j →
        (∃ w ∈ outside, G.Reachable (p, 3 / 16) w) ∧ ∃ w ∈ outside, G.Reachable (p, 3 / 8) w) ∧
      (Parted (D.piecesAt g'' p) i j → ∃ w ∈ outside, G.Reachable (p, 3 / 8) w) := by
  have o₁ : ((p, 1 / 8) : (ℝ × ℝ) × ℝ) ∈ outside := Or.inl le_rfl
  have o₂ : ((p, 1 / 2) : (ℝ × ℝ) × ℝ) ∈ outside := Or.inr le_rfl
  refine ⟨fun h => ⟨_, o₁, (hG _ _ (.low₁ p h)).symm⟩, fun h => ?_,
    fun h => ⟨_, o₂, hG _ _ (.high₂ p h)⟩⟩
  have mid : G.Reachable (p, 3 / 16) (p, 3 / 8) :=
    (hG _ _ (.high₁ p h)).trans (hG _ _ (.low₂ p h))
  by_cases hp : D.IsInner d p
  · have h0 : Parted (D.piecesAt g p) i j :=
      piecesAt_eq_of_not_isInner h₁ s₁ (hp.not_isInner hcd.symm) ▸ h
    have k := (hG _ _ (.low₁ p h0)).symm
    exact ⟨⟨_, o₁, k⟩, ⟨_, o₁, mid.symm.trans k⟩⟩
  · have h2 : Parted (D.piecesAt g'' p) i j :=
      (piecesAt_eq_of_not_isInner h₁' s₂ hp).symm ▸ h
    have k := hG _ _ (.high₂ p h2)
    exact ⟨⟨_, o₂, mid.trans k⟩, ⟨_, o₂, k⟩⟩

open Classical in
/-- Every circle through the middle storeys leads out. -/
theorem StoreyEdge.exists_outside
    (hG : ∀ u v, D.StoreyEdge c d a b g g₁ g'' i j u v → G.Reachable u v)
    (hcd : c ≠ d) (h₁ : ∀ e, e ≠ c → r₁ e = r e) (h₁' : ∀ e, e ≠ d → r' e = r₁ e)
    (hc : (r₁ c : ℕ) = r c + 1 ∨ (r c : ℕ) = r₁ c + 1)
    (hd : (r' d : ℕ) = r₁ d + 1 ∨ (r₁ d : ℕ) = r' d + 1)
    (hg : ∀ f ∈ ({g, g₁, g''} : Set _), ∀ p k, ∑ x, (if k ∈ f x then (1 : ℤ) else 0) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0)
    (s₁ : D.IsColourStep a r r₁ g g₁) (s₂ : D.IsColourStep b r₁ r' g₁ g'')
    {u v : (ℝ × ℝ) × ℝ} (h : D.StoreyEdge c d a b g g₁ g'' i j u v) :
    ∃ w ∈ outside, G.Reachable u w := by
  have out := exists_outside_of_parted hG hcd h₁ h₁' s₁ s₂
  cases h with
  | low₁ p _ => exact ⟨_, Or.inl le_rfl, SimpleGraph.Reachable.refl _⟩
  | high₁ p hp => exact ((out p).2.1 hp).1
  | low₂ p hp =>
    obtain ⟨w, hw, hr⟩ := ((out p).2.1 hp).1
    exact ⟨w, hw, (hG _ _ (.high₁ p hp)).symm.trans hr⟩
  | high₂ p hp => exact (out p).2.2 hp
  | side₁ x hx hp =>
    obtain ⟨l, hl, rfl⟩ := id hx
    obtain ⟨n, hn, hend⟩ : ∃ n : Fin 8, (Parted (D.piecesAt g (D.node c n)) i j ∨
        Parted (D.piecesAt g₁ (D.node c n)) i j) ∧ (ladderSource l = n ∨ ladderTarget l = n ∨
        l = 2 ∧ n = 5 ∧ Parted (D.piecesOn g g₁ a (.inr (c, 4))) i j) := by
      rcases hc with hc | hc
      · exact parted_corner (hg g (Or.inl rfl)) s₁ hc hl hp
      · have e : ∀ x, D.piecesOn g g₁ a x = D.piecesOn g₁ g a x := fun x => Set.insert_comm ..
        rw [e] at hp
        obtain ⟨n, hn, hend⟩ := parted_corner (hg g₁ (Or.inr (Or.inl rfl))) s₁.symm hc hl hp
        exact ⟨n, hn.symm, by rwa [e]⟩
    obtain ⟨w, hw, hr⟩ : ∃ w ∈ outside, G.Reachable (D.node c n, 3 / 16) w :=
      hn.elim (out _).1 fun h => ((out _).2.1 h).1
    refine ⟨w, hw, SimpleGraph.Reachable.trans ?_ hr⟩
    rcases hend with rfl | rfl | ⟨rfl, rfl, h4⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hG _ _ (.side₁ _ hx hp)
    · exact (hG _ _ (.side₁ _ ⟨4, by decide, rfl⟩ h4)).symm
  | side₂ x hx hp =>
    obtain ⟨l, hl, rfl⟩ := id hx
    obtain ⟨n, hn, hend⟩ : ∃ n : Fin 8, (Parted (D.piecesAt g₁ (D.node d n)) i j ∨
        Parted (D.piecesAt g'' (D.node d n)) i j) ∧ (ladderSource l = n ∨ ladderTarget l = n ∨
        l = 2 ∧ n = 5 ∧ Parted (D.piecesOn g₁ g'' b (.inr (d, 4))) i j) := by
      rcases hd with hd | hd
      · exact parted_corner (hg g₁ (Or.inr (Or.inl rfl))) s₂ hd hl hp
      · have e : ∀ x, D.piecesOn g₁ g'' b x = D.piecesOn g'' g₁ b x := fun x => Set.insert_comm ..
        rw [e] at hp
        obtain ⟨n, hn, hend⟩ :=
          parted_corner (hg g'' (Or.inr (Or.inr rfl))) s₂.symm hd hl hp
        exact ⟨n, hn.symm, by rwa [e]⟩
    obtain ⟨w, hw, hr⟩ : ∃ w ∈ outside, G.Reachable (D.node d n, 3 / 8) w :=
      hn.elim (fun h => ((out _).2.1 h).2) (out _).2.2
    refine ⟨w, hw, SimpleGraph.Reachable.trans ?_ hr⟩
    rcases hend with rfl | rfl | ⟨rfl, rfl, h4⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hG _ _ (.side₂ _ hx hp)
    · exact (hG _ _ (.side₂ _ ⟨4, by decide, rfl⟩ h4)).symm

open Classical in
/-- The move of the middle storeys that carries the squares to their heights in the other
order. -/
noncomputable def storeyMove (c d : Fin D.numCrossings) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2 then v
  else if D.IsInner c v.1 then (v.1, if v.2 = 3 / 16 then 3 / 8 else 1 / 2)
  else if D.IsInner d v.1 then (v.1, if v.2 = 3 / 8 then 3 / 16 else 1 / 8)
  else (v.1, 1 / 8)

/-- The move fixes the outside. -/
theorem storeyMove_of_outside {v : (ℝ × ℝ) × ℝ} (hv : v ∈ outside) :
    D.storeyMove c d v = v :=
  if_pos hv

/-- The move carries the circles of one order to those of the other. -/
theorem StoreyEdge.reachable_exchange
    (hG : ∀ u v, D.StoreyEdge d c b a g g₂ g'' i j u v → G.Reachable u v)
    (hcd : c ≠ d) (h₁ : ∀ e, e ≠ c → r₁ e = r e) (h₁' : ∀ e, e ≠ d → r' e = r₁ e)
    (h₂ : ∀ e, e ≠ d → r₂ e = r e) (h₂' : ∀ e, e ≠ c → r' e = r₂ e)
    (s₁ : D.IsColourStep a r r₁ g g₁) (s₂ : D.IsColourStep b r₁ r' g₁ g'')
    (t₁ : D.IsColourStep b r r₂ g g₂) (t₂ : D.IsColourStep a r₂ r' g₂ g'')
    {u v : (ℝ × ℝ) × ℝ} (h : D.StoreyEdge c d a b g g₁ g'' i j u v) :
    G.Reachable (D.storeyMove c d u) (D.storeyMove c d v) := by
  have n₁ : ∀ p, ¬ D.IsInner c p → D.piecesAt g₁ p = D.piecesAt g p := fun p hp =>
    piecesAt_eq_of_not_isInner h₁ s₁ hp
  have n₁' : ∀ p, ¬ D.IsInner d p → D.piecesAt g'' p = D.piecesAt g₁ p := fun p hp =>
    piecesAt_eq_of_not_isInner h₁' s₂ hp
  have n₂ : ∀ p, ¬ D.IsInner d p → D.piecesAt g₂ p = D.piecesAt g p := fun p hp =>
    piecesAt_eq_of_not_isInner h₂ t₁ hp
  have n₂' : ∀ p, ¬ D.IsInner c p → D.piecesAt g'' p = D.piecesAt g₂ p := fun p hp =>
    piecesAt_eq_of_not_isInner h₂' t₂ hp
  have m₁₆ : ¬((3 / 16 : ℝ) ≤ 1 / 8 ∨ (1 / 2 : ℝ) ≤ 3 / 16) := by norm_num
  have m₄ : ¬((1 / 4 : ℝ) ≤ 1 / 8 ∨ (1 / 2 : ℝ) ≤ 1 / 4) := by norm_num
  have m₈ : ¬((3 / 8 : ℝ) ≤ 1 / 8 ∨ (1 / 2 : ℝ) ≤ 3 / 8) := by norm_num
  have e₁ : ¬ (1 / 4 : ℝ) = 3 / 16 := by norm_num
  have e₂ : ¬ (3 / 8 : ℝ) = 3 / 16 := by norm_num
  have e₃ : ¬ (1 / 4 : ℝ) = 3 / 8 := by norm_num
  have e₄ : ¬ (3 / 16 : ℝ) = 3 / 8 := by norm_num
  have o₁ : ∀ p, ((p, 1 / 8) : (ℝ × ℝ) × ℝ) ∈ outside := fun p => Or.inl le_rfl
  have o₂ : ∀ p, ((p, 1 / 2) : (ℝ × ℝ) × ℝ) ∈ outside := fun p => Or.inr le_rfl
  cases h with
  | low₁ p hp =>
    by_cases hc : D.IsInner c p
    · have h2 := (n₂ p (hc.not_isInner hcd)).symm ▸ hp
      simp only [storeyMove, le_refl, true_or, if_true, m₁₆, if_false, hc]
      exact ((hG _ _ (.low₁ p hp)).trans (hG _ _ (.high₁ p h2))).trans (hG _ _ (.low₂ p h2))
    · by_cases hd : D.IsInner d p <;>
        simp only [storeyMove, le_refl, true_or, if_true, m₁₆, if_false, hc, hd, e₄] <;> rfl
  | high₁ p hp =>
    by_cases hc : D.IsInner c p
    · have h2 := (n₁' p (hc.not_isInner hcd)).symm ▸ hp
      simp only [storeyMove, m₁₆, m₄, if_false, hc, if_true, e₁]
      exact hG _ _ (.high₂ p h2)
    · by_cases hd : D.IsInner d p <;>
        simp only [storeyMove, m₁₆, m₄, if_false, if_true, hc, hd, e₃, e₄] <;> rfl
  | low₂ p hp =>
    by_cases hc : D.IsInner c p
    · simp only [storeyMove, m₈, m₄, if_false, hc, if_true, e₁, e₂]
      rfl
    · by_cases hd : D.IsInner d p
      · simp only [storeyMove, m₈, m₄, if_false, if_true, hc, hd, e₃]
        exact hG _ _ (.low₁ p (n₁ p hc ▸ hp))
      · simp only [storeyMove, m₈, m₄, if_false, hc, hd]
        rfl
  | high₂ p hp =>
    have k₂ := hG _ _ (.high₂ p hp)
    by_cases hc : D.IsInner c p
    · simp only [storeyMove, m₈, le_refl, or_true, if_false, hc, if_true, e₂]
      rfl
    · have h2 := n₂' p hc ▸ hp
      have k := ((hG _ _ (.high₁ p h2)).trans (hG _ _ (.low₂ p h2))).trans k₂
      by_cases hd : D.IsInner d p
      · simp only [storeyMove, m₈, le_refl, or_true, if_false, if_true, hc, hd]
        exact k
      · simp only [storeyMove, m₈, le_refl, or_true, if_false, if_true, hc, hd]
        exact (hG _ _ (.low₁ p (n₂ p hd ▸ h2))).trans k
  | side₁ x hx hp =>
    simp only [storeyMove, m₁₆, if_false, hx.isInner.1, hx.isInner.2, if_true]
    refine hG _ _ (.side₂ x hx ?_)
    obtain ⟨l, -, rfl⟩ := hx
    have q₁ : g₂ (.inr (c, l)) = g (.inr (c, l)) := t₁.eq_of_thickness_eq
      (D.pieceThickness_congr fun e m he => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        exact he.1 ▸ h₂ c hcd)
    have q₂ : g'' (.inr (c, l)) = g₁ (.inr (c, l)) := s₂.eq_of_thickness_eq
      (D.pieceThickness_congr fun e m he => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        exact he.1 ▸ h₁' c hcd)
    rwa [piecesOn, q₁, q₂]
  | side₂ x hx hp =>
    have hc₁ := hx.isInner.1.not_isInner hcd.symm
    have hc₂ := hx.isInner.2.not_isInner hcd.symm
    simp only [storeyMove, m₈, if_false, hx.isInner.1, hx.isInner.2, hc₁, hc₂, if_true]
    refine hG _ _ (.side₁ x hx ?_)
    obtain ⟨l, -, rfl⟩ := hx
    have q₁ : g₁ (.inr (d, l)) = g (.inr (d, l)) := s₁.eq_of_thickness_eq
      (D.pieceThickness_congr fun e m he => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        exact he.1 ▸ h₁ d hcd.symm)
    have q₂ : g'' (.inr (d, l)) = g₂ (.inr (d, l)) := t₂.eq_of_thickness_eq
      (D.pieceThickness_congr fun e m he => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        exact he.1 ▸ h₂' d hcd.symm)
    rwa [piecesOn, ← q₁, ← q₂]

end DrawnDiagram

end GlFoam
