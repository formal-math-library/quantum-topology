import Canon.Lemmas.Monoid.Complemented

/-!
# The cube condition for simply laced Artin presentations without triangles

Let `adj` be a symmetric relation on an alphabet `S`. The complement
`slCompl adj a b = [b, a]` if `adj a b`, `[b]` if not, `[]` if `a = b` presents the Artin monoid
with the braid relation `a b a = b a b` for adjacent letters and commutation `a b = b a` for the
others. If no three letters are pairwise adjacent, every triple of distinct letters satisfies
the cube condition of `Canon.Lemmas.Monoid.Complemented`, so Garside's cancellation theorem
applies (`slCompl_cancel`); left and right cancellation follow. The braid monoid on the
generators `σ 0, …, σ (m - 1)` is the case `adj i j ↔ i + 1 = j ∨ j + 1 = i`.
-/

namespace Garside

open Complemented

variable {S : Type*} {f : S → S → List S}

/-- Two letters commute in the presentation given by the complement `f`. -/
def Far (f : S → S → List S) (x y : S) : Prop :=
  f x y = [y] ∧ f y x = [x]

/-- Two letters satisfy the braid relation in the presentation given by the complement `f`. -/
def Near (f : S → S → List S) (x y : S) : Prop :=
  f x y = [y, x] ∧ f y x = [x, y]

theorem Far.symm {x y : S} (h : Far f x y) : Far f y x := ⟨h.2, h.1⟩

theorem Near.symm {x y : S} (h : Near f x y) : Near f y x := ⟨h.2, h.1⟩

/-- Commuting letters may be exchanged inside a word. -/
theorem Far.swap {x y : S} (h : Far f x y) (u v : List S) :
    Equiv f (u ++ x :: y :: v) (u ++ y :: x :: v) := by
  have := (Step.mk (f := f) u v x y).equiv
  simpa [h.1, h.2] using this

/-- The braid relation may be applied inside a word. -/
theorem Near.braid {x y : S} (h : Near f x y) (u v : List S) :
    Equiv f (u ++ x :: y :: x :: v) (u ++ y :: x :: y :: v) := by
  have := (Step.mk (f := f) u v x y).equiv
  simpa [h.1, h.2] using this

/-- The elementary reversing cell with prescribed values of the complement. -/
theorem grid_cell {a b : S} {p q : List S} (h₁ : f a b = p) (h₂ : f b a = q) :
    Grid f [a] [b] p q :=
  h₁ ▸ h₂ ▸ Grid.cell a b

/-- The cube condition when the three letters commute pairwise. -/
theorem cube_fff {a b c : S} (hab : Far f a b) (hac : Far f a c) (hbc : Far f b c) :
    Cube f a b c := by
  refine ⟨[b], [a], [c], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    exact grid_cell hab.1 hab.2
  · rw [hac.1, hab.1]
    exact hbc.symm.swap [] []
  · rw [hbc.1, hab.2]
    exact hac.symm.swap [] []

/-- The cube condition when `a`, `b` braid and `c` commutes with both. -/
theorem cube_nff {a b c : S} (hab : Near f a b) (hac : Far f a c) (hbc : Far f b c) :
    Cube f a b c := by
  refine ⟨[b, a], [a, b], [c], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    exact grid_cell hab.1 hab.2
  · rw [hac.1, hab.1]
    exact (hbc.symm.swap [] [a]).trans (hac.symm.swap [b] [])
  · rw [hbc.1, hab.2]
    exact (hac.symm.swap [] [b]).trans (hbc.symm.swap [a] [])

/-- The cube condition when `a`, `c` braid and `b` commutes with both. -/
theorem cube_fnf {a b c : S} (hab : Far f a b) (hac : Near f a c) (hbc : Far f b c) :
    Cube f a b c := by
  refine ⟨[b], [a, c], [c, a], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    have h₁ : Grid f [a] [b] [b] [a] := grid_cell hab.1 hab.2
    have h₂ : Grid f [c] [b] [b] [c] := grid_cell hbc.2 hbc.1
    exact Grid.vcomp h₁ h₂
  · rw [hac.1, hab.1]
    exact (hab.swap [c] []).trans (hbc.symm.swap [] [a])
  · rw [hbc.1, hab.2]
    exact hac.symm.braid [] []

/-- The cube condition when `b`, `c` braid and `a` commutes with both. -/
theorem cube_ffn {a b c : S} (hab : Far f a b) (hac : Far f a c) (hbc : Near f b c) :
    Cube f a b c := by
  refine ⟨[b, c], [a], [c, b], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    have h₁ : Grid f [a] [b] [b] [a] := grid_cell hab.1 hab.2
    have h₂ : Grid f [a] [c] [c] [a] := grid_cell hac.1 hac.2
    exact Grid.hcomp h₁ h₂
  · rw [hac.1, hab.1]
    exact hbc.symm.braid [] []
  · rw [hbc.1, hab.2]
    exact (hab.symm.swap [c] []).trans (hac.symm.swap [] [b])

/-- The cube condition when `a` braids with `b` and with `c`, and `b`, `c` commute. -/
theorem cube_nnf {a b c : S} (hab : Near f a b) (hac : Near f a c) (hbc : Far f b c) :
    Cube f a b c := by
  refine ⟨[b, a, c], [a, b, c, a], [c, a, b], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    have h₁ : Grid f [a] [b] [b, a] [a, b] := grid_cell hab.1 hab.2
    have h₂ : Grid f [c] [b] [b] [c] := grid_cell hbc.2 hbc.1
    have h₃ : Grid f [c] [a] [a, c] [c, a] := grid_cell hac.2 hac.1
    have h₄ : Grid f [c] [b, a] [b, a, c] [c, a] := Grid.hcomp h₂ h₃
    exact Grid.vcomp h₁ h₄
  · rw [hac.1, hab.1]
    -- c a b a c → c b a b c → b c a b c → b c a c b → b a c a b
    exact (hab.braid [c] [c]).trans ((hbc.symm.swap [] [a, b, c]).trans
      ((hbc.swap [b, c, a] []).trans (hac.symm.braid [b] [b])))
  · rw [hbc.1, hab.2]
    -- c a b c a → c a c b a → a c a b a → a c b a b → a b c a b
    exact (hbc.swap [c, a] [a]).trans ((hac.symm.braid [] [b, a]).trans
      ((hab.braid [a, c] []).trans (hbc.symm.swap [a] [a, b])))

/-- The cube condition when `b` braids with `a` and with `c`, and `a`, `c` commute. -/
theorem cube_nfn {a b c : S} (hab : Near f a b) (hac : Far f a c) (hbc : Near f b c) :
    Cube f a b c := by
  refine ⟨[b, a, c, b], [a, b, c], [c, b, a], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    have h₁ : Grid f [a] [b] [b, a] [a, b] := grid_cell hab.1 hab.2
    have h₂ : Grid f [a] [c] [c] [a] := grid_cell hac.1 hac.2
    have h₃ : Grid f [b] [c] [c, b] [b, c] := grid_cell hbc.1 hbc.2
    have h₄ : Grid f [a, b] [c] [c, b] [a, b, c] := Grid.vcomp h₂ h₃
    exact Grid.hcomp h₁ h₄
  · rw [hac.1, hab.1]
    -- c b a c b → c b c a b → b c b a b → b c a b a → b a c b a
    exact (hac.swap [c, b] [b]).trans ((hbc.symm.braid [] [a, b]).trans
      ((hab.symm.braid [b, c] []).trans (hac.symm.swap [b] [b, a])))
  · rw [hbc.1, hab.2]
    -- c b a b c → c a b a c → a c b a c → a c b c a → a b c b a
    exact (hab.symm.braid [c] [c]).trans ((hac.symm.swap [] [b, a, c]).trans
      ((hac.swap [a, c, b] []).trans (hbc.symm.braid [a] [a])))

/-- The cube condition when `c` braids with `a` and with `b`, and `a`, `b` commute. -/
theorem cube_fnn {a b c : S} (h0 : f c c = []) (hab : Far f a b) (hac : Near f a c)
    (hbc : Near f b c) : Cube f a b c := by
  refine ⟨[b, c, a], [a, c, b], [c, b, a, c], ?_, ?_, ?_⟩
  · rw [hac.2, hbc.2]
    have h₁ : Grid f [a] [b] [b] [a] := grid_cell hab.1 hab.2
    have h₂ : Grid f [a] [c] [c, a] [a, c] := grid_cell hac.1 hac.2
    have h₃ : Grid f [a] [b, c] [b, c, a] [a, c] := Grid.hcomp h₁ h₂
    have h₄ : Grid f [c] [b] [b, c] [c, b] := grid_cell hbc.2 hbc.1
    have h₅ : Grid f [c] [c] [] [] := grid_cell h0 h0
    have h₆ : Grid f [c] [c, a] [a] [] := Grid.hcomp h₅ (Grid.nil_left [a])
    have h₇ : Grid f [b] [a] [a] [b] := grid_cell hab.2 hab.1
    have h₈ : Grid f [c, b] [c, a] [a] [b] := Grid.vcomp h₆ h₇
    have h₉ : Grid f [c] [b, c, a] [b, c, a] [b] := Grid.hcomp h₄ h₈
    exact Grid.vcomp h₃ h₉
  · rw [hac.1, hab.1]
    -- c a b c a → c b a c a → c b c a c → b c b a c
    exact (hab.swap [c] [c, a]).trans ((hac.braid [c, b] []).trans (hbc.symm.braid [] [a, c]))
  · rw [hbc.1, hab.2]
    -- c b a c b → c a b c b → c a c b c → a c a b c → a c b a c
    exact (hab.symm.swap [c] [c, b]).trans ((hbc.braid [c, a] []).trans
      ((hac.symm.braid [] [b, c]).trans (hab.swap [a, c] [c])))

section SimplyLaced

variable [DecidableEq S] (adj : S → S → Prop) [DecidableRel adj]

/-- The complement of the Artin presentation with braid relations between adjacent letters and
commutation between the others. -/
def slCompl (a b : S) : List S :=
  if a = b then [] else if adj a b then [b, a] else [b]

theorem slCompl_self (a : S) : slCompl adj a a = [] := by
  simp [slCompl]

theorem slCompl_length (hsymm : ∀ a b, adj a b → adj b a) (a b : S) :
    (slCompl adj a b).length = (slCompl adj b a).length := by
  unfold slCompl
  by_cases hab : a = b
  · simp [hab]
  · have hba : ¬ b = a := fun h => hab h.symm
    by_cases h : adj a b
    · simp [hab, hba, h, hsymm a b h]
    · have h' : ¬ adj b a := fun h' => h (hsymm b a h')
      simp [hab, hba, h, h']

theorem slCompl_near (hsymm : ∀ a b, adj a b → adj b a) {a b : S} (hab : a ≠ b)
    (h : adj a b) : Near (slCompl adj) a b := by
  have hba : ¬ b = a := fun h => hab h.symm
  constructor
  · simp [slCompl, hab, h]
  · simp [slCompl, hba, hsymm a b h]

theorem slCompl_far (hsymm : ∀ a b, adj a b → adj b a) {a b : S} (hab : a ≠ b)
    (h : ¬ adj a b) : Far (slCompl adj) a b := by
  have hba : ¬ b = a := fun h => hab h.symm
  have h' : ¬ adj b a := fun h' => h (hsymm b a h')
  constructor
  · simp [slCompl, hab, h]
  · simp [slCompl, hba, h']

/-- The cube condition for a simply laced Artin presentation without triangles. -/
theorem slCompl_cube (hsymm : ∀ a b, adj a b → adj b a)
    (htri : ∀ a b c, adj a b → adj b c → adj a c → False) (a b c : S) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : Cube (slCompl adj) a b c := by
  by_cases h₁ : adj a b <;> by_cases h₂ : adj a c <;> by_cases h₃ : adj b c
  · exact absurd h₂ (fun h₂ => htri a b c h₁ h₃ h₂)
  · exact cube_nnf (slCompl_near adj hsymm hab h₁) (slCompl_near adj hsymm hac h₂)
      (slCompl_far adj hsymm hbc h₃)
  · exact cube_nfn (slCompl_near adj hsymm hab h₁) (slCompl_far adj hsymm hac h₂)
      (slCompl_near adj hsymm hbc h₃)
  · exact cube_nff (slCompl_near adj hsymm hab h₁) (slCompl_far adj hsymm hac h₂)
      (slCompl_far adj hsymm hbc h₃)
  · exact cube_fnn (slCompl_self adj c) (slCompl_far adj hsymm hab h₁)
      (slCompl_near adj hsymm hac h₂) (slCompl_near adj hsymm hbc h₃)
  · exact cube_fnf (slCompl_far adj hsymm hab h₁) (slCompl_near adj hsymm hac h₂)
      (slCompl_far adj hsymm hbc h₃)
  · exact cube_ffn (slCompl_far adj hsymm hab h₁) (slCompl_far adj hsymm hac h₂)
      (slCompl_near adj hsymm hbc h₃)
  · exact cube_fff (slCompl_far adj hsymm hab h₁) (slCompl_far adj hsymm hac h₂)
      (slCompl_far adj hsymm hbc h₃)

/-- **Garside's cancellation theorem** for a simply laced Artin presentation without
triangles: if `a :: X ≡ b :: Y` then `X ≡ slCompl adj a b ++ Z` and `Y ≡ slCompl adj b a ++ Z`
for some word `Z`. -/
theorem slCompl_cancel (hsymm : ∀ a b, adj a b → adj b a)
    (htri : ∀ a b c, adj a b → adj b c → adj a c → False) {a b : S} {X Y : List S}
    (h : Equiv (slCompl adj) (a :: X) (b :: Y)) :
    ∃ Z, Equiv (slCompl adj) X (slCompl adj a b ++ Z) ∧
      Equiv (slCompl adj) Y (slCompl adj b a ++ Z) :=
  Complemented.main (slCompl_self adj) (slCompl_length adj hsymm)
    (slCompl_cube adj hsymm htri) h

/-- Left cancellation of a letter in a simply laced Artin presentation without triangles. -/
theorem slCompl_cons_cancel (hsymm : ∀ a b, adj a b → adj b a)
    (htri : ∀ a b c, adj a b → adj b c → adj a c → False) {a : S} {X Y : List S}
    (h : Equiv (slCompl adj) (a :: X) (a :: Y)) : Equiv (slCompl adj) X Y := by
  obtain ⟨Z, hX, hY⟩ := slCompl_cancel adj hsymm htri h
  rw [slCompl_self, List.nil_append] at hX hY
  exact hX.trans hY.symm

/-- Left cancellation in a simply laced Artin presentation without triangles. -/
theorem slCompl_left_cancel (hsymm : ∀ a b, adj a b → adj b a)
    (htri : ∀ a b c, adj a b → adj b c → adj a c → False) (u : List S) {X Y : List S}
    (h : Equiv (slCompl adj) (u ++ X) (u ++ Y)) : Equiv (slCompl adj) X Y := by
  induction u with
  | nil => simpa using h
  | cons a u ih => exact ih (slCompl_cons_cancel adj hsymm htri h)

/-- Reversing the words turns an elementary transformation of a simply laced Artin
presentation into an elementary transformation. -/
theorem slCompl_step_reverse (hsymm : ∀ a b, adj a b → adj b a) {w w' : List S}
    (h : Step (slCompl adj) w w') : Step (slCompl adj) w.reverse w'.reverse := by
  obtain ⟨u, v, a, b⟩ := h
  by_cases hab : a = b
  · subst hab
    have := Step.mk (f := slCompl adj) v.reverse u.reverse a a
    simpa [slCompl_self] using this
  · have hba : ¬ b = a := fun h => hab h.symm
    by_cases hadj : adj a b
    · have hadj' : adj b a := hsymm a b hadj
      have := Step.mk (f := slCompl adj) v.reverse u.reverse a b
      simpa [slCompl, hab, hba, hadj, hadj'] using this
    · have hadj' : ¬ adj b a := fun h' => hadj (hsymm b a h')
      have := Step.mk (f := slCompl adj) v.reverse u.reverse b a
      simpa [slCompl, hab, hba, hadj, hadj'] using this

/-- Reversing the words preserves positive equivalence in a simply laced Artin presentation. -/
theorem slCompl_equiv_reverse (hsymm : ∀ a b, adj a b → adj b a) {w w' : List S}
    (h : Equiv (slCompl adj) w w') : Equiv (slCompl adj) w.reverse w'.reverse := by
  induction h with
  | rel x y h => exact (slCompl_step_reverse adj hsymm h).equiv
  | refl x => exact Equiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right cancellation in a simply laced Artin presentation without triangles. -/
theorem slCompl_right_cancel (hsymm : ∀ a b, adj a b → adj b a)
    (htri : ∀ a b c, adj a b → adj b c → adj a c → False) (u : List S) {X Y : List S}
    (h : Equiv (slCompl adj) (X ++ u) (Y ++ u)) : Equiv (slCompl adj) X Y := by
  have h' := slCompl_equiv_reverse adj hsymm h
  rw [List.reverse_append, List.reverse_append] at h'
  have h'' := slCompl_equiv_reverse adj hsymm (slCompl_left_cancel adj hsymm htri _ h')
  simpa using h''

end SimplyLaced

end Garside
