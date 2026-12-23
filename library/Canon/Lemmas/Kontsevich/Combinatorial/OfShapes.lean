/-
A decomposed parenthesised diagram from its pictures and its directions.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Lemmas.NonAssocWord

/-!
# Diagrams from pictures and directions

Bracketings and lists of signs of the same length make words of signs, so a list of pictures with
consistent brackets and directions along its cuts is the list of pictures of a decomposed
parenthesised diagram.

* `Kontsevich.ParenthesizedDiagram.exists_of_shapes`
-/

namespace Kontsevich

namespace Level

/-- The bracketing of a product of signed words. -/
theorem unsigned_mul (u v : NonAssocWord Bool) : unsigned (u * v) = unsigned u * unsigned v := by
  cases u <;> cases v <;> rfl

/-- The signs of a product of signed words. -/
theorem signList_mul (u v : NonAssocWord Bool) : signList (u * v) = signList u ++ signList v :=
  NonAssocWord.toList_toFreeMonoid_mul u v

/-- A bracketing and a list of signs, one for each point, make a word of signs. -/
theorem exists_signed (t : FreeMagma Unit) (l : List Bool) (h : l.length = t.length) :
    ∃ w : NonAssocWord Bool, unsigned w = (t : WithOne (FreeMagma Unit)) ∧ signList w = l := by
  induction t generalizing l with
  | ih1 a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (h.trans rfl)
    exact ⟨NonAssocWord.of x, rfl, rfl⟩
  | ih2 x y hx hy =>
    have hl : l.length = x.length + y.length := h
    obtain ⟨u, hu, hu'⟩ := hx (l.take x.length) (by rw [List.length_take]; omega)
    obtain ⟨v, hv, hv'⟩ := hy (l.drop x.length) (by rw [List.length_drop]; omega)
    exact ⟨u * v, by rw [unsigned_mul, hu, hv]; rfl,
      by rw [signList_mul, hu', hv', List.take_append_drop]⟩

/-- The word of the empty bracketing and of a list of signs is empty, otherwise it is a chosen
one with this bracketing and these signs. -/
theorem exists_signing : ∃ f : NonAssocWord Unit → List Bool → NonAssocWord Bool,
    (∀ w l, l.length = w.length → unsigned (f w l) = w ∧ signList (f w l) = l) ∧
      ∀ l, f 1 l = 1 := by
  classical
  refine ⟨fun w l => if h : w ≠ 1 ∧ ∃ u, unsigned u = w ∧ signList u = l then h.2.choose else 1,
    fun w l hl => ?_, fun l => dif_neg fun h => h.1 rfl⟩
  dsimp only
  revert hl
  refine WithOne.cases_on w ?_ fun t => ?_
  · intro hl
    obtain rfl : l = [] := List.length_eq_zero_iff.1 hl
    rw [dif_neg fun h => h.1 rfl]
    exact ⟨rfl, rfl⟩
  · intro hl
    have h : ((t : WithOne (FreeMagma Unit)) : NonAssocWord Unit) ≠ 1 ∧
        ∃ u, unsigned u = (t : WithOne (FreeMagma Unit)) ∧ signList u = l :=
      ⟨WithOne.coe_ne_one, exists_signed t l hl⟩
    rw [dif_pos h]
    exact h.2.choose_spec

end Level

namespace ParenthesizedDiagram

/-- **A diagram from pictures and directions.** Pictures with consistent brackets, consistent
directions along their cuts and walks that exhaust the points, each from its first downward point, are those of a decomposed
parenthesised diagram. -/
theorem exists_of_shapes {k : ℕ} (levels : List Level.Shape) (dirs : List (List Bool))
    (walk : Fin k → List (ℕ × ℕ))
    (hb : levels.map Level.Shape.above ++ [1] = 1 :: levels.map Level.Shape.below)
    (ho : Diagram.Sliced.IsOrientation (levels.map Level.Shape.row) dirs)
    (hlast : dirs.getD levels.length [] = [])
    (hw : ∀ c, ∃ g : ℕ × Bool × ℕ, Diagram.Sliced.along dirs g = true ∧
      (Diagram.Sliced.orbit (levels.map Level.Shape.row) g).map Level.cutPoint = walk c)
    (hc : (List.ofFn walk).flatten.Perm (Level.cutPoints dirs levels.length))
    (hne : ∀ c, walk c ≠ []) (hst : ∀ c, Level.StartsFirst dirs (walk c)) :
    ∃ D : ParenthesizedDiagram k, D.levels = levels ∧ D.dirs = dirs ∧ D.walk = walk := by
  obtain ⟨f, hf, hf1⟩ := Level.exists_signing
  have key : ∀ (ls : List Level.Shape) (ds : List (List Bool)),
      Diagram.Sliced.IsOrientation (ls.map Level.Shape.row) ds → ds.getD ls.length [] = [] →
      (ls.map Level.Shape.above ++ [1]).tail = ls.map Level.Shape.below →
      ∃ S : List Level, Level.shapes S = ls ∧ Level.dirsOf S = ds ∧
        S.map Level.bottom = (S.map Level.top ++ [1]).tail ∧
        (S.map Level.top ++ [1]).head (by simp) =
          f ((ls.map Level.Shape.above ++ [1]).head (by simp)) (ds.headD []) := by
    intro ls
    induction ls with
    | nil =>
      intro ds ho' hl' _
      rcases ds with _ | ⟨d, _ | ⟨_, _⟩⟩ <;>
        simp [Diagram.Sliced.IsOrientation] at ho'
      obtain rfl : d = [] := by simpa using hl'
      exact ⟨[], rfl, rfl, rfl, (hf1 _).symm⟩
    | cons l r ih =>
      intro ds ho' hl' hb'
      rcases ds with _ | ⟨t, _ | ⟨b, ds⟩⟩
      · simp [Diagram.Sliced.IsOrientation] at ho'
      · simp [Diagram.Sliced.IsOrientation] at ho'
      obtain ⟨hr, ho''⟩ := ho'
      obtain ⟨ht, hb₁, -⟩ := Level.Shape.dirs_of_orientedRow hr
      have hb'' : (r.map Level.Shape.above ++ [1]).tail = r.map Level.Shape.below ∧
          (r.map Level.Shape.above ++ [1]).head (by simp) = l.below := by
        cases r with
        | nil => exact ⟨rfl, by simpa using hb'⟩
        | cons m r => simp at hb' ⊢; exact ⟨hb'.2, hb'.1⟩
      obtain ⟨S, hS, hD, hJ, hH⟩ := ih (b :: ds) ho'' (by simpa using hl') hb''.1
      rw [hb''.2, List.headD_cons] at hH
      refine ⟨⟨l, f l.above t, f l.below b, (hf _ _ ht).1, (hf _ _ hb₁).1, ?_⟩ :: S,
        congrArg (l :: ·) hS, ?_, ?_, rfl⟩
      · rw [(hf _ _ ht).2, (hf _ _ hb₁).2]
        exact hr
      · show Level.signList (f l.above t) :: Level.dirsOf S = t :: b :: ds
        rw [(hf _ _ ht).2, hD]
      · show f l.below b :: S.map Level.bottom = S.map Level.top ++ [1]
        rw [← hH, hJ, List.cons_head_tail]
  obtain ⟨S, hS, hD, hJ, hH⟩ := key levels dirs ho hlast (by rw [hb]; rfl)
  have hhead : (levels.map Level.Shape.above ++ [1]).head (by simp) = 1 := by simp [hb]
  rw [hhead, hf1] at hH
  refine ⟨⟨S, walk, ?_, ?_, ?_, hne, hD.symm ▸ hst⟩, hS, hD, rfl⟩
  · show S.map Level.top ++ [1] = 1 :: S.map Level.bottom
    rw [hJ]
    conv_lhs => rw [← List.cons_head_tail (l := S.map Level.top ++ [1]) (by simp), hH]
  · rw [hS, hD]
    exact hw
  · rw [hS, hD]
    exact hc

end ParenthesizedDiagram

end Kontsevich
