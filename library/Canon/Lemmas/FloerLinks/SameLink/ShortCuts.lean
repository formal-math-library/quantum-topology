/-
Short cuts with given marks.
-/
import Canon.Lemmas.FloerLinks.SameLink.Short

/-!
# Short cuts with given marks

One mark before and one after every crossing on each of its two segments give short cuts, and
the pieces of the crossings then run between the marks.

## Main results

* `FloerLinks.SameLink.exists_isShort`: the cuts.
* `FloerLinks.SameLink.IsCuts.overPiece_of_eq`, `underPiece_of_eq`: the crossing pieces.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}

/-- **Short cuts.**  Marks around every crossing give short cuts. -/
theorem exists_isShort (D : DrawnDiagram) {a b a' b' : Fin D.numCrossings → ℝ}
    (ho : ∀ c, 0 < a c ∧ a c < overParam D c ∧ overParam D c < b c ∧ b c < 1)
    (hu : ∀ c, 0 < a' c ∧ a' c < underParam D c ∧ underParam D c < b' c ∧ b' c < 1) :
    ∃ S, IsShort D S ∧
      ∀ c, S (D.overEdge c) = {0, a c, b c, 1} ∧ S (D.underEdge c) = {0, a' c, b' c, 1} := by
  classical
  let A : Fin D.numEdges → Finset ℝ := fun e => {0, 1} ∪ Finset.univ.biUnion fun c =>
    (if D.overEdge c = e then {a c, b c} else ∅) ∪ if D.underEdge c = e then {a' c, b' c} else ∅
  have hmem : ∀ e y, y ∈ A e ↔ (y = 0 ∨ y = 1) ∨ ∃ c,
      (D.overEdge c = e ∧ (y = a c ∨ y = b c)) ∨ (D.underEdge c = e ∧ (y = a' c ∨ y = b' c)) := by
    intro e y
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine or_congr_right (exists_congr fun c => or_congr ?_ ?_) <;> split_ifs with h <;> simp [h]
  have hov : ∀ c, A (D.overEdge c) = {0, a c, b c, 1} := fun c => by
    ext y
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨d, ⟨e, h⟩ | ⟨e, -⟩⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · obtain rfl := Sum.inl_injective (D.crossing_injective (a₁ := .inl d) (a₂ := .inl c) e)
        exact Or.inr (h.imp_right Or.inl)
      · exact absurd (D.crossing_injective (a₁ := .inr d) (a₂ := .inl c) e) (by simp)
    · rintro (h | h | h | h)
      exacts [Or.inl (Or.inl h), Or.inr ⟨c, Or.inl ⟨rfl, Or.inl h⟩⟩,
        Or.inr ⟨c, Or.inl ⟨rfl, Or.inr h⟩⟩, Or.inl (Or.inr h)]
  have hun : ∀ c, A (D.underEdge c) = {0, a' c, b' c, 1} := fun c => by
    ext y
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨d, ⟨e, -⟩ | ⟨e, h⟩⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (D.crossing_injective (a₁ := .inl d) (a₂ := .inr c) e) (by simp)
      · obtain rfl := Sum.inr_injective (D.crossing_injective (a₁ := .inr d) (a₂ := .inr c) e)
        exact Or.inr (h.imp_right Or.inl)
    · rintro (h | h | h | h)
      exacts [Or.inl (Or.inl h), Or.inr ⟨c, Or.inr ⟨rfl, Or.inl h⟩⟩,
        Or.inr ⟨c, Or.inr ⟨rfl, Or.inr h⟩⟩, Or.inl (Or.inr h)]
  have hplain : ∀ e, D.IsPlain e → A e = {0, 1} := fun e he => by
    ext y
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
    rintro ⟨c, ⟨e', -⟩ | ⟨e', -⟩⟩
    exacts [(he c).1 e', (he c).2 e']
  refine ⟨A, ⟨⟨fun e => (hmem _ _).2 (Or.inl (Or.inl rfl)),
    fun e => (hmem _ _).2 (Or.inl (Or.inr rfl)), fun e y hy => ?_, fun c => ?_, fun c => ?_⟩,
    hplain, fun c => ⟨a c, b c, (ho c).1, (ho c).2.1, (ho c).2.2.1, (ho c).2.2.2, hov c⟩,
    fun c => ⟨a' c, b' c, (hu c).1, (hu c).2.1, (hu c).2.2.1, (hu c).2.2.2, hun c⟩⟩,
    fun c => ⟨hov c, hun c⟩⟩
  · rcases (hmem _ _).1 hy with (rfl | rfl) | ⟨c, ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩⟩
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
    all_goals
      obtain ⟨_, _, _, _⟩ := ho c
      obtain ⟨_, _, _, _⟩ := hu c
      constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := overParam_mem (D := D) c
    rw [hov]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h₁.ne' fun h => h.elim (ho c).2.1.ne' fun h =>
      h.elim (ho c).2.2.1.ne h₂.ne
  · obtain ⟨h₁, h₂⟩ := underParam_mem (D := D) c
    rw [hun]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim h₁.ne' fun h => h.elim (hu c).2.1.ne' fun h =>
      h.elim (hu c).2.2.1.ne h₂.ne

/-- A piece around a parameter with cuts nowhere between two marks runs between them. -/
theorem IsCuts.ends_of_eq (hS : IsCuts D S) {q : Fin (cutPieces D S).card} {s a b : ℝ}
    (hs : s ∈ Ioo (start q) (stop q)) (h0a : 0 ≤ a) (has : a < s) (hsb : s < b) (hb1 : b ≤ 1)
    (h : S (parent q) = {0, a, b, 1}) : start q = a ∧ stop q = b := by
  obtain ⟨hm, h0, h1, hm', -, h1', hb⟩ := hS.piece_spec q
  rw [h] at hm hm'
  have ha : a ∈ S (parent q) := by simp [h]
  have hb' : b ∈ S (parent q) := by simp [h]
  have k₁ := (hb a ha).resolve_right (by linarith [hs.2])
  have k₂ := (hb b hb').resolve_left (by linarith [hs.1])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm'
  constructor
  · rcases hm with e | e | e | e <;> linarith [hs.1]
  · rcases hm' with e | e | e | e <;> linarith [hs.2]

/-- The over piece between two marks. -/
theorem IsCuts.overPiece_of_eq (hS : IsCuts D S) {c : Fin D.numCrossings} {a b : ℝ} (h0 : 0 ≤ a)
    (ha : a < overParam D c) (hb : overParam D c < b) (h1 : b ≤ 1)
    (h : S (D.overEdge c) = {0, a, b, 1}) :
    start (hS.overPiece c) = a ∧ stop (hS.overPiece c) = b :=
  hS.ends_of_eq (hS.overParam_mem_Ioo c) h0 ha hb h1 ((hS.parent_overPiece c).symm ▸ h)

/-- The under piece between two marks. -/
theorem IsCuts.underPiece_of_eq (hS : IsCuts D S) {c : Fin D.numCrossings} {a b : ℝ} (h0 : 0 ≤ a)
    (ha : a < underParam D c) (hb : underParam D c < b) (h1 : b ≤ 1)
    (h : S (D.underEdge c) = {0, a, b, 1}) :
    start (hS.underPiece c) = a ∧ stop (hS.underPiece c) = b :=
  hS.ends_of_eq (hS.underParam_mem_Ioo c) h0 ha hb h1 ((hS.parent_underPiece c).symm ▸ h)

end FloerLinks.SameLink
