/-
Removing the self-folded triangles of an ideal triangulation by diagonal exchanges.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency

/-!
# Removing self-folded triangles

A face of an ideal triangulation is self-folded when two of its sides carry the same label, and
its third side is then a loop.  When the loop is a side of a second face, the diagonal exchange
at the loop replaces the two faces by two faces whose sides have distinct labels, and it leaves
the other faces alone.  So, if no loop is a boundary edge, finitely many exchanges give a
triangulation without self-folded faces.

## Main results

* `exists_injective_side`: the triangulation without self-folded faces.
-/

open Surface

namespace GarsideBaxter.DonaldsonThomas

variable {S F E : Type*} [TopologicalSpace S]

/-- No edge is a side at three different places. -/
theorem side_ne_of_pair (T : IdealTriangulation S F E) {p q r : F × Fin 3}
    (h : T.side p.1 p.2 = T.side q.1 q.2) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    T.side r.1 r.2 ≠ T.side p.1 p.2 := fun hr => by
  rcases T.side_le_two p q r h (h.symm.trans hr.symm) with h' | h' | h'
  exacts [hpq h', hrq h'.symm, hrp h'.symm]

/-- **Exchanging the loop of a self-folded face.**  If the sides `k` and `k + 1` of the face `f`
carry the same label and the side `k + 2` is not a boundary edge, then some diagonal exchange
makes the labels of `f` distinct and creates no self-folded face. -/
theorem exists_fewer_selfFolded (T : IdealTriangulation S F E) {f : F} {k : Fin 3}
    (hk : T.side f k = T.side f (k + 1)) (hloop : ¬ T.IsBoundaryEdge (T.side f (k + 2))) :
    ∃ T' : IdealTriangulation S F E,
      {g | ¬ Function.Injective (T'.side g)} ⊂ {g | ¬ Function.Injective (T.side g)} := by
  classical
  obtain ⟨⟨f', l⟩, hl, hne⟩ : ∃ q : F × Fin 3,
      T.side q.1 q.2 = T.side f (k + 2) ∧ q ≠ (f, k + 2) := by
    by_contra h
    push Not at h
    exact hloop ⟨(f, k + 2), rfl, h⟩
  have hkk : ((f, k) : F × Fin 3) ≠ (f, k + 1) := fun h =>
    fin_three_add_one_ne k (Prod.mk.inj h).2.symm
  have hff : f ≠ f' := by
    rintro rfl
    rcases fin_three_cases k l with rfl | rfl | rfl
    · exact side_ne_of_pair T (p := (f, l)) (q := (f, l + 1)) hk hkk
        (r := (f, l + 2)) (fun h => fin_three_add_two_ne l (Prod.mk.inj h).2)
        (fun h => fin_three_add_two_ne_add_one l (Prod.mk.inj h).2) hl.symm
    · exact side_ne_of_pair T (p := (f, k)) (q := (f, k + 1)) hk hkk
        (r := (f, k + 2)) (fun h => fin_three_add_two_ne k (Prod.mk.inj h).2)
        (fun h => fin_three_add_two_ne_add_one k (Prod.mk.inj h).2) (hl.symm.trans hk.symm)
    · exact hne rfl
  -- the label of the folded sides, the loop, and the two other sides of the second face
  have hloopL : ∀ r : F × Fin 3, r ≠ (f, k) → r ≠ (f, k + 1) →
      T.side r.1 r.2 ≠ T.side f k := fun r h₁ h₂ => side_ne_of_pair T (p := (f, k)) hk hkk h₁ h₂
  have hloopE : ∀ r : F × Fin 3, r ≠ (f, k + 2) → r ≠ (f', l) →
      T.side r.1 r.2 ≠ T.side f (k + 2) := fun r h₁ h₂ =>
    side_ne_of_pair T (p := (f, k + 2)) (q := (f', l)) hl.symm
      (fun h => hne h.symm) h₁ h₂
  have hout : ∀ j i, ((f', j) : F × Fin 3) ≠ (f, i) := fun j i h =>
    hff (Prod.mk.inj h).1.symm
  have hin : ∀ j, j ≠ l → ((f', j) : F × Fin 3) ≠ (f', l) := fun j hj h => hj (Prod.mk.inj h).2
  have hEL : T.side f (k + 2) ≠ T.side f k := hloopL (f, k + 2)
    (fun h => fin_three_add_two_ne k (Prod.mk.inj h).2)
    (fun h => fin_three_add_two_ne_add_one k (Prod.mk.inj h).2)
  let T' := T.diagonalExchange hff hl.symm
  have e₁ : T'.side f (k + 2) = T.side f (k + 2) := flipSide_fst _ _ _ _ _ hff
  have e₂ : T'.side f (k + 2 + 1) = T.side f (k + 1) := by
    refine (flipSide_fst_add_one _ _ _ _ _ hff).trans (congrArg (T.side f) ?_)
    fin_cases k <;> rfl
  have e₃ : T'.side f (k + 2 + 2) = T.side f' (l + 1) := flipSide_fst_add_two _ _ _ _ _ hff
  have e₄ : T'.side f' l = T.side f (k + 2) := (flipSide_snd _ _ _ _ _ hff).trans hl
  have e₅ : T'.side f' (l + 1) = T.side f' (l + 2) := flipSide_snd_add_one _ _ _ _ _ hff
  have e₆ : T'.side f' (l + 2) = T.side f k := by
    refine (flipSide_snd_add_two _ _ _ _ _ hff).trans (congrArg (T.side f) ?_)
    rw [fin_three_add_two_add_one]
  have hfst : Function.Injective (T'.side f) := by
    refine injective_of_forall_ne_add_one fun j => ?_
    rcases fin_three_cases (k + 2) j with rfl | rfl | rfl
    · rw [e₁, e₂, ← hk]; exact hEL
    · rw [fin_three_add_one_add_one, e₂, e₃, ← hk]
      exact (hloopL (f', l + 1) (hout _ _) (hout _ _)).symm
    · rw [fin_three_add_two_add_one, e₁, e₃]
      exact hloopE (f', l + 1) (hout _ _) (hin _ (fin_three_add_one_ne l))
  have hsnd : Function.Injective (T'.side f') := by
    refine injective_of_forall_ne_add_one fun j => ?_
    rcases fin_three_cases l j with rfl | rfl | rfl
    · rw [e₄, e₅]
      exact (hloopE (f', _ + 2) (hout _ _) (hin _ (fin_three_add_two_ne _))).symm
    · rw [fin_three_add_one_add_one, e₅, e₆]
      exact hloopL (f', l + 2) (hout _ _) (hout _ _)
    · rw [fin_three_add_two_add_one, e₄, e₆]; exact hEL.symm
  refine ⟨T', ?_, fun h => ?_⟩
  · intro g hg
    have h₁ : g ≠ f := fun h => hg (h ▸ hfst)
    have h₂ : g ≠ f' := fun h => hg (h ▸ hsnd)
    have hsame : T'.side g = T.side g := funext fun j => flipSide_of_ne _ _ _ _ _ h₁ h₂ j
    rw [Set.mem_ofPred_eq, hsame] at hg
    exact hg
  · exact h (fun hinj => fin_three_add_one_ne k (hinj hk).symm) hfst

/-- **A triangulation without self-folded faces.**  If no triangulation of `S` with the faces `F`
and the edges `E` has a self-folded face whose loop is a boundary edge, and there is one such
triangulation, then there is one whose faces all have three different edges. -/
theorem exists_injective_side (T : IdealTriangulation S F E)
    (hloop : ∀ (T' : IdealTriangulation S F E) (f : F) (k : Fin 3),
      T'.side f k = T'.side f (k + 1) → ¬ T'.IsBoundaryEdge (T'.side f (k + 2))) :
    ∃ T' : IdealTriangulation S F E, ∀ f, Function.Injective (T'.side f) := by
  have := T.finite_faces
  suffices ∀ (N : Set F) (T' : IdealTriangulation S F E),
      {g | ¬ Function.Injective (T'.side g)} = N →
      ∃ T'' : IdealTriangulation S F E, ∀ f, Function.Injective (T''.side f) from this _ T rfl
  intro N
  induction N using WellFoundedLT.induction with
  | _ N ih =>
    intro T' hT'
    by_cases h : ∀ f, Function.Injective (T'.side f)
    · exact ⟨T', h⟩
    · push Not at h
      obtain ⟨f, hf⟩ := h
      obtain ⟨k, hk⟩ : ∃ k, T'.side f k = T'.side f (k + 1) := by
        by_contra! h
        exact hf (injective_of_forall_ne_add_one h)
      obtain ⟨T'', hlt⟩ := exists_fewer_selfFolded T' hk (hloop T' f k hk)
      exact ih _ (hT' ▸ hlt) T'' rfl

end GarsideBaxter.DonaldsonThomas
