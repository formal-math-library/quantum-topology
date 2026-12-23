/-
Tensor functors on framed q-tangles are determined by the elementary q-tangles.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Unpad
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow
import Canon.Lemmas.Kontsevich.Bracketed.FallingPictures
import Canon.Lemmas.FurtherNotions.QTangleFunctor.Basic

/-!
# Tensor functors are determined by the elementary q-tangles

Every framed q-tangle has a diagram, whose levels stand one above another, and each level is a
crossing, a maximum, a minimum or a move of brackets beside vertical strands.  So a tensor functor
is determined by its values on these elementary q-tangles.

## Main results

* `FurtherNotions.exists_qTangle`: every diagram is a diagram of a framed q-tangle.
* `FurtherNotions.IsTensorFunctor.eq_of_hasElementaryValues`: there is at most one tensor functor with
  the printed values.
-/

open FiniteTypeFoundations FiniteTypeFoundations.QTangleDecomposition Jacobi Supplements
open StrandChord TangleB
open Kontsevich (Level)

noncomputable section

namespace FurtherNotions

variable {K : Type*} [Field K] {X Y Z : Type} {a c a₁ c₁ a₂ c₂ : ℕ}

/-- A framed tangle becomes a q-tangle with the brackets of any of its diagrams. -/
theorem exists_isDiagram_of_presents {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {T : FramedTangleB a c} (h : D.Presents e T) :
    ∃ L : FramedParenthesizedTangleB a c, L.toFramedTangleB = T ∧ IsDiagram D e L := by
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  have hlen {w : NonAssocWord Bool} {l : List Bool} (h : boundarySigns w = l) :
      l.length = (Level.unsigned w).length := by
    rw [← h, boundarySigns, List.length_map, length_signList]
  obtain ⟨ht, ht'⟩ := hf _ _ (hlen h.boundarySigns_eq.1)
  obtain ⟨hb, hb'⟩ := hf _ _ (hlen h.boundarySigns_eq.2)
  exact ⟨⟨T, _, _, ht', hb'⟩, rfl, h, ht.symm, hb.symm⟩

/-- Every diagram is a diagram of a framed q-tangle. -/
theorem exists_qTangle (D : QTangleDecomposition X) :
    ∃ (a c : ℕ) (e : X ≃ Fin a ⊕ Fin c) (L : FramedParenthesizedTangleB a c), IsDiagram D e L := by
  obtain ⟨a, c, T, hb, hv, ⟨hbot, htop⟩, hM⟩ := exists_isMorseWord_of_isPath _ D.isPath_slabWord
  obtain ⟨P, hl, ht, -, hP⟩ := D.exists_presents_of_isClassOf (.refl _) rfl rfl rfl
    (FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T hb hv hM D.isPath_slabWord hbot)
  obtain ⟨π, hπ, hw⟩ := P.exists_equiv_of_levels_eq D hl ht
  have h := hP.renamed π.symm
  obtain ⟨L, -, hL⟩ := exists_isDiagram_of_presents
    (h.congr_diagram hl ht (funext fun y => hπ.closed y) (funext hw))
  exact ⟨a, c, _, L, hL⟩

/-! ### Agreement on the diagrams with given levels -/

variable [Algebra ℚ K] {F G : QTangleFunction K}

variable (F G) in
/-- Two functions agree on the q-tangles whose diagrams have the levels `ls` and the top word
`t`. -/
def Agree (ls : List Level) (t : NonAssocWord Bool) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c}
    {L : FramedParenthesizedTangleB a c} {D : QTangleDecomposition X},
    IsDiagram D e L → D.levels = ls → D.top = t → F e L = G e L

/-- Agreement on one q-tangle suffices. -/
theorem agree_of_isDiagram (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G) [Fintype X]
    [DecidableEq X] {e : X ≃ Fin a ⊕ Fin c} {L : FramedParenthesizedTangleB a c}
    {D : QTangleDecomposition X} (hD : IsDiagram D e L) (h : F e L = G e L) :
    Agree @F @G D.levels D.top := by
  intro X' _ _ a' c' e' L' D' hD' hl ht
  obtain ⟨n, D₀, hl₀, ht₀, hb₀⟩ := exists_of_levels D.top D.top [] rfl
  obtain ⟨a₀, c₀, e₀, L₀, hD₀⟩ := exists_qTangle D₀
  have hb : D'.bottom = D.bottom := by
    have h := D'.joins
    rw [hl, ht, ← D.joins] at h
    simpa using h
  obtain ⟨p, hp⟩ := exists_isLinkedStack (D := D') (A := D₀) (B := D) (by rw [hl, hl₀]; rfl)
    (ht.trans ht₀.symm) hb₀ hb
  have hF' := hF.comp hD' hD₀ hD hp
  rw [hF.id hD₀ hl₀, h, ← hG.id hD₀ hl₀] at hF'
  exact hF'.eq (hG.comp hD' hD₀ hD hp)

/-- Agreement on levels, one after the other. -/
theorem Agree.cons (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G) {l : Level} {ls : List Level}
    (h₁ : Agree @F @G [l] l.top) (h₂ : Agree @F @G ls l.bottom) {t : NonAssocWord Bool} :
    Agree @F @G (l :: ls) t := by
  intro X _ _ a c e L D hD hl ht
  have hj := D.joins
  rw [hl, List.map_cons, List.map_cons, List.cons_append, List.cons.injEq] at hj
  obtain ⟨n₁, D₁, hl₁, ht₁, hb₁⟩ := exists_of_levels l.top l.bottom [l] rfl
  obtain ⟨n₂, D₂, hl₂, ht₂, hb₂⟩ := exists_of_levels l.bottom D.bottom ls hj.2
  obtain ⟨a₁, c₁, e₁, L₁, hD₁⟩ := exists_qTangle D₁
  obtain ⟨a₂, c₂, e₂, L₂, hD₂⟩ := exists_qTangle D₂
  obtain ⟨p, hp⟩ := exists_isLinkedStack (D := D) (A := D₁) (B := D₂) (by rw [hl, hl₁, hl₂]; rfl)
    (hj.1.symm.trans ht₁.symm) (hb₁.trans ht₂.symm) hb₂.symm
  have hF' := hF.comp hD hD₁ hD₂ hp
  rw [h₁ hD₁ hl₁ ht₁, h₂ hD₂ hl₂ ht₂] at hF'
  exact hF'.eq (hG.comp hD hD₁ hD₂ hp)

/-- Agreement on a level beside vertical strands. -/
theorem Agree.beside (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G) {l : Level}
    (h : Agree @F @G [l] l.top) (w : NonAssocWord Bool) :
    Agree @F @G [l.onRight w] (l.onRight w).top ∧ Agree @F @G [l.onLeft w] (l.onLeft w).top := by
  obtain ⟨n₁, D₁, hl₁, ht₁, hb₁⟩ := exists_of_levels l.top l.bottom [l] rfl
  obtain ⟨n₂, D₂, hl₂, ht₂, hb₂⟩ := exists_of_levels w w [] rfl
  obtain ⟨a₁, c₁, e₁, L₁, hD₁⟩ := exists_qTangle D₁
  obtain ⟨a₂, c₂, e₂, L₂, hD₂⟩ := exists_qTangle D₂
  constructor
  · obtain ⟨D, hp⟩ := exists_isBeside D₁ D₂
    obtain ⟨a, c, e, L, hD⟩ := exists_qTangle D
    have hF' := hF.tensor hD hD₁ hD₂ hp
    rw [h hD₁ hl₁ ht₁, hF.id hD₂ hl₂, ← hG.id hD₂ hl₂] at hF'
    have hL := hF'.eq (hG.tensor hD hD₁ hD₂ hp)
    have key : Agree @F @G D.levels D.top := agree_of_isDiagram hF hG hD hL
    rwa [hp.levels, hp.top, besideLevels, hl₁, hl₂, ht₁, ht₂, ← (l.onRight_spec w).1] at key
  · obtain ⟨D, hp⟩ := exists_isBeside D₂ D₁
    obtain ⟨a, c, e, L, hD⟩ := exists_qTangle D
    have hF' := hF.tensor hD hD₂ hD₁ hp
    rw [h hD₁ hl₁ ht₁, hF.id hD₂ hl₂, ← hG.id hD₂ hl₂] at hF'
    have hL := hF'.eq (hG.tensor hD hD₂ hD₁ hp)
    have key : Agree @F @G D.levels D.top := agree_of_isDiagram hF hG hD hL
    rwa [hp.levels, hp.top, besideLevels, hl₁, hl₂, ht₁, ht₂, hb₂, ← (l.onLeft_spec w).1] at key

/-- If two functions agree on a kind of levels without vertical strands beside the piece, they agree
on all levels of this kind. -/
theorem agree_of_marked (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G)
    {s : Level.Marked → Level.Shape} (hs : ∀ f m, (s m).mapMark f = s (f m))
    (h0 : ∀ l : Level, l.shape = s ⟨.of (), 0, Nat.one_pos⟩ → Agree @F @G [l] l.top) :
    ∀ (m : Level.Marked) (l : Level), l.shape = s m → Agree @F @G [l] l.top := by
  rintro ⟨t, i, hi⟩
  induction t generalizing i with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact h0
  | ih2 a b ha hb =>
    intro l hl
    by_cases h : i < a.length
    · have e : (s ⟨a, i, h⟩).padRight b = _ := hs _ _
      obtain ⟨l', w, hl', rfl⟩ := Level.exists_eq_onRight (hl.trans e.symm)
      exact (Agree.beside hF hG (ha i h l' hl') w).1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      have hj : j < b.length := Nat.lt_of_add_lt_add_left hi
      have e : (s ⟨b, j, hj⟩).padLeft a = _ := hs _ _
      obtain ⟨l', w, hl', rfl⟩ := Level.exists_eq_onLeft (hl.trans e.symm)
      exact (Agree.beside hF hG (hb j hj l' hl') w).2

/-- Agreement on a level, from the tangle that it draws. -/
theorem agree_of_isMorseWord (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G) {l : Level}
    {T : FramedTangleB a c} {W : List (Autonomous.WordCat.Slab RibbonCat.sig)} {w : List Bool}
    (hT : T.IsBlackboard) (hW : T.toTangleB.IsMorseWord W) (hl : (levelSlab l).toList = W)
    (hw : T.toTangleB.topWord = w) (ht : (Level.signList l.top).map not = w)
    (h : ∀ L : FramedParenthesizedTangleB a c, L.toFramedTangleB = T →
      Level.unsigned L.topParen = l.shape.above → Level.unsigned L.botParen = l.shape.below →
        F (.refl _) L = G (.refl _) L) : Agree @F @G [l] l.top := by
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels (ls := [l]) (t := l.top) (b := l.bottom) rfl
    (by simpa [hl] using hW) (ht.trans hw.symm)
  obtain ⟨D, hD, ht', hb, hdr⟩ := hC.exists_draws (.refl _)
  obtain ⟨L, hL, hDL⟩ :=
    exists_isDiagram_of_presents (BracketedIntegral.presents_of_isBlackboard hT hdr)
  have key : Agree @F @G D.levels D.top := agree_of_isDiagram hF hG hDL
    (h L hL (hDL.top.symm.trans (ht' ▸ l.unsigned_top))
      (hDL.bottom.symm.trans (hb ▸ l.unsigned_bottom)))
  rwa [hD, ht'] at key

variable {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

/-- Two tensor functors with the printed values agree on every level. -/
theorem agree_level (hF : IsTensorFunctor @F) (hG : IsTensorFunctor @G)
    (hF' : HasElementaryValues φ @F) (hG' : HasElementaryValues φ @G) (l : Level) :
    Agree @F @G [l] l.top := by
  cases h : l.shape with
  | crossing pos t i =>
    refine agree_of_marked hF hG (s := fun m => .inl (pos, m)) (fun _ _ => rfl)
      (fun l h => ?_) _ l h
    obtain ⟨x, y, ht, hb⟩ : ∃ x y, (Level.signList l.top).map not = [x, y] ∧
        (Level.signList l.bottom).map not = [y, x] := by
      have ho := l.oriented
      rw [h] at ho
      generalize Level.signList l.top = t, Level.signList l.bottom = b at ho ⊢
      rcases t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨_, _⟩⟩⟩ <;>
        rcases b with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨_, _⟩⟩⟩ <;> cases pos <;>
          simp [Level.Shape.row, Diagram.Sliced.orientedRow] at ho <;>
            exact ⟨_, _, rfl, by simp [ho]⟩
    exact agree_of_isMorseWord hF hG (T := .crossing pos (!y) (!x))
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (isMorseWord_crossing pos y x)
      (by simp [levelSlab, h, ht, hb]) (crossing_topWord _ _ _) (by simp [ht]) fun L hL _ _ =>
        (hF'.crossing (.refl _) hL).trans (hG'.crossing (.refl _) hL).symm
  | cap t i =>
    refine agree_of_marked hF hG (s := fun m => .inr (.inl m)) (fun _ _ => rfl)
      (fun l h => ?_) _ l h
    obtain ⟨x, ht, hb⟩ : ∃ x, (Level.signList l.top).map not = [] ∧
        (Level.signList l.bottom).map not = [!x, x] := by
      have ho := l.oriented
      rw [h] at ho
      generalize Level.signList l.top = t, Level.signList l.bottom = b at ho ⊢
      rcases t with _ | ⟨x₀, _⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨_, _⟩⟩⟩ <;>
        simp [Level.Shape.row, Diagram.Sliced.orientedRow] at ho
      exact ⟨y₀, rfl, by cases y₀ <;> cases y₁ <;> simp_all⟩
    exact agree_of_isMorseWord hF hG (T := .cap x) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      (isMorseWord_cap x) (by simp [levelSlab, h, ht, hb]) (cap_topWord x) ht fun L hL _ _ =>
        (hF'.cap (.refl _) hL).trans (hG'.cap (.refl _) hL).symm
  | cup t i =>
    refine agree_of_marked hF hG (s := fun m => .inr (.inr (.inl m))) (fun _ _ => rfl)
      (fun l h => ?_) _ l h
    obtain ⟨x, ht, hb⟩ : ∃ x, (Level.signList l.top).map not = [x, !x] ∧
        (Level.signList l.bottom).map not = [] := by
      have ho := l.oriented
      rw [h] at ho
      generalize Level.signList l.top = t, Level.signList l.bottom = b at ho ⊢
      rcases b with _ | ⟨y₀, _⟩ <;> rcases t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨_, _⟩⟩⟩ <;>
        simp [Level.Shape.row, Diagram.Sliced.orientedRow] at ho
      exact ⟨x₁, by cases x₀ <;> cases x₁ <;> simp_all, rfl⟩
    exact agree_of_isMorseWord hF hG (T := .cup x) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      (isMorseWord_cup x) (by simp [levelSlab, h, ht, hb]) (cup_topWord x) ht fun L hL _ _ =>
        (hF'.cup (.refl _) hL).trans (hG'.cup (.refl _) hL).symm
  | move rev t i A B C =>
    refine agree_of_marked hF hG (s := fun m => .inr (.inr (.inr (rev, m, A, B, C))))
      (fun _ _ => rfl) (fun l h => ?_) _ l h
    refine agree_of_isMorseWord hF hG (FramedTangleB.strands_isBlackboard _)
      (isMorseWord_strands _) (by simp [levelSlab, h]) (strands_topWord _) rfl fun L hL ht hb => ?_
    rw [h] at ht hb
    have h' : Level.unsigned (if rev then L.botParen else L.topParen) =
          Level.Shape.rightWord A B C ∧
        Level.unsigned (if rev then L.topParen else L.botParen) = Level.Shape.leftWord A B C := by
      cases rev
      exacts [⟨ht, hb⟩, ⟨hb, ht⟩]
    exact (hF'.move (.refl _) hL rev h'.1 h'.2).trans (hG'.move (.refl _) hL rev h'.1 h'.2).symm

/-- **A tensor functor is determined by its values on the elementary q-tangles.** -/
theorem IsTensorFunctor.eq_of_hasElementaryValues (hF : IsTensorFunctor @F)
    (hG : IsTensorFunctor @G) (hF' : HasElementaryValues φ @F) (hG' : HasElementaryValues φ @G)
    [Fintype X] [DecidableEq X] (e : X ≃ Fin a ⊕ Fin c) (L : FramedParenthesizedTangleB a c) :
    F e L = G e L := by
  have key (ls : List Level) : ∀ t, Agree @F @G ls t := by
    induction ls with
    | nil => exact fun t _ _ _ _ _ _ _ _ hD hl _ => (hF.id hD hl).trans (hG.id hD hl).symm
    | cons l ls ih => exact fun t => Agree.cons hF hG (agree_level hF hG hF' hG' l) (ih _)
  obtain ⟨D, hD⟩ := exists_diagram e L
  exact key _ _ hD rfl rfl

end FurtherNotions

end
