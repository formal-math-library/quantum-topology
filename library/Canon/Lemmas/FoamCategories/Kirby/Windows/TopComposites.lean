/-
Composites of moves of one stage, and the diagrams they are told apart by.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PaddedMiddle
import Canon.Lemmas.FoamCategories.Kirby.Windows.Config
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageTop

/-!
# Composites of moves of one stage

Two canonical classes of one stage compose to the canonical class if their outer diagrams differ,
so identities between composites of moves are exact.  The diagram of a level with a turnback at
one point is a cap and a cup on straight strands, and their places show in it.

## Main results

* `FoamCat.IsTopMove.comp_of_diagram_ne`, `FoamCat.IsTopMove.comm`: composites of moves.
* `FoamCat.IsLevel.exists_turnback`: the word of a level with one turnback.
* `FoamCat.HasSmoothing.arcs_cap_cup`, `FoamCat.capAt_comp_cupAt_inj`: the places show in the
  diagram.
* `FoamCat.IsLevel.diagram_ne_of_turnback`: the diagrams differ.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram skipTwo)
open PlanarPiece (cap cup)

variable {k : Type} [CommRing k]

namespace IsTopMove

variable {n b pos pos' : ℕ} {S S' T T' : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {f₁ : towerArrow k n S' hS' ⟶ towerArrow k n T hT}

/-- **Moves of one stage compose to a move** if the outer diagrams differ. -/
theorem comp_of_diagram_ne [Nontrivial k] (hf : IsTopMove pos f) (hf₁ : IsTopMove pos f₁)
    {m c : ℕ} {h q q' q'' : ℤ} {w w' w'' : List PlanarPiece} {pre post : List TowerStage}
    {D D' D'' : Diagram m c} (hl : pre.length = pos) (hm : towerAfter n pre = m)
    (eS : S = pre ++ ([(h, q, w)] ++ post)) (eS' : S' = pre ++ ([(h, q', w')] ++ post))
    (eT : T = pre ++ ([(h, q'', w'')] ++ post)) (hp : IsPlanarWord m c w)
    (hp' : IsPlanarWord m c w') (hp'' : IsPlanarWord m c w'') (hs : HasSmoothing k m w D 0)
    (hs' : HasSmoothing k m w' D' 0) (hs'' : HasSmoothing k m w'' D'' 0) (hne : D ≠ D'')
    (hq : q'' ≤ q + 2) : IsTopMove pos (f ≫ f₁) := by
  obtain ⟨ht, l⟩ := hf.exists_isLift hl hm eS eS' hp hp'
  obtain ⟨ht', l'⟩ := hf₁.exists_isLift hl hm eS' eT hp' hp''
  obtain ⟨ht'', e⟩ :=
    topClass_comp_of_diagram_ne h ht ht' hs hs' hs'' hne (by push_cast; omega)
  exact ⟨m, c, h, q, q'', w, w'', hp, hp'', ht'', e ▸ l.comp l'⟩

variable {g : towerArrow k n S hS ⟶ towerArrow k n T hT}
  {g₁ : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
  {f₂ : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}

theorem comm_of_lt (hf : IsTopMove pos f) (hf₂ : IsTopMove pos' f₂) (hg : IsTopMove pos' g)
    (hg₁ : IsTopMove pos g₁) (hlt : pos < pos') : f ≫ f₂ = g ≫ g₁ := by
  obtain ⟨m, c, h, q, q', w, w', hp, hp', ht, l⟩ := hf
  obtain ⟨m₂, c₂, h₂, q₂, q₂', w₂, w₂', hp₂, hp₂', ht₂, l₂⟩ := hf₂
  obtain ⟨m₃, c₃, h₃, q₃, q₃', w₃, w₃', hp₃, hp₃', ht₃, l₃⟩ := hg
  obtain ⟨m₄, c₄, h₄, q₄, q₄', w₄, w₄', hp₄, hp₄', ht₄, l₄⟩ := hg₁
  have a := l
  have a₂ := l₂
  have a₃ := l₃
  have a₄ := l₄
  obtain ⟨A, R, hA, hR, eS, eS', hl, -⟩ := a
  obtain ⟨A₂, R₂, hA₂, hR₂, eT₂, eT₂', hl₂, -⟩ := a₂
  obtain ⟨A₃, R₃, hA₃, hR₃, eS₃, eT₃, hl₃, -⟩ := a₃
  obtain ⟨A₄, R₄, hA₄, hR₄, eT₄, eT₄', hl₄, -⟩ := a₄
  obtain ⟨k₁, k₂⟩ := stage_outside (eS.symm.trans eS₃) (eS'.symm.trans eT₂) rfl
    (hl₃.trans hl₂.symm) (Or.inr (by simp; omega)) hA hp.after hp'.after
  obtain ⟨k₃, -⟩ := stage_outside (eT₄.symm.trans eT₃) (eT₄'.symm.trans eT₂') rfl
    (hl₃.trans hl₂.symm) (Or.inr (by simp; omega)) hA₄ hp₄.after hp₄'.after
  obtain ⟨k₄, k₅⟩ := stage_outside (eS₃.symm.trans eS) (eT₃.symm.trans eT₄) rfl
    (hl.trans hl₄.symm) (Or.inl (by omega)) hA₃ hp₃.after hp₃'.after
  obtain ⟨k₆, -⟩ := stage_outside (eT₂.symm.trans eS') (eT₂'.symm.trans eT₄') rfl
    (hl.trans hl₄.symm) (Or.inl (by omega)) hA₂ hp₂.after hp₂'.after
  simp only [Prod.mk.injEq] at k₁ k₃ k₄ k₆
  obtain ⟨rfl, rfl, rfl⟩ := k₁
  obtain ⟨-, rfl, rfl⟩ := k₃
  obtain ⟨rfl, rfl, rfl⟩ := k₄
  obtain ⟨-, rfl, rfl⟩ := k₆
  obtain rfl : m₃ = m₂ := hA₃.symm.trans (k₂.trans hA₂)
  obtain rfl : m = m₄ := hA.symm.trans (k₅.trans hA₄)
  obtain rfl : c₃ = c₂ := hp₃.after.symm.trans hp₂.after
  obtain rfl : c = c₄ := hp.after.symm.trans hp₄.after
  exact IsLift.comm l l₂ l₃ l₄ rfl (by simp; omega)

/-- **Moves at different places commute.** -/
theorem comm (hf : IsTopMove pos f) (hf₂ : IsTopMove pos' f₂) (hg : IsTopMove pos' g)
    (hg₁ : IsTopMove pos g₁) (hne : pos ≠ pos') : f ≫ f₂ = g ≫ g₁ :=
  hne.lt_or_gt.elim (hf.comm_of_lt hf₂ hg hg₁) fun h => (hg.comm_of_lt hg₁ hf hf₂ h).symm

end IsTopMove

/-! ### A cap and a cup on straight strands -/

variable {n i i' : ℕ}

/-- A cap and a cup have the diagram of their composite, without circles. -/
theorem hasSmoothing_cap_cup (hi : i ≤ n) (hi' : i' ≤ n) :
    HasSmoothing k (n + 2) [cap i, cup i'] ((Diagram.capAt i hi).comp (Diagram.cupAt i' hi')) 0 :=
  (HasSmoothing.cup hi').cons_cap hi

/-- The arcs of a cap and a cup; the other strands run through. -/
theorem capAt_comp_cupAt_apply (hi : i ≤ n) (hi' : i' ≤ n) :
    let D := (Diagram.capAt i hi).comp (Diagram.cupAt i' hi')
    D.1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, by omega⟩ ∧
      D.1 (Sum.inr ⟨i', by omega⟩) = Sum.inr ⟨i' + 1, by omega⟩ ∧
        ∀ x, D.1 (Sum.inl (skipTwo i x)) = Sum.inr (skipTwo i' x) := by
  intro D
  obtain ⟨h₁, h₂, -⟩ :=
    TemperleyLiebB.capAtPartner_stack_spec hi (Diagram.cupAt i' hi').isPairing
  exact ⟨h₁, (h₂ (Sum.inr ⟨i', by omega⟩)).trans (congrArg (Sum.map _ id)
      (congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_left hi'))),
    fun x => h₂ (Sum.inl x)⟩

/-- **The arcs of a crossingless cap and cup**, for dots at their ends. -/
theorem HasSmoothing.arcs_cap_cup [Nontrivial k] {N p p' : ℕ} (hp : p + 2 ≤ N)
    (hp' : p' + 2 ≤ N) {D : Diagram N N}
    (hs : HasSmoothing k N [PlanarPiece.cap p, PlanarPiece.cup p'] D 0) :
    D.1 (Sum.inl ⟨p, by omega⟩) = Sum.inl ⟨p + 1, by omega⟩ ∧
      D.1 (Sum.inr ⟨p', by omega⟩) = Sum.inr ⟨p' + 1, by omega⟩ := by
  obtain ⟨c, rfl⟩ : ∃ c, N = c + 2 := ⟨N - 2, by omega⟩
  obtain rfl := (hs.unique (hasSmoothing_cap_cup (by omega) (by omega))).1
  exact ⟨(capAt_comp_cupAt_apply (by omega) (by omega)).1,
    (capAt_comp_cupAt_apply (by omega) (by omega)).2.1⟩

/-- **The places of a cap and a cup** show in the diagram. -/
theorem capAt_comp_cupAt_inj {j j' : ℕ} (hi : i ≤ n) (hi' : i' ≤ n) (hj : j ≤ n) (hj' : j' ≤ n)
    (e : (Diagram.capAt i hi).comp (Diagram.cupAt i' hi') =
      (Diagram.capAt j hj).comp (Diagram.cupAt j' hj')) : i = j ∧ i' = j' := by
  obtain ⟨a₁, a₂, a₃⟩ := capAt_comp_cupAt_apply hi hi'
  obtain ⟨b₁, b₂, b₃⟩ := capAt_comp_cupAt_apply hj hj'
  simp only [← e] at b₁ b₂ b₃
  set D := (Diagram.capAt i hi).comp (Diagram.cupAt i' hi')
  have back : ∀ {a b}, D.1 a = b → D.1 b = a := fun h => h ▸ D.isPairing.1 _
  constructor
  · by_contra hne
    by_cases h : j = i + 1
    · subst h
      have := b₁.symm.trans (back a₁)
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨x, hx⟩ :=
        TemperleyLiebB.exists_skipTwo_eq hi (k := ⟨j, by omega⟩) (Ne.symm hne) h
      exact Sum.inr_ne_inl ((hx ▸ a₃ x).symm.trans b₁)
  · by_contra hne
    by_cases h : j' = i' + 1
    · subst h
      have := b₂.symm.trans (back a₂)
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨x, hx⟩ :=
        TemperleyLiebB.exists_skipTwo_eq hi' (k := ⟨j', by omega⟩) (Ne.symm hne) h
      exact Sum.inl_ne_inr ((back (hx ▸ a₃ x)).symm.trans b₂)

/-! ### A level with one turnback -/

variable {r : ℕ} {ws : List (TangleStrand r)} {A B : List ℕ} {W W' : ℕ × ℕ → List PlanarPiece}
  {j P P' a b a' b' : ℕ}

/-- **The word of a level with one turnback**: a cap and a cup at their places among all the
strands. -/
theorem IsLevel.exists_turnback (h : IsLevel ws A B W j) (hP : P < ws.length)
    (hW : W (j, P) = [cap a, cup b]) (hoff : ∀ Q, Q ≠ P → W (j, Q) = []) :
    ∃ x N p p', ws[P]? = some x ∧ A[P]? = some N ∧ A = B ∧ p + 2 ≤ N ∧ p' + 2 ≤ N ∧
      a + 2 ≤ N ∧ b + 2 ≤ N ∧ (x.2 = true → p = a ∧ p' = b) ∧
      (x.2 = false → p = N - 2 - b ∧ p' = N - 2 - a) ∧
      sideWord (levelPieces ws A B W j) =
        [cap ((A.take P).sum + p), cup ((A.take P).sum + p')] ∧
      (A.take P).sum + N ≤ A.sum := by
  obtain ⟨x, N, N', hx, hN, hN', e, hw⟩ := h.getElem hP
  obtain ⟨f, f', -⟩ := hw
  rw [hW] at f f' e
  have hNN : N = N' ∧ a + 2 ≤ N ∧ b + 2 ≤ N := by
    rcases x with ⟨c, _ | _⟩ <;>
      simp [Fits, PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after, wordAfter] at f f' <;>
        omega
  obtain ⟨hN'', ha, hb⟩ := hNN
  subst N'
  have straight : ∀ Q y c d, ws[Q]? = some y → A[Q]? = some c → B[Q]? = some d → Q ≠ P →
      c = d ∧ pointPiece y.2 c d (W (j, Q)) = (c, []) := fun Q y c d hy hc hd hQ => by
    obtain ⟨-, g, -⟩ := h.2.2 Q y c d hy hc hd
    rw [hoff Q hQ] at g ⊢
    cases hy2 : y.2 <;> simp [wordAfter, hy2] at g <;>
      simp [pointPiece, turnWord, g]
  have hAB : A = B := by
    refine List.ext_getElem (h.1.trans h.2.1.symm) fun Q h₁ h₂ => ?_
    have hQ : Q < ws.length := h.1 ▸ h₁
    rcases eq_or_ne Q P with rfl | hne
    · have e₁ := List.getElem?_eq_getElem h₁
      have e₂ := List.getElem?_eq_getElem h₂
      rw [hN] at e₁
      rw [hN'] at e₂
      exact (Option.some.inj e₁).symm.trans (Option.some.inj e₂)
    · exact (straight Q _ _ _ (List.getElem?_eq_getElem hQ) (List.getElem?_eq_getElem h₁)
        (List.getElem?_eq_getElem h₂) hne).1
  subst hAB
  have hlt : P < A.length := h.1 ▸ hP
  have eL : levelPieces ws A A W j = (A.take P).map (fun c => (c, [])) ++
      pointPiece x.2 N N [cap a, cup b] :: (A.drop (P + 1)).map fun c => (c, []) := by
    refine List.ext_getElem? fun Q => ?_
    have len : ((A.take P).map fun c => (c, ([] : List PlanarPiece))).length = P := by
      simp [hlt.le]
    rcases lt_trichotomy Q P with hQ | rfl | hQ
    · rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_take,
        if_pos hQ, getElem?_levelPieces]
      obtain ⟨y, c, d, hy, hc, hd, -, -⟩ := h.getElem (P := Q) (by omega)
      obtain ⟨-, es⟩ := straight Q y c d hy hc hd hQ.ne
      obtain rfl : c = d := Option.some_injective _ (hc.symm.trans hd)
      simp [hy, hc, es]
    · rw [List.getElem?_append_right (by omega), len, Nat.sub_self, List.getElem?_cons_zero, e]
    · rw [List.getElem?_append_right (by omega), len,
        show Q - P = (Q - P - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_drop, show P + 1 + (Q - P - 1) = Q by omega, getElem?_levelPieces]
      rcases Nat.lt_or_ge Q ws.length with hQ' | hQ'
      · obtain ⟨y, c, d, hy, hc, hd, -, -⟩ := h.getElem hQ'
        obtain ⟨-, es⟩ := straight Q y c d hy hc hd hQ.ne'
        obtain rfl : c = d := Option.some_injective _ (hc.symm.trans hd)
        simp [hy, hc, es]
      · simp [List.getElem?_eq_none hQ', List.getElem?_eq_none (h.1 ▸ hQ')]
  have hsum : (A.take P).sum + N ≤ A.sum := by
    have e₁ : A[P] = N := (List.getElem?_eq_some_iff.1 hN).2
    conv_rhs => rw [← List.take_append_drop P A, List.drop_eq_getElem_cons hlt, e₁]
    simp
  obtain ⟨c, up⟩ := x
  cases up
  · refine ⟨_, N, N - 2 - b, N - 2 - a, hx, hN, rfl, by omega, by omega, ha, hb, by simp, by simp,
      ?_, hsum⟩
    rw [eL]
    simp only [pointPiece, Bool.false_eq_true, if_false, turnWord, turnPiece, PlanarPiece.after,
      List.nil_append, List.cons_append]
    rw [sideWord_padded]
    simp [PlanarPiece.move]
  · refine ⟨_, N, a, b, hx, hN, rfl, ha, hb, ha, hb, by simp, by simp, ?_, hsum⟩
    rw [eL]
    simp only [pointPiece, if_true]
    rw [sideWord_padded]
    simp [PlanarPiece.move]

variable [Nontrivial k]

/-- **Levels with a turnback at another point or place** have other diagrams. -/
theorem IsLevel.diagram_ne_of_turnback (h : IsLevel ws A B W j) (h' : IsLevel ws A B W' j)
    (hP : P < ws.length) (hP' : P' < ws.length) (hW : W (j, P) = [cap a, cup b])
    (hW' : W' (j, P') = [cap a', cup b']) (hoff : ∀ Q, Q ≠ P → W (j, Q) = [])
    (hoff' : ∀ Q, Q ≠ P' → W' (j, Q) = []) (hne : P ≠ P' ∨ a ≠ a' ∨ b ≠ b')
    {D D' : Diagram A.sum B.sum}
    (hs : HasSmoothing k A.sum (sideWord (levelPieces ws A B W j)) D 0)
    (hs' : HasSmoothing k A.sum (sideWord (levelPieces ws A B W' j)) D' 0) : D ≠ D' := by
  obtain ⟨x, N, p, p', hx, hN, rfl, h₁, h₂, ha, hb, u₁, d₁, e, hsum⟩ :=
    h.exists_turnback hP hW hoff
  obtain ⟨x', N', q, q', hx', hN', -, h₁', h₂', ha', hb', u₁', d₁', e', hsum'⟩ :=
    h'.exists_turnback hP' hW' hoff'
  rintro rfl
  rw [e] at hs
  rw [e'] at hs'
  revert hs hs' D
  generalize hm : A.sum = n
  obtain ⟨n, rfl⟩ : ∃ c, n = c + 2 := ⟨n - 2, by omega⟩
  intro D hs hs'
  obtain ⟨k₁, k₂⟩ := capAt_comp_cupAt_inj (by omega) (by omega) (by omega) (by omega)
    ((hs.unique (hasSmoothing_cap_cup (by omega) (by omega))).1.symm.trans
      (hs'.unique (hasSmoothing_cap_cup (by omega) (by omega))).1)
  have mono : ∀ {Q Q' c : ℕ}, A[Q]? = some c → Q < Q' →
      (A.take Q).sum + c ≤ (A.take Q').sum := fun {Q Q' c} hc hQ => by
    have e₁ : A.take (Q + 1) = A.take Q ++ [c] := by
      rw [List.take_add_one, hc]
      rfl
    calc (A.take Q).sum + c = (A.take (Q + 1)).sum := by simp [e₁]
      _ ≤ (A.take Q').sum := List.Sublist.sum_le_sum (List.take_sublist_take_left (by omega))
          fun _ _ => Nat.zero_le _
  rcases lt_trichotomy P P' with hlt | rfl | hlt
  · have := mono hN hlt
    omega
  · obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx')
    obtain rfl : N = N' := Option.some_injective _ (hN.symm.trans hN')
    cases hu : x.2
    · obtain ⟨rfl, rfl⟩ := d₁ hu
      obtain ⟨rfl, rfl⟩ := d₁' hu
      omega
    · obtain ⟨rfl, rfl⟩ := u₁ hu
      obtain ⟨rfl, rfl⟩ := u₁' hu
      omega
  · have := mono hN' hlt
    omega

end FoamCat

end
