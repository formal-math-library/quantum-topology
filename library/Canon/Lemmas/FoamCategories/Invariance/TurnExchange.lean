/-
Two turns side by side are met in either order, on labels.
-/
import Canon.Lemmas.FoamCategories.Invariance.PassageWords

/-!
# Two turns side by side, on labels

A cup or a cap is a rung at a pair of labels `n`, `0` composed with a passage word.  By coherence
and the slide of a rung through a passage, two of them that stand side by side give isomorphic
words in either order.

## Main results

* `FoamCat.labelsIso_slide_pair`, `FoamCat.labelsIso_slide_pair'`: a rung and the passage of a
  pair `n`, `0` over it.
* `FoamCat.labelsIso_cup_cup`, `FoamCat.labelsIso_cup_cap`, `FoamCat.labelsIso_cap_cup`,
  `FoamCat.labelsIso_cap_cap`: the four exchanges.
-/

universe u

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- A rung between two labels inside a sequence. -/
theorem wordLabels_rung (σ : ℤˣ) (r : ℕ) {a b a' b' : ℕ} (A B : List ℕ) (han' : a' ≤ n)
    (hbn' : b' ≤ n) (ea : (a' : ℤ) = a + σ * r)
    (eb : (b' : ℤ) = b - σ * r) :
    wordLabels n [(σ, A.length, r)] (A ++ a :: b :: B) = some (A ++ a' :: b' :: B) := by
  rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at ea eb
  · rw [rungLabels_E A B a b r (by omega) (by omega)]
    congr <;> omega
  · rw [rungLabels_F A B a b r (by omega) (by omega)]
    congr <;> omega

variable (hn : 0 < n)
include hn

/-- **A pair passes a rung leftwards.**  Whatever passage words bring a pair `n`, `0` leftwards
past two labels, the rung between these passes with them. -/
theorem labelsIso_slide_pair (σ : ℤˣ) (r : ℕ) {a b a' b' : ℕ} (A X Y B : List ℕ)
    {U U' : List (ℤˣ × ℕ × ℕ)}
    (hU : PassageWord n U (A ++ X ++ a :: b :: Y ++ n :: 0 :: B)
      (A ++ n :: 0 :: X ++ a :: b :: Y ++ B))
    (hU' : PassageWord n U' (A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B)
      (A ++ n :: 0 :: X ++ a' :: b' :: Y ++ B))
    (hl : (A ++ X ++ a :: b :: Y ++ n :: 0 :: B).length = m)
    (hb : ∀ c ∈ A ++ X ++ a :: b :: Y ++ n :: 0 :: B, c ≤ n) (han : a' ≤ n) (hbn : b' ≤ n)
    (ea : (a' : ℤ) = a + σ * r) (eb : (b' : ℤ) = b - σ * r) :
    LabelsIso k n m (A ++ X ++ a :: b :: Y ++ n :: 0 :: B)
      ((σ, A.length + X.length + 2, r) :: U) (U' ++ [(σ, A.length + X.length, r)]) := by
  set l := A ++ X ++ a :: b :: Y ++ n :: 0 :: B with hldef
  have hl' : (A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B).length = m := by simpa [hldef] using hl
  have hb' : ∀ c ∈ A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B, c ≤ n := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with ((hc | hc) | rfl | rfl | hc) | rfl | rfl | hc
    all_goals first
      | exact han
      | exact hbn
      | exact le_rfl
      | exact Nat.zero_le _
      | exact hb c (by simp [hldef, hc])
  have canon : ∀ x y : ℕ, PassageWord n
      (leftwardWord 0 (A.length + 1) (X ++ x :: y :: Y) ++
        leftwardWord n A.length (X ++ x :: y :: Y))
      (A ++ X ++ x :: y :: Y ++ n :: 0 :: B) (A ++ n :: 0 :: X ++ x :: y :: Y ++ B) := fun x y => by
    have h₁ := PassageWord.leftward (n := n) (.inr rfl) A (X ++ x :: y :: Y) (0 :: B)
    have h₂ := PassageWord.leftward (n := n) (.inl rfl) (A ++ [n]) (X ++ x :: y :: Y) B
    simpa using (by simpa using h₁ : PassageWord n _ (A ++ X ++ x :: y :: Y ++ n :: 0 :: B)
      (A ++ n :: X ++ x :: y :: Y ++ 0 :: B)).append (by simpa using h₂)
  have hUc := hU.labelsIso (k := k) hn (canon a b) hl hb
  have hU'c := hU'.labelsIso (k := k) hn (canon a' b') hl' hb'
  have hR : wordLabels n [(σ, A.length + X.length, r)] l =
      some (A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B) := by
    simpa [hldef] using wordLabels_rung σ r (A ++ X) (Y ++ n :: 0 :: B) han hbn ea eb
  -- the rung past `n`, then past `0`
  have pn : PassageWord n (leftwardWord n A.length (X ++ a :: b :: Y)) l
      (A ++ [n] ++ X ++ a :: b :: Y ++ 0 :: B) := by
    simpa [hldef] using PassageWord.leftward (n := n) (.inr rfl) A (X ++ a :: b :: Y) (0 :: B)
  have s₁ : LabelsIso k n m l
      ((σ, A.length + X.length + 1, r) :: leftwardWord n A.length (X ++ a :: b :: Y))
      (leftwardWord n A.length (X ++ a' :: b' :: Y) ++ [(σ, A.length + X.length, r)]) :=
    labelsIso_slide_leftward σ r (.inr rfl) A X Y (0 :: B) hl hb han hbn ea eb
  have s₂ := labelsIso_slide_leftward (k := k) (m := m) σ r (z := 0) (.inl rfl) (A ++ [n]) X Y B
    (by have := pn.perm.length_eq; simp [hldef] at this hl ⊢; omega)
    (fun c hc => hb c (pn.perm.mem_iff.1 (by simpa using hc))) han hbn ea eb
  have g₀ := LabelsIso.congr (u := [(σ, A.length + X.length + 2, r)]) (v := []) hl
    (wordLabels_nil _) hUc
  have g₂ := LabelsIso.congr_passage (u := []) hl hb pn s₂
  have g₁ := LabelsIso.congr (u := leftwardWord 0 (A.length + 1) (X ++ a' :: b' :: Y)) (v := []) hl
    (wordLabels_nil _) s₁
  have g₃ := LabelsIso.congr (u := []) hl hR hU'c.symm
  have e : (A ++ [n]).length + X.length + 1 = A.length + X.length + 2 := by simp; omega
  rw [e] at g₂
  have e₁ : (A ++ [n]).length + X.length = A.length + X.length + 1 := by simp; omega
  rw [e₁, show (A ++ [n]).length = A.length + 1 by simp] at g₂
  exact ((by simpa using g₀ : LabelsIso k n m l ((σ, A.length + X.length + 2, r) :: U)
      ((σ, A.length + X.length + 2, r) :: (leftwardWord 0 (A.length + 1) (X ++ a :: b :: Y) ++
        leftwardWord n A.length (X ++ a :: b :: Y)))).trans (by simpa using g₂)).trans
    ((by simpa using g₁ : LabelsIso k n m l _ _).trans (by simpa using g₃))

/-- **A pair passes a rung rightwards.** -/
theorem labelsIso_slide_pair' (σ : ℤˣ) (r : ℕ) {a b a' b' : ℕ} (A X Y B : List ℕ)
    {V V' : List (ℤˣ × ℕ × ℕ)}
    (hV : PassageWord n V (A ++ n :: 0 :: X ++ a :: b :: Y ++ B)
      (A ++ X ++ a :: b :: Y ++ n :: 0 :: B))
    (hV' : PassageWord n V' (A ++ n :: 0 :: X ++ a' :: b' :: Y ++ B)
      (A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B))
    (hl : (A ++ n :: 0 :: X ++ a :: b :: Y ++ B).length = m)
    (hb : ∀ c ∈ A ++ n :: 0 :: X ++ a :: b :: Y ++ B, c ≤ n) (han : a' ≤ n) (hbn : b' ≤ n)
    (ea : (a' : ℤ) = a + σ * r) (eb : (b' : ℤ) = b - σ * r) :
    LabelsIso k n m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B)
      ((σ, A.length + X.length, r) :: V) (V' ++ [(σ, A.length + X.length + 2, r)]) := by
  set l := A ++ n :: 0 :: X ++ a :: b :: Y ++ B with hldef
  set l₀ := A ++ X ++ a :: b :: Y ++ n :: 0 :: B
  set l₀' := A ++ X ++ a' :: b' :: Y ++ n :: 0 :: B
  have hl₀ : l₀.length = m := hV.perm.length_eq.trans hl
  have hb₀ : ∀ c ∈ l₀, c ≤ n := fun c hc => hb c (hV.perm.mem_iff.1 hc)
  have hl₀' : l₀'.length = m := by simpa [l₀, l₀'] using hl₀
  have hb₀' : ∀ c ∈ l₀', c ≤ n := by
    intro c hc
    simp only [l₀', List.mem_append, List.mem_cons] at hc
    rcases hc with ((hc | hc) | rfl | rfl | hc) | rfl | rfl | hc
    all_goals first
      | exact han
      | exact hbn
      | exact le_rfl
      | exact Nat.zero_le _
      | exact hb₀ c (by simp [l₀, hc])
  obtain ⟨U, hU, -⟩ := hV.exists_inverse (k := k) hl hb
  obtain ⟨U', hU', -⟩ := hV'.exists_inverse (k := k)
    (hV'.perm.length_eq.symm.trans hl₀') (fun c hc => hb₀' c (hV'.perm.mem_iff.2 hc))
  have hs := labelsIso_slide_pair (k := k) hn σ r A X Y B hU hU' hl₀ hb₀ han hbn ea eb
  have hUV : LabelsIso k n m l (U ++ V) [] := (hV.append hU).labelsIso hn (.nil _) hl hb
  have hU'V' : LabelsIso k n m l₀' (V' ++ U') [] := (hU'.append hV').labelsIso hn (.nil _) hl₀' hb₀'
  have hR : wordLabels n [(σ, A.length + X.length, r)] l₀ = some l₀' := by
    simpa [l₀, l₀'] using wordLabels_rung σ r (A ++ X) (Y ++ n :: 0 :: B) han hbn ea eb
  have g₁ := LabelsIso.congr (u := []) hl
    (show wordLabels n ([(σ, A.length + X.length, r)] ++ V) l = some l₀' by
      rw [wordLabels_append, hV.wordLabels_eq hb, Option.bind_some, hR]) hU'V'.symm
  have g₂ := LabelsIso.congr_passage (u := V') hl hb hV hs.symm
  have g₃ := LabelsIso.congr (u := V' ++ [(σ, A.length + X.length + 2, r)]) (v := []) hl
    (wordLabels_nil _) hUV
  exact (by simpa using g₁ : LabelsIso k n m l ((σ, A.length + X.length, r) :: V)
      (V' ++ (U' ++ (σ, A.length + X.length, r) :: V))).trans
    ((by simpa using g₂ : LabelsIso k n m l _
      (V' ++ ((σ, A.length + X.length + 2, r) :: (U ++ V)))).trans (by simpa using g₃))

variable {P M D B C₀ : List ℕ} {b b' r : ℕ} {σ : ℤˣ} {x : ℤˣ × ℕ × ℕ} (hx : x.2.1 = P.length)
  {Ug Uh Ug' Uh' : List (ℤˣ × ℕ × ℕ)}
include hx

/-- **Two cups side by side.** -/
theorem labelsIso_cup_cup (hl : (P ++ M ++ C₀).length = m) (hb : ∀ c ∈ P ++ M ++ C₀, c ≤ n)
    (hUg : PassageWord n Ug (P ++ M ++ C₀) (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B))
    (hUh : PassageWord n Uh (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B))
    (hfar : ∀ e ∈ Uh, P.length + 2 ≤ e.2.1)
    (hUh' : PassageWord n Uh' (P ++ M ++ C₀) (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B))
    (hUg' : PassageWord n Ug' (P ++ M ++ b :: b' :: D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ b :: b' :: D ++ B))
    (hbn : b ≤ n) (hbn' : b' ≤ n) (eb : (b : ℤ) = n + σ * r) (eb' : (b' : ℤ) = 0 - σ * r) :
    LabelsIso k n m (P ++ M ++ C₀)
      ((σ, P.length + M.length + 2, r) :: Uh ++ x :: Ug)
      (x :: Ug' ++ (σ, P.length + M.length, r) :: Uh') := by
  set l := P ++ M ++ C₀
  set ρ : ℤˣ × ℕ × ℕ := (σ, P.length + M.length + 2, r) with hρ
  set U := leftwardWord 0 (P.length + 1) (M ++ n :: 0 :: D) ++
    leftwardWord n P.length (M ++ n :: 0 :: D)
  have hU : PassageWord n U (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B) := by
    have h₁ := PassageWord.leftward (n := n) (.inr rfl) P (M ++ n :: 0 :: D) (0 :: B)
    have h₂ := PassageWord.leftward (n := n) (.inl rfl) (P ++ [n]) (M ++ n :: 0 :: D) B
    simpa [U] using (by simpa using h₁ : PassageWord n _ (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B)
      (P ++ n :: M ++ n :: 0 :: D ++ 0 :: B)).append (by simpa using h₂)
  have c₁ := LabelsIso.congr_passage (u := [ρ]) hl hb hUg
    (labelsIso_distant (k := k) (n := n) (m := m) _ [x] Uh fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 hs
      exact .inl (hx.symm ▸ hfar t ht))
  have c₂ := LabelsIso.congr (u := []) hl
    ((hUg.append hUh).wordLabels_eq hb)
    (labelsIso_distant (k := k) (n := n) (m := m) _ [x] [ρ] fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 hs
      obtain rfl := List.mem_singleton.1 ht
      exact .inl (by simp [hρ, hx]))
  have c₃ := LabelsIso.congr (u := [x, ρ]) (v := []) hl (wordLabels_nil _)
    ((hUg.append hUh).labelsIso (k := k) hn (hUh'.append hU) hl hb)
  have c₄ := LabelsIso.congr_passage (u := [x]) hl hb hUh'
    (labelsIso_slide_pair (k := k) hn σ r P M D B hU hUg' (hUh'.perm.length_eq.trans hl)
      (fun c hc => hb c (hUh'.perm.mem_iff.1 hc)) hbn hbn' eb eb')
  exact ((by simpa using c₁ : LabelsIso k n m l (ρ :: Uh ++ x :: Ug) (ρ :: x :: (Uh ++ Ug))).trans
    ((by simpa using c₂ : LabelsIso k n m l _ (x :: ρ :: (Uh ++ Ug))).trans
      ((by simpa using c₃ : LabelsIso k n m l _ (x :: ρ :: (U ++ Uh'))).trans
        (by simpa [hρ] using c₄))))

/-- **A cup beside a cap.** -/
theorem labelsIso_cup_cap (hl : (P ++ M ++ b :: b' :: D ++ n :: 0 :: B).length = m)
    (hb : ∀ c ∈ P ++ M ++ b :: b' :: D ++ n :: 0 :: B, c ≤ n)
    (hUg : PassageWord n Ug (P ++ M ++ b :: b' :: D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ b :: b' :: D ++ B))
    (hUh : PassageWord n Uh (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B))
    (hfar : ∀ e ∈ Uh, P.length + 2 ≤ e.2.1)
    (hUh' : PassageWord n Uh' (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B) (P ++ M ++ C₀))
    (hUg' : PassageWord n Ug' (P ++ M ++ C₀) (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B))
    (eb : (n : ℤ) = b + σ * r) (eb' : (0 : ℤ) = b' - σ * r) :
    LabelsIso k n m (P ++ M ++ b :: b' :: D ++ n :: 0 :: B)
      (Uh ++ [(σ, P.length + M.length + 2, r)] ++ x :: Ug)
      (x :: Ug' ++ (Uh' ++ [(σ, P.length + M.length, r)])) := by
  set l := P ++ M ++ b :: b' :: D ++ n :: 0 :: B with hldef
  set ρ : ℤˣ × ℕ × ℕ := (σ, P.length + M.length + 2, r) with hρ
  set U := leftwardWord 0 (P.length + 1) (M ++ n :: 0 :: D) ++
    leftwardWord n P.length (M ++ n :: 0 :: D)
  have hU : PassageWord n U (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B) := by
    have h₁ := PassageWord.leftward (n := n) (.inr rfl) P (M ++ n :: 0 :: D) (0 :: B)
    have h₂ := PassageWord.leftward (n := n) (.inl rfl) (P ++ [n]) (M ++ n :: 0 :: D) B
    simpa [U] using (by simpa using h₁ : PassageWord n _ (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B)
      (P ++ n :: M ++ n :: 0 :: D ++ 0 :: B)).append (by simpa using h₂)
  have hρl : wordLabels n [(σ, P.length + M.length, r)] l =
      some (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B) := by
    simpa [hldef] using wordLabels_rung σ r (P ++ M) (D ++ n :: 0 :: B)
      le_rfl (Nat.zero_le n) eb eb'
  have c₁ := LabelsIso.congr_passage (u := Uh) hl hb hUg
    (labelsIso_distant (k := k) (n := n) (m := m) _ [x] [ρ] fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 hs
      obtain rfl := List.mem_singleton.1 ht
      exact .inl (by simp [hρ, hx]))
  have c₂ := LabelsIso.congr (u := []) (v := ρ :: Ug) hl
    (show wordLabels n ([ρ] ++ Ug) l = some (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B) by
      rw [wordLabels_append, hUg.wordLabels_eq hb, Option.bind_some]
      simpa [hρ, add_assoc] using wordLabels_rung σ r (P ++ n :: 0 :: M) (D ++ B)
        le_rfl (Nat.zero_le n) eb eb')
    (labelsIso_distant (k := k) (n := n) (m := m) _ [x] Uh fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 hs
      exact .inl (hx.symm ▸ hfar t ht))
  have c₃ := LabelsIso.congr (u := [x] ++ Uh) (v := []) hl (wordLabels_nil _)
    (labelsIso_slide_pair (k := k) hn σ r P M D B hUg hU hl hb le_rfl (Nat.zero_le n) eb eb')
  have c₄ := LabelsIso.congr (u := [x]) hl hρl
    ((hU.append hUh).labelsIso (k := k) hn (hUh'.append hUg')
      (by simpa [hldef] using hl) (fun c hc => by
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with (((hc | hc) | rfl | rfl | hc) | rfl | rfl | hc)
        all_goals first
          | exact le_rfl
          | exact Nat.zero_le _
          | exact hb c (by simp [hldef, hc])))
  exact ((by simpa using c₁ : LabelsIso k n m l (Uh ++ [ρ] ++ x :: Ug) (Uh ++ x :: ρ :: Ug)).trans
    ((by simpa using c₂ : LabelsIso k n m l _ (x :: (Uh ++ ρ :: Ug))).trans
      ((by simpa [hρ] using c₃ : LabelsIso k n m l _
        (x :: (Uh ++ (U ++ [(σ, P.length + M.length, r)])))).trans (by simpa using c₄))))

/-- **A cap beside a cup.** -/
theorem labelsIso_cap_cup {l : List ℕ} (hl : l.length = m)
    (hxl : wordLabels n [x] l = some (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B))
    (hb : ∀ c ∈ P ++ n :: 0 :: M ++ D ++ n :: 0 :: B, c ≤ n)
    (hUg : PassageWord n Ug (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B) (P ++ M ++ C₀))
    (hUh : PassageWord n Uh (P ++ M ++ C₀) (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B))
    (hUh' : PassageWord n Uh' (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B)
      (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B))
    (hfar : ∀ e ∈ Uh', P.length + 2 ≤ e.2.1)
    (hUg' : PassageWord n Ug' (P ++ n :: 0 :: M ++ b :: b' :: D ++ B)
      (P ++ M ++ b :: b' :: D ++ n :: 0 :: B))
    (hbn : b ≤ n) (hbn' : b' ≤ n) (eb : (b : ℤ) = n + σ * r) (eb' : (b' : ℤ) = 0 - σ * r) :
    LabelsIso k n m l
      ((σ, P.length + M.length, r) :: Uh ++ (Ug ++ [x]))
      (Ug' ++ [x] ++ (σ, P.length + M.length + 2, r) :: Uh') := by
  have hlen : (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B).length = m :=
    (weight_of_wordLabels hl hxl).2
  set ρ : ℤˣ × ℕ × ℕ := (σ, P.length + M.length + 2, r) with hρ
  set V := rightwardWord n P.length (M ++ n :: 0 :: D) ++
    rightwardWord 0 (P.length + 1) (M ++ n :: 0 :: D)
  have hV : PassageWord n V (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B) := by
    have h₁ := PassageWord.rightward (n := n) (.inl rfl) (P ++ [n]) (M ++ n :: 0 :: D) B
    have h₂ := PassageWord.rightward (n := n) (.inr rfl) P (M ++ n :: 0 :: D) (0 :: B)
    simpa [V] using (by simpa using h₁ : PassageWord n _ (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ n :: M ++ n :: 0 :: D ++ 0 :: B)).append (by simpa using h₂)
  have hlen' := hUh'.perm.length_eq.trans hlen
  have hb' := fun c hc => hb c (hUh'.perm.mem_iff.1 hc)
  have c₁ := LabelsIso.congr (u := Ug') (v := []) hl (wordLabels_nil _)
    (labelsIso_distant (k := k) (n := n) (m := m) l (ρ :: Uh') [x] fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 ht
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr (by simp [hρ, hx])
      · exact .inr (hx.symm ▸ hfar s hs))
  have hxU : wordLabels n (Uh' ++ [x]) l = some (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B) := by
    rw [wordLabels_append, hxl, Option.bind_some, hUh'.wordLabels_eq hb]
  have c₃ := LabelsIso.congr (u := []) hl hxU
    (labelsIso_slide_pair' (k := k) hn σ r P M D B hV hUg' hlen' hb' hbn hbn' eb eb')
  have c₄ := LabelsIso.congr (u := [(σ, P.length + M.length, r)]) hl hxl
    ((hUh'.append hV).labelsIso (k := k) hn (hUg.append hUh) hlen hb)
  exact ((by simpa using c₁ : LabelsIso k n m l (Ug' ++ [x] ++ ρ :: Uh')
      (Ug' ++ ρ :: (Uh' ++ [x]))).trans
    ((by simpa [hρ] using c₃.symm : LabelsIso k n m l _
      ((σ, P.length + M.length, r) :: (V ++ (Uh' ++ [x])))).trans
        (by simpa using c₄))).symm

/-- **Two caps side by side.** -/
theorem labelsIso_cap_cap {l : List ℕ} (hl : l.length = m)
    (hxl : wordLabels n [x] l = some (P ++ n :: 0 :: M ++ b :: b' :: D ++ B))
    (hb : ∀ c ∈ P ++ n :: 0 :: M ++ b :: b' :: D ++ B, c ≤ n)
    (hUg : PassageWord n Ug (P ++ n :: 0 :: M ++ b :: b' :: D ++ B)
      (P ++ M ++ b :: b' :: D ++ n :: 0 :: B))
    (hUh : PassageWord n Uh (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B) (P ++ M ++ C₀))
    (hUh' : PassageWord n Uh' (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B))
    (hfar : ∀ e ∈ Uh', P.length + 2 ≤ e.2.1)
    (hUg' : PassageWord n Ug' (P ++ n :: 0 :: M ++ D ++ n :: 0 :: B) (P ++ M ++ C₀))
    (eb : (n : ℤ) = b + σ * r) (eb' : (0 : ℤ) = b' - σ * r) :
    LabelsIso k n m l
      (Uh ++ [(σ, P.length + M.length, r)] ++ (Ug ++ [x]))
      (Ug' ++ [x] ++ (Uh' ++ [(σ, P.length + M.length + 2, r)])) := by
  have hlen : (P ++ n :: 0 :: M ++ b :: b' :: D ++ B).length = m :=
    (weight_of_wordLabels hl hxl).2
  set ρ : ℤˣ × ℕ × ℕ := (σ, P.length + M.length + 2, r) with hρ
  set V := rightwardWord n P.length (M ++ n :: 0 :: D) ++
    rightwardWord 0 (P.length + 1) (M ++ n :: 0 :: D)
  have hV : PassageWord n V (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ M ++ n :: 0 :: D ++ n :: 0 :: B) := by
    have h₁ := PassageWord.rightward (n := n) (.inl rfl) (P ++ [n]) (M ++ n :: 0 :: D) B
    have h₂ := PassageWord.rightward (n := n) (.inr rfl) P (M ++ n :: 0 :: D) (0 :: B)
    simpa [V] using (by simpa using h₁ : PassageWord n _ (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B)
      (P ++ n :: M ++ n :: 0 :: D ++ 0 :: B)).append (by simpa using h₂)
  have hρx : wordLabels n [ρ, x] l = some (P ++ n :: 0 :: M ++ n :: 0 :: D ++ B) := by
    rw [show [ρ, x] = [ρ] ++ [x] from rfl, wordLabels_append, hxl, Option.bind_some]
    simpa [hρ, add_assoc] using wordLabels_rung σ r (P ++ n :: 0 :: M) (D ++ B)
      le_rfl (Nat.zero_le n) eb eb'
  have c₁ := LabelsIso.congr (u := Uh) hl hxl
    (labelsIso_slide_pair' (k := k) hn σ r P M D B hUg hV hlen hb le_rfl (Nat.zero_le n) eb eb')
  have c₂ := LabelsIso.congr (u := []) hl hρx
    ((hV.append hUh).labelsIso (k := k) hn (hUh'.append hUg') (by simpa using hlen) (fun c hc => by
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with (((hc | rfl | rfl | hc) | rfl | rfl | hc) | hc)
      all_goals first
        | exact le_rfl
        | exact Nat.zero_le _
        | exact hb c (by simp [hc])))
  have c₃ := LabelsIso.congr (u := Ug') (v := []) hl (wordLabels_nil _)
    (labelsIso_distant (k := k) (n := n) (m := m) l [x] (Uh' ++ [ρ]) fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 hs
      rcases List.mem_append.1 ht with ht | ht
      · exact .inl (hx.symm ▸ hfar t ht)
      · obtain rfl := List.mem_singleton.1 ht
        exact .inl (by simp [hρ, hx]))
  exact (by simpa [hρ] using c₁ : LabelsIso k n m l
      (Uh ++ [(σ, P.length + M.length, r)] ++ (Ug ++ [x])) (Uh ++ (V ++ [ρ, x]))).trans
    ((by simpa using c₂ : LabelsIso k n m l _ (Ug' ++ (Uh' ++ [ρ, x]))).trans
      (by simpa using c₃))

end FoamCat

end
