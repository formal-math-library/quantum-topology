/-
The changes of the events at the letters of elementary pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColouringEvents

/-!
# Event tables of elementary pieces

Two webs of words share what is before and after a segment, relabelled by `f`.  When a straight
letter is added, the events keep their order and one pair appears, the merge point first, if the
colours at the letter are positive.  When a letter is split in two, one pair appears, the split
point of the upper first, if they are positive between the two.  The order of distant letters does
not matter.  Removing the pairs gives the tables of the opposite pieces.

* `GlFoam.Vinyl.levelEvents_unit`: a straight letter.
* `GlFoam.Vinyl.levelEvents_split`: a letter split in two.
* `GlFoam.Vinyl.levelEvents_exchange`, `GlFoam.Vinyl.levelEvents_shift`: distant letters.
* `GlFoam.Vinyl.levelEvents_split_far`: a letter split in two round distant ones.
* `GlFoam.Vinyl.exists_split_choicesOf`: the present letters before and after an absent one.
-/

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {C α β : Type*} [DecidableEq C] (i j : C) (f : α → β)
  {ρ : α × Bool → β × Bool} {A B : List (ℕ × α)} {bA bB : List Bool} {y : Fin k → C}

/-- **A straight letter.** -/
theorem levelEvents_unit {a : ℕ} (ha : a + 1 < k) (l : β) (hA : bA.length = A.length)
    (hρ : ∀ x ∈ A ++ B, ∀ b, ρ (x.2, b) = (f x.2, b)) (hij : i ≠ j) :
    ∃ P Q, levelEvents i j (A ++ B) y (bA ++ bB) = P ++ Q ∧
      levelEvents i j ((A.map fun x => (x.1, f x.2)) ++ (a, l) :: B.map fun x => (x.1, f x.2)) y
          (bA ++ false :: bB) =
        mapEvents ρ P ++
          (if IsPositiveAt i j a (bottomLevel (A.map Prod.fst) y bA) then
            [(false, l, false), (true, l, true)] else []) ++ mapEvents ρ Q := by
  set z := bottomLevel (A.map Prod.fst) y bA with hz
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r₀ < k, ∀ r, r ≠ r₀ → IsPositiveAt i j a z → strandRank i a z ≠ r := by
    by_cases h : IsPositiveAt i j a z
    · exact ⟨_, strandRank_lt i j h hij, fun r hne _ e => hne e.symm⟩
    · exact ⟨0, by omega, fun r _ h' => absurd h' h⟩
  have := levelEvents_insert i j ρ (A := A) (B := B) (A' := A.map fun x => (x.1, f x.2))
    (B' := B.map fun x => (x.1, f x.2)) (S := []) (S' := [(a, l)]) (bS := []) (bS' := [false])
    (y := y) (bB := bB) hA (by simp [Function.comp_def])
    (fun r => rankEvents_relabel i j f r A y bA fun x hx => hρ x (List.mem_append_left _ hx))
    rfl rfl (fun w _ => by simp [bottomLevel, crossLevel])
    (fun r w => rankEvents_relabel i j f r B w bB fun x hx => hρ x (List.mem_append_right _ hx))
    hr₀ (if IsPositiveAt i j a z then [(false, l, false), (true, l, true)] else [])
    (fun r w hne hw => by
      obtain rfl : w = z := hw
      rw [rankEvents_unit, if_neg fun h => hr r hne h.1 h.2]
      rfl)
    (fun w hw => ⟨[], [], rfl, by
      obtain rfl : w = z := hw
      rw [rankEvents_unit]
      by_cases h : IsPositiveAt i j a z
      · have hr' : strandRank i a z = r₀ := by
          by_contra hne
          exact hr _ hne h rfl
        simp [mapEvents, h, hr']
      · simp [mapEvents, h]⟩)
  simpa using this

/-- **A letter split in two.**  The choice at the old letter is that of the two together. -/
theorem levelEvents_split {a : ℕ} (ha : a + 1 < k) {l : α} {l₁ l₂ : β}
    (hA : bA.length = A.length) (hρ : ∀ x ∈ A ++ B, ∀ b, ρ (x.2, b) = (f x.2, b))
    (hl : ρ (l, false) = (l₁, false)) (hl' : ρ (l, true) = (l₂, true)) (b b' : Bool)
    (hij : i ≠ j) :
    ∃ P Q, levelEvents i j (A ++ (a, l) :: B) y (bA ++ xor b b' :: bB) = P ++ Q ∧
      levelEvents i j
          ((A.map fun x => (x.1, f x.2)) ++ (a, l₁) :: (a, l₂) :: B.map fun x => (x.1, f x.2)) y
          (bA ++ b :: b' :: bB) =
        mapEvents ρ P ++
          (if IsPositiveAt i j a (crossLevel a b (bottomLevel (A.map Prod.fst) y bA)) then
            [(true, l₁, true), (false, l₂, false)] else []) ++ mapEvents ρ Q := by
  set z := bottomLevel (A.map Prod.fst) y bA with hz
  set u := crossLevel a b z with hu
  obtain ⟨r₀, hr₀, hr⟩ : ∃ r₀ < k, ∀ r, r ≠ r₀ → IsPositiveAt i j a u → strandRank i a u ≠ r := by
    by_cases h : IsPositiveAt i j a u
    · exact ⟨_, strandRank_lt i j h hij, fun r hne _ e => hne e.symm⟩
    · exact ⟨0, by omega, fun r _ h' => absurd h' h⟩
  have hlevel : crossLevel a b' (crossLevel a b z) = crossLevel a (xor b b') z := by
    cases b <;> cases b' <;>
      simp [crossLevel, ha, Equiv.swap_apply_self, Function.comp_def]
  have := levelEvents_insert i j ρ (A := A) (B := B) (A' := A.map fun x => (x.1, f x.2))
    (B' := B.map fun x => (x.1, f x.2)) (S := [(a, l)]) (S' := [(a, l₁), (a, l₂)])
    (bS := [xor b b']) (bS' := [b, b']) (y := y) (bB := bB) hA (by simp [Function.comp_def])
    (fun r => rankEvents_relabel i j f r A y bA fun x hx => hρ x (List.mem_append_left _ hx))
    rfl rfl
    (fun w hw => by
      obtain rfl : w = z := hw
      simpa [bottomLevel] using hlevel)
    (fun r w => rankEvents_relabel i j f r B w bB fun x hx => hρ x (List.mem_append_right _ hx))
    hr₀ (if IsPositiveAt i j a u then [(true, l₁, true), (false, l₂, false)] else [])
    (fun r w hne hw => by
      obtain rfl : w = z := hw
      obtain ⟨P, Q, h, h'⟩ := rankEvents_split i j ρ r a l l₁ l₂ b b' z hl hl'
      rw [h', h, if_neg fun hh => hr r hne hh.1 hh.2]
      simp [mapEvents])
    (fun w hw => by
      obtain rfl : w = z := hw
      obtain ⟨P, Q, h, h'⟩ := rankEvents_split i j ρ r₀ a l l₁ l₂ b b' z hl hl'
      refine ⟨P, Q, h, ?_⟩
      by_cases hp : IsPositiveAt i j a u
      · have hr' : strandRank i a u = r₀ := by
          by_contra hne
          exact hr _ hne hp rfl
        simp [h', ← hu, hp, hr', List.append_assoc]
      · simp [h', ← hu, hp])
  simpa using this

/-- **Distant letters.** -/
theorem levelEvents_exchange {a a' : ℕ} (h : a + 1 < a' ∨ a' + 1 < a) (ha : a + 1 < k)
    (ha' : a' + 1 < k) (l l' : α) (b b' : Bool) (hA : bA.length = A.length) (hij : i ≠ j) :
    levelEvents i j (A ++ (a', l') :: (a, l) :: B) y (bA ++ b' :: b :: bB) =
      levelEvents i j (A ++ (a, l) :: (a', l') :: B) y (bA ++ b :: b' :: bB) := by
  refine List.flatMap_congr fun r _ => ?_
  rw [rankEvents_append i j r A _ y bA _ hA, rankEvents_append i j r A _ y bA _ hA]
  congr 1
  set z := bottomLevel (A.map Prod.fst) y bA
  have e := rankEvents_exchange i j hij r h ha ha' l l' b b' z
  have hb : bottomLevel [a', a] z [b', b] = bottomLevel [a, a'] z [b, b'] := by
    simp only [bottomLevel, List.headD_cons, List.tail_cons]
    unfold crossLevel
    cases b <;> cases b' <;> simp [ha, ha', Function.comp_assoc]
    refine congrArg (z ∘ ·) (funext fun p => ?_)
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega
  rw [show (a', l') :: (a, l) :: B = [(a', l'), (a, l)] ++ B from rfl,
    show (a, l) :: (a', l') :: B = [(a, l), (a', l')] ++ B from rfl,
    show b' :: b :: bB = [b', b] ++ bB from rfl, show b :: b' :: bB = [b, b'] ++ bB from rfl,
    rankEvents_append i j r _ _ _ _ _ rfl, rankEvents_append i j r _ _ _ _ _ rfl, e]
  simp [hb]

omit [DecidableEq C] in
/-- The colours at the two positions decide positivity. -/
theorem isPositiveAt_congr {a : ℕ} {y y' : Fin k → C}
    (h : ∀ p : Fin k, (p : ℕ) = a ∨ (p : ℕ) = a + 1 → y p = y' p) :
    IsPositiveAt i j a y ↔ IsPositiveAt i j a y' := by
  refine exists_congr fun ha => ?_
  rw [h _ (.inl rfl), h _ (.inr rfl)]

omit [DecidableEq C] in
/-- Changes at distant letters commute. -/
theorem crossLevel_comm {a a' : ℕ} (h : a + 1 < a' ∨ a' + 1 < a) (b b' : Bool) (z : Fin k → C) :
    crossLevel a b (crossLevel a' b' z) = crossLevel a' b' (crossLevel a b z) := by
  unfold crossLevel
  split_ifs <;> try rfl
  rename_i h₁ _ h₂ _
  refine funext fun p => congrArg z ?_
  simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
  split_ifs <;> omega

omit [DecidableEq C] in
/-- A change at a letter commutes with distant letters. -/
theorem bottomLevel_crossLevel {a : ℕ} (b : Bool) : ∀ (M : List ℕ),
    (∀ x ∈ M, a + 1 < x ∨ x + 1 < a) → ∀ (z : Fin k → C) (bs : List Bool),
      bottomLevel M (crossLevel a b z) bs = crossLevel a b (bottomLevel M z bs)
  | [], _, _, _ => rfl
  | x :: M, h, z, bs => by
    rw [bottomLevel, bottomLevel, crossLevel_comm (h x (List.mem_cons_self ..)).symm,
      bottomLevel_crossLevel b M fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- A letter moves past distant ones. -/
theorem levelEvents_shift {a : ℕ} (ha : a + 1 < k) (l : α) (b : Bool) (hij : i ≠ j) :
    ∀ (M : List (ℕ × α)) (A : List (ℕ × α)) (bA bM : List Bool),
      bA.length = A.length → bM.length = M.length →
      (∀ x ∈ M, x.1 + 1 < k ∧ (a + 1 < x.1 ∨ x.1 + 1 < a)) →
        levelEvents i j (A ++ (a, l) :: (M ++ B)) y (bA ++ b :: (bM ++ bB)) =
          levelEvents i j (A ++ M ++ (a, l) :: B) y (bA ++ bM ++ b :: bB)
  | [], A, bA, bM, _, hM, _ => by
    obtain rfl : bM = [] := List.length_eq_zero_iff.1 hM
    simp
  | x :: M, A, bA, [], _, hM, _ => by simp at hM
  | x :: M, A, bA, b' :: bM, hA, hM, h => by
    obtain ⟨hx, hax⟩ := h x (List.mem_cons_self ..)
    have := levelEvents_shift ha l b hij M (A ++ [x]) (bA ++ [b']) bM
      (by simp [hA]) (Nat.succ.inj hM) fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    rw [← this]
    exact (levelEvents_exchange i j (A := A) (B := M ++ B) (bA := bA) (bB := bM ++ bB) (y := y)
      hax ha hx l x.2 b b' hA hij).symm

/-- **A letter split in two round distant ones.** -/
theorem levelEvents_split_far {a : ℕ} (ha : a + 1 < k) {l : α} {l₁ l₂ : β}
    {M : List (ℕ × α)} {bM : List Bool} (hA : bA.length = A.length) (hM : bM.length = M.length)
    (hfar : ∀ x ∈ M, x.1 + 1 < k ∧ (a + 1 < x.1 ∨ x.1 + 1 < a))
    (hρ : ∀ x ∈ A ++ (M ++ B), ∀ b, ρ (x.2, b) = (f x.2, b))
    (hl : ρ (l, false) = (l₁, false)) (hl' : ρ (l, true) = (l₂, true)) (b b' : Bool)
    (hij : i ≠ j) :
    ∃ P Q, levelEvents i j (A ++ (a, l) :: (M ++ B)) y (bA ++ xor b b' :: (bM ++ bB)) = P ++ Q ∧
      levelEvents i j ((A.map fun x => (x.1, f x.2)) ++ (a, l₁) ::
          ((M.map fun x => (x.1, f x.2)) ++ (a, l₂) :: B.map fun x => (x.1, f x.2))) y
          (bA ++ b :: (bM ++ b' :: bB)) =
        mapEvents ρ P ++
          (if IsPositiveAt i j a (crossLevel a b
              (bottomLevel ((A ++ M).map Prod.fst) y (bA ++ bM))) then
            [(true, l₁, true), (false, l₂, false)] else []) ++ mapEvents ρ Q := by
  obtain ⟨P, Q, h₁, h₂⟩ := levelEvents_split i j f (A := A ++ M) (B := B) (bA := bA ++ bM)
    (bB := bB) (y := y) ha (by simp [hA, hM])
    (fun x hx => hρ x (by simpa [List.append_assoc] using hx))
    hl hl' b b' hij
  refine ⟨P, Q, ?_, ?_⟩
  · rw [levelEvents_shift i j ha l _ hij M A bA bM hA hM hfar]
    exact h₁
  · rw [levelEvents_shift i j ha l₁ b hij (M.map fun x => (x.1, f x.2))
      (A.map fun x => (x.1, f x.2)) bA bM (by simpa using hA) (by simpa using hM)
      (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact hfar u hu)
      (B := (a, l₂) :: B.map fun x => (x.1, f x.2)) (bB := b' :: bB)]
    rw [← List.map_append]
    exact h₂

end Vinyl

namespace Vinyl

variable {k : ℕ} {K : Type*} [DecidableEq K]

/-- The present letters before and after one that is absent in the one pattern and present in the
other, and the level at it. -/
theorem exists_split_choicesOf : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd wd' : Fin n → Bool) (c : Fin n)
    (a : Fin (n + 1) → Fin k → K), (∀ d, d ≠ c → wd' d = wd d) → wd c = false → wd' c = true →
    (∀ d, pos d + 1 < k) → (∀ d, IsStep pos wd d (a d.castSucc) (a d.succ)) →
    ∃ A B : List (Fin n), (List.finRange n).filter wd = A ++ B ∧
      (List.finRange n).filter wd' = A ++ c :: B ∧
      bottomLevel (A.map pos) (a 0) (A.map fun d => decide (a d.succ ≠ a d.castSucc)) =
        a c.castSucc
  | n + 1, pos, wd, wd', c, a, hoff, hc, hc', hp, ha => by
    obtain rfl | ⟨c, rfl⟩ := c.eq_zero_or_eq_succ
    · refine ⟨[], (List.finRange (n + 1)).filter wd, rfl, ?_, rfl⟩
      rw [filter_finRange_succ wd', filter_finRange_succ wd, if_pos hc', hc]
      simp [funext fun d : Fin n => hoff d.succ (Fin.succ_ne_zero d)]
    · have h₀ : wd' 0 = wd 0 := hoff 0 (Fin.succ_ne_zero c).symm
      obtain ⟨A, B, hA, hA', hlev⟩ := exists_split_choicesOf (fun d => pos d.succ)
        (fun d => wd d.succ) (fun d => wd' d.succ) c (fun l => a l.succ)
        (fun d hd => hoff d.succ fun e => hd (Fin.succ_injective _ e)) hc hc' (fun d => hp d.succ)
        fun d => ha d.succ
      refine ⟨(if wd 0 then [0] else []) ++ A.map Fin.succ, B.map Fin.succ, ?_, ?_, ?_⟩
      · rw [filter_finRange_succ, hA]
        cases wd 0 <;> simp
      · rw [filter_finRange_succ, h₀, hA']
        cases wd 0 <;> simp
      · simp only [Fin.succ_zero_eq_one] at hlev
        cases hw : wd 0
        · have h₁ : a 1 = a 0 := by simpa [IsStep, hw] using ha 0
          simpa [Function.comp_def, ← h₁] using hlev
        · have h₁ := (ha 0).eq_crossLevel (hp 0) hw
          simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h₁
          simp only [if_true, List.singleton_append, List.map_cons, bottomLevel, List.headD_cons,
            List.tail_cons, List.map_map, Function.comp_def, Fin.castSucc_succ]
          simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, ← h₁]
          exact hlev

end Vinyl

end GlFoam
