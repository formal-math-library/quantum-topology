import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutExistence

/-!
# Closing pairs of ends of a tangle

A tangle whose lower ends come in pairs is closed at one of them by a little arc. This makes a
closed component if and only if a string joins the two ends of the pair.

## Main definitions and results

* `FurtherTheory.closeAt`: the little arc under a pair.
* `FurtherTheory.noCircles_closeAt_comp_iff`: when closing a pair makes no closed component.
* `FurtherTheory.IsCut`: the strings of a tangle join the two ends of each pair.
-/

open Set Lyubashenko CategoryTheory MonoidalCategory TangleB

namespace FurtherTheory

/-! ### Colours of pairs of ends -/

section PairColours

variable {S S' : Type*}

/-- The colours of `m` pairs of ends, from left to right. -/
def pairColours : ℕ → (ℕ → Bool → S) → List S
  | 0, _ => []
  | m + 1, c => c 0 false :: c 0 true :: pairColours m fun i => c (i + 1)

theorem length_pairColours : ∀ (m : ℕ) (c : ℕ → Bool → S),
    (pairColours m c).length = (cutWord m).length
  | 0, _ => rfl
  | m + 1, c => by simp [pairColours, cutWord, length_pairColours m]

theorem exists_pairColours [Nonempty S] : ∀ (m : ℕ) {α : List S},
    α.length = (cutWord m).length → ∃ c, α = pairColours m c
  | 0, α, h => by
    obtain ⟨d⟩ := ‹Nonempty S›
    exact ⟨fun _ _ => d, List.length_eq_zero_iff.1 h⟩
  | m + 1, α, h => by
    obtain ⟨x, α, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    obtain ⟨y, α, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj h)
    obtain ⟨c, rfl⟩ := exists_pairColours m (Nat.succ.inj (Nat.succ.inj h))
    exact ⟨fun i b => match i with
      | 0 => cond b y x
      | i + 1 => c i b, rfl⟩

theorem map_pairColours (f : S → S') : ∀ (m : ℕ) (c : ℕ → Bool → S),
    (pairColours m c).map f = pairColours m fun i b => f (c i b)
  | 0, _ => rfl
  | m + 1, c => by simp [pairColours, map_pairColours f m]

theorem mem_pairColours {x : S} : ∀ {m : ℕ} {c : ℕ → Bool → S},
    x ∈ pairColours m c ↔ ∃ i < m, ∃ b, c i b = x
  | 0, _ => by simp [pairColours]
  | m + 1, c => by
    simp only [pairColours, List.mem_cons, mem_pairColours (m := m)]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, b, rfl⟩)
      · exact ⟨0, by omega, false, rfl⟩
      · exact ⟨0, by omega, true, rfl⟩
      · exact ⟨i + 1, by omega, b, rfl⟩
    · rintro ⟨_ | i, hi, b, rfl⟩
      · cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, by omega, b, rfl⟩)

theorem pairColours_eq_iff : ∀ {m : ℕ} {c c' : ℕ → Bool → S},
    pairColours m c = pairColours m c' ↔ ∀ i < m, ∀ b, c i b = c' i b
  | 0, _, _ => by simp [pairColours]
  | m + 1, c, c' => by
    simp only [pairColours, List.cons.injEq, pairColours_eq_iff (m := m)]
    constructor
    · rintro ⟨h₁, h₂, h⟩ (_ | i) hi b
      · cases b
        · exact h₁
        · exact h₂
      · exact h i (by omega) b
    · exact fun h => ⟨h 0 (by omega) false, h 0 (by omega) true,
        fun i hi b => h (i + 1) (by omega) b⟩

theorem eq_of_nodup_pairColours : ∀ {m : ℕ} {c : ℕ → Bool → S}, (pairColours m c).Nodup →
    ∀ {i j : ℕ} {b b' : Bool}, i < m → j < m → c i b = c j b' → i = j ∧ b = b'
  | 0, _, _, _, _, _, _, hi, _, _ => absurd hi (by omega)
  | m + 1, c, h, i, j, b, b', hi, hj, e => by
    simp only [pairColours, List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
    have hm : ∀ (k : ℕ) (b b' : Bool), k + 1 < m + 1 → c 0 b ≠ c (k + 1) b' := by
      intro k b b' hk e
      have : c 0 b ∈ pairColours m fun i => c (i + 1) :=
        mem_pairColours.2 ⟨k, by omega, b', e.symm⟩
      cases b
      · exact h₂ this
      · exact h₃ this
    rcases i with _ | i <;> rcases j with _ | j
    · refine ⟨rfl, ?_⟩
      cases b <;> cases b'
      · rfl
      · exact absurd e h₁
      · exact absurd e.symm h₁
      · rfl
    · exact absurd e (hm j b b' hj)
    · exact absurd e.symm (hm i b' b hi)
    · obtain ⟨rfl, rfl⟩ := eq_of_nodup_pairColours h₄ (by omega) (by omega) e
      exact ⟨rfl, rfl⟩

end PairColours

/-- The letters of the word of `m` pairs. -/
theorem pairColours_snd : ∀ m : ℕ, (pairColours m fun _ b => b) = cutWord m
  | 0 => rfl
  | m + 1 => congrArg (fun l => false :: true :: l) (pairColours_snd m)

/-- **The strings of a tangle without upper ends.** Every end of the pairs has an opposite end, of
which the sign is the other one, and the admitted colours are those that are equal at opposite
ends. -/
theorem exists_opposite {m : ℕ} (T : FramedHom (cutWord m) []) :
    ∃ o : ℕ × Bool → ℕ × Bool, (∀ e, e.1 < m → (o e).1 < m ∧ (o e).2 = !e.2 ∧ o (o e) = e) ∧
      ∀ {S : Type} [Nonempty S] (c : ℕ → Bool → S), T.Admits (pairColours m c) [] ↔
        ∀ e : ℕ × Bool, e.1 < m → c (o e).1 (o e).2 = c e.1 e.2 := by
  classical
  obtain ⟨a, k, T₀, hT⟩ := T.exists_isClassOf
  have htop : T₀.toTangleB.faceEnds true = [] := by
    have h : T₀.toTangleB.faceWord true = [] := hT.1.2
    rwa [← T₀.ptWord_map_snd (fun _ => ()) true, List.map_eq_nil_iff, TangleB.ptWord,
      List.map_eq_nil_iff] at h
  have hall : ∀ e, e ∈ T₀.toTangleB.faceEnds false := fun e => by
    by_contra hne
    have : e ∈ T₀.toTangleB.faceEnds true := by
      rw [TangleB.mem_faceEnds] at hne ⊢
      tauto
    simp [htop] at this
  have hlen : (T₀.toTangleB.faceEnds false).length = (cutWord m).length := by
    have h : T₀.toTangleB.faceWord false = cutWord m := hT.1.1
    rw [← h, ← T₀.ptWord_map_snd (fun _ => ()) false, List.length_map, TangleB.ptWord,
      List.length_map]
  have hnd : (T₀.toTangleB.faceEnds false).Nodup :=
    (T₀.toTangleB.pairwise_faceEnds false).imp fun {x y} h (e : x = y) =>
      absurd (e ▸ h) (lt_irrefl _)
  rcases m with _ | m
  · refine ⟨id, fun e he => absurd he (by simp), fun {S} _ c => ⟨fun _ e he => absurd he (by simp),
      fun _ => ?_⟩⟩
    rw [hT.admits_iff, admits_iff_exists_colWord]
    have h0 : T₀.toTangleB.faceEnds false = [] := List.length_eq_zero_iff.1 hlen
    exact ⟨fun i => Classical.arbitrary S, by simp [colWord, h0, pairColours],
      by simp [colWord, htop]⟩
  have : Nonempty (Fin a × Bool) := by
    by_contra h
    have h0 : T₀.toTangleB.faceEnds false = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun e _ => h ⟨e⟩
    rw [h0] at hlen
    simp [cutWord] at hlen
  obtain ⟨E, hE⟩ := exists_pairColours (m + 1) hlen
  have hE' : ∀ x : Fin a × Bool, ∃ e : ℕ × Bool, e.1 < m + 1 ∧ E e.1 e.2 = x := fun x => by
    obtain ⟨i, hi, b, h⟩ := mem_pairColours.1 (hE ▸ hall x)
    exact ⟨(i, b), hi, h⟩
  have hinj : ∀ e e' : ℕ × Bool, e.1 < m + 1 → e'.1 < m + 1 → E e.1 e.2 = E e'.1 e'.2 → e = e' :=
    fun e e' he he' h => Prod.ext_iff.2 (eq_of_nodup_pairColours (hE ▸ hnd) he he' h)
  have hsign : ∀ i < m + 1, ∀ b, (E i b).2 = b := by
    have h : T₀.toTangleB.faceWord false = cutWord (m + 1) := hT.1.1
    rw [← pairColours_snd, ← T₀.ptWord_map_snd (fun _ => ()) false, TangleB.ptWord, hE,
      map_pairColours, map_pairColours, pairColours_eq_iff] at h
    intro i hi b
    have hb : ¬ T₀.toTangleB.IsTopEnd (E i b) := by
      have := hE ▸ mem_pairColours.2 ⟨i, hi, b, rfl⟩
      rw [TangleB.mem_faceEnds] at this
      simpa using this
    simpa [TangleB.endSign, hb] using h i hi b
  choose q hq₁ hq₂ using hE'
  refine ⟨fun e => q ((E e.1 e.2).1, !(E e.1 e.2).2), fun e he => ⟨hq₁ _, ?_, ?_⟩,
    fun {S} _ c => ?_⟩
  · have h := congrArg Prod.snd (hq₂ ((E e.1 e.2).1, !(E e.1 e.2).2))
    rw [hsign _ (hq₁ _)] at h
    exact h.trans (congrArg not (hsign _ he _))
  · refine hinj _ _ (hq₁ _) he ?_
    simp only [hq₂, Bool.not_not]
  · rw [hT.admits_iff, admits_iff_exists_colWord]
    have hmap : ∀ col : Fin a → S, (T₀.colWord col false).map Prod.fst =
        pairColours (m + 1) fun i b => col (E i b).1 := fun col => by
      rw [colWord, List.map_map, hE, map_pairColours]
      rfl
    simp only [hmap, pairColours_eq_iff]
    constructor
    · rintro ⟨col, h, -⟩ e he
      rw [← h _ (hq₁ _), ← h _ he, hq₂]
    · intro h
      refine ⟨fun i => c (q (i, false)).1 (q (i, false)).2, fun i hi b => ?_,
        by simp [colWord, htop]⟩
      have hi' : (i, b).1 < m + 1 := hi
      rcases hb : (E i b).2 with _ | _
      · have : q ((E i b).1, false) = (i, b) := hinj _ _ (hq₁ _) hi' ((hq₂ _).trans
          (Prod.ext rfl hb.symm))
        show c (q ((E i b).1, false)).1 (q ((E i b).1, false)).2 = c i b
        rw [this]
      · have := h (i, b) hi'
        simp only [hb, Bool.not_true] at this
        exact this

/-! ### Closing a pair of ends -/

/-- The little arc under the pair of ends of number `i`. -/
noncomputable def closeAt : ℕ → (m : ℕ) → FramedHom (cutWord m) (cutWord (m + 1))
  | 0, m =>
    FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands (cutWord m))
  | _ + 1, 0 => FramedHom.cup false
  | i + 1, m + 1 => FramedHom.stacking.tensor (FramedHom.strands [false, true]) (closeAt i m)

/-- The colours of pairs of ends with one more pair of number `i`. -/
def insertPair {S : Type*} (i : ℕ) (x : S) (c : ℕ → Bool → S) : ℕ → Bool → S :=
  fun j b => if j < i then c j b else if j = i then x else c (j - 1) b

theorem admits_closeAt {S : Type*} [Nonempty S] : ∀ {i m : ℕ}, i ≤ m → ∀ {α β : List S},
    (closeAt i m).Admits α β ↔ ∃ c x, α = pairColours m c ∧
      β = pairColours (m + 1) (insertPair i x c)
  | 0, m, _, α, β => by
    have hcup : ∀ {α β : List S}, (FramedHom.cup false).Admits α β ↔ ∃ x, α = [] ∧ β = [x, x] :=
      (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_cup_iff false)
    refine (FramedHom.stacking.admits_tensor_iff (FramedHom.cup false)
      (FramedHom.strands (cutWord m))).trans ?_
    constructor
    · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
      obtain ⟨x, rfl, rfl⟩ := hcup.1 h₁
      obtain ⟨rfl, h⟩ := (FramedHom.admits_strands_iff _).1 h₂
      obtain ⟨c, rfl⟩ := exists_pairColours m h
      exact ⟨c, x, rfl, rfl⟩
    · rintro ⟨c, x, rfl, rfl⟩
      exact ⟨[], pairColours m c, [x, x], pairColours m c, rfl, rfl, hcup.2 ⟨x, rfl, rfl⟩,
        (FramedHom.admits_strands_iff _).2 ⟨rfl, length_pairColours m c⟩⟩
  | i + 1, m + 1, h, α, β => by
    refine (FramedHom.stacking.admits_tensor_iff (FramedHom.strands [false, true])
      (closeAt i m)).trans ?_
    have key : ∀ (x : S) (c : ℕ → Bool → S), (fun j => insertPair (i + 1) x c (j + 1)) =
        insertPair i x fun j => c (j + 1) := fun x c => by
      funext j b
      simp only [insertPair]
      rcases lt_trichotomy j i with hj | rfl | hj
      · rw [if_pos (by omega), if_pos hj]
      · simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]
    constructor
    · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩
      obtain ⟨rfl, h₃⟩ := (FramedHom.admits_strands_iff _).1 h₁
      obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 h₃
      obtain ⟨c, x, rfl, rfl⟩ := (admits_closeAt (by omega)).1 h₂
      let c' : ℕ → Bool → S := fun j b => match j with
        | 0 => cond b z y
        | j + 1 => c j b
      exact ⟨c', x, rfl, congrArg (fun d => y :: z :: pairColours (m + 1) d) (key x c').symm⟩
    · rintro ⟨c, x, rfl, rfl⟩
      exact ⟨[c 0 false, c 0 true], pairColours m fun j => c (j + 1), [c 0 false, c 0 true],
        pairColours (m + 1) (insertPair i x fun j => c (j + 1)), rfl,
        congrArg (fun c' => c 0 false :: c 0 true :: pairColours (m + 1) c') (key x c),
        (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩,
        (admits_closeAt (by omega)).2 ⟨_, x, rfl, rfl⟩⟩

theorem noCircles_closeAt : ∀ i m : ℕ, (closeAt i m).NoCircles
  | 0, _ => noCircles_tensor ⟨_, FramedTangleB.cup false, FramedHom.isClassOf_mk _ _⟩
      ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩
  | _ + 1, 0 => ⟨_, FramedTangleB.cup false, FramedHom.isClassOf_mk _ _⟩
  | i + 1, m + 1 => noCircles_tensor ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩
      (noCircles_closeAt i m)

/-! ### Pairs whose ends are joined -/

section Loops

variable {m : ℕ}

/-- In the tangle `T` the two ends of the pair `i` are joined by a string, said with colours. -/
def IsLoop (T : FramedHom (cutWord m) []) (i : ℕ) : Prop :=
  ∀ c : ℕ → Bool → Bool, T.Admits (pairColours m c) ([] : List Bool) → c i false = c i true

/-- When the pair `i` of the tangle `T` is closed, the two ends of the pair `j` are joined by a
string, said with colours. -/
def Follows (T : FramedHom (cutWord m) []) (i j : ℕ) : Prop :=
  ∀ c : ℕ → Bool → Bool, T.Admits (pairColours m c) ([] : List Bool) → c i false = c i true →
    c j false = c j true

theorem insertPair_self {S : Type*} (i : ℕ) (x : S) (c : ℕ → Bool → S) (b : Bool) :
    insertPair i x c i b = x := by
  simp [insertPair]

/-- The two ends of a pair are joined if and only if they are opposite ends. -/
theorem isLoop_iff {T : FramedHom (cutWord m) []} {o : ℕ × Bool → ℕ × Bool}
    (ho : ∀ e, e.1 < m → (o e).1 < m ∧ (o e).2 = !e.2 ∧ o (o e) = e)
    (hA : ∀ c : ℕ → Bool → Bool, T.Admits (pairColours m c) ([] : List Bool) ↔
      ∀ e : ℕ × Bool, e.1 < m → c (o e).1 (o e).2 = c e.1 e.2) {i : ℕ} (hi : i < m) :
    IsLoop T i ↔ o (i, false) = (i, true) := by
  classical
  constructor
  · intro h
    have h₂ := (ho (i, false) hi).2.2
    have := h (fun j b => decide ((j, b) = (i, false) ∨ (j, b) = o (i, false))) ((hA _).2 ?_)
    · rw [eq_comm, decide_eq_true (Or.inl rfl), decide_eq_true_iff] at this
      exact (this.resolve_left fun h => Bool.noConfusion (congrArg Prod.snd h)).symm
    · intro e he
      have h₁ := (ho e he).2.2
      simp only [Prod.mk.eta, decide_eq_decide]
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [← h, h₁])
        · exact Or.inl (by rw [← h₁, h, h₂])
      · rintro (rfl | h)
        · exact Or.inr rfl
        · exact Or.inl (by rw [h, h₂])
  · intro h c hc
    have := (hA c).1 hc (i, false) hi
    rw [h] at this
    exact this.symm

/-- **Closing a pair of ends** makes no closed component if and only if the two ends are not
joined. -/
theorem noCircles_closeAt_comp_iff {T : FramedHom (cutWord (m + 1)) []} (hT : T.NoCircles) {i : ℕ}
    (hi : i ≤ m) : (FramedHom.stacking.comp (closeAt i m) T).NoCircles ↔ ¬ IsLoop T i := by
  obtain ⟨o, ho, hA⟩ := exists_opposite T
  have hi' := Nat.lt_succ_of_le hi
  rw [isLoop_iff ho (hA (S := Bool)) hi']
  constructor
  · intro hN h
    have h₁ : o (i, true) = (i, false) := by
      rw [← h]
      exact (ho (i, false) hi').2.2
    have h₂ : ∀ b, (o (i, b)).1 = i := fun b => by cases b <;> simp [h, h₁]
    have h₃ : ∀ e : ℕ × Bool, e.1 < m + 1 → ((o e).1 = i ↔ e.1 = i) := by
      intro e he
      constructor
      · intro h'
        rw [← (ho e he).2.2, ← h₂ (o e).2, ← h', Prod.mk.eta]
      · rintro rfl
        exact h₂ e.2
    have key : ∀ x : Bool, T.Admits (pairColours (m + 1) (insertPair i x fun _ _ => false)) [] := by
      refine fun x => (hA _).2 fun e he => ?_
      simp only [insertPair, h₃ e he]
      by_cases he' : e.1 = i
      · rw [if_pos he', if_neg (by rw [(h₃ e he).2 he']; exact lt_irrefl _),
          if_neg (by rw [he']; exact lt_irrefl _)]
      · rw [if_neg he', ite_self, ite_self]
    have := FramedHom.stacking.admits_comp_mid_unique hN
      ((admits_closeAt hi).2 ⟨fun _ _ => false, false, rfl, rfl⟩) (key false)
      ((admits_closeAt hi).2 ⟨fun _ _ => false, true, rfl, rfl⟩) (key true)
    have := pairColours_eq_iff.1 this i hi' true
    simp [insertPair_self] at this
  · intro h
    refine FramedHom.stacking.noCircles_comp_of_mid_unique (noCircles_closeAt i m) hT ?_
    intro α γ β β' h₁ h₂ h₁' h₂'
    obtain rfl : γ = [] := List.length_eq_zero_iff.1 h₂.length_eq.2
    obtain ⟨c, x, rfl, rfl⟩ := (admits_closeAt hi).1 h₁
    obtain ⟨c', y, e, rfl⟩ := (admits_closeAt hi).1 h₁'
    rw [pairColours_eq_iff] at e
    have hne : ∀ j < m + 1, j ≠ i → ∀ b, insertPair i x c j b = insertPair i y c' j b := by
      intro j hj hji b
      simp only [insertPair, if_neg hji]
      split_ifs
      · exact e j (by omega) b
      · exact e (j - 1) (by omega) b
    have hxy : x = y := by
      have e₁ := (hA _).1 h₂ (i, false) hi'
      have e₂ := (hA _).1 h₂' (i, false) hi'
      have hji : (o (i, false)).1 ≠ i := by
        intro h'
        rcases hb : (o (i, false)).2 with _ | _
        · exact absurd (hb.symm.trans (ho (i, false) hi').2.1) (by simp)
        · exact h (Prod.ext h' hb)
      rw [hne _ (ho (i, false) hi').1 hji, e₂] at e₁
      simpa [insertPair_self] using e₁.symm
    subst hxy
    refine pairColours_eq_iff.2 fun j hj b => ?_
    by_cases hji : j = i
    · rw [hji, insertPair_self, insertPair_self]
    · exact hne j hj hji b

/-- The colours of the pairs but the pair `i`. -/
def removePair {S : Type*} (i : ℕ) (c : ℕ → Bool → S) : ℕ → Bool → S :=
  fun j b => if j < i then c j b else c (j + 1) b

theorem admits_closeAt_comp {S : Type} [Nonempty S] {T : FramedHom (cutWord (m + 1)) []} {i : ℕ}
    (hi : i ≤ m) {c : ℕ → Bool → S} :
    (FramedHom.stacking.comp (closeAt i m) T).Admits (pairColours m c) ([] : List S) ↔
      ∃ x, T.Admits (pairColours (m + 1) (insertPair i x c)) ([] : List S) := by
  rw [FramedHom.stacking.admits_comp_iff]
  constructor
  · rintro ⟨β, h₁, h₂⟩
    obtain ⟨c', x, e, rfl⟩ := (admits_closeAt hi).1 h₁
    refine ⟨x, ?_⟩
    rw [pairColours_eq_iff] at e
    rwa [pairColours_eq_iff.2 fun j hj b => ?_]
    simp only [insertPair]
    split_ifs
    · exact e j (by omega) b
    · rfl
    · exact e (j - 1) (by omega) b
  · rintro ⟨x, h⟩
    exact ⟨_, (admits_closeAt hi).2 ⟨c, x, rfl, rfl⟩, h⟩

/-- The pair `j` of the tangle with the pair `i` closed has joined ends if and only if they are
joined when the pair `i` is closed. -/
theorem isLoop_closeAt_comp_iff {T : FramedHom (cutWord (m + 1)) []} {i j : ℕ} (hi : i ≤ m) :
    IsLoop (FramedHom.stacking.comp (closeAt i m) T) j ↔
      Follows T i (if j < i then j else j + 1) := by
  constructor
  · intro h c hc hci
    have e : insertPair i (c i false) (removePair i c) = c := by
      funext k b
      simp only [insertPair, removePair]
      split_ifs with h₁ h₂ h₃
      · rfl
      · subst h₂
        cases b
        · rfl
        · exact hci
      · omega
      · rw [Nat.sub_add_cancel (by omega)]
    have := h (removePair i c) ((admits_closeAt_comp hi).2 ⟨c i false, by rwa [e]⟩)
    simp only [removePair] at this
    split_ifs at this ⊢ <;> exact this
  · intro h c hc
    obtain ⟨x, hx⟩ := (admits_closeAt_comp hi).1 hc
    have := h _ hx (by rw [insertPair_self, insertPair_self])
    split_ifs at this with hj
    · simpa [insertPair, hj] using this
    · simpa [insertPair, show ¬ j + 1 < i by omega, show j + 1 ≠ i by omega] using this

end Loops

/-! ### Tangles whose strings join the two ends of each pair -/

/-- The tangle `f` has no closed component and its strings join the two ends of each pair. -/
def IsCut {m : ℕ} (f : FramedHom (cutWord m) []) : Prop :=
  f.NoCircles ∧ f.Admits ((endLabels m).map Fin.val) ([] : List ℕ)

theorem map_endLabels_eq_pairColours {S : Type*} : ∀ (m : ℕ) (g : ℕ → S),
    ((endLabels m).map fun a => g a.val) = pairColours m fun i _ => g i
  | 0, _ => rfl
  | m + 1, g => by
    rw [pairColours, ← map_endLabels_eq_pairColours m fun i => g (i + 1)]
    simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]

theorem isCut_iff {m : ℕ} {f : FramedHom (cutWord m) []} :
    IsCut f ↔ f.NoCircles ∧ ∀ i < m, IsLoop f i := by
  obtain ⟨o, ho, hA⟩ := exists_opposite f
  refine and_congr Iff.rfl ?_
  rw [show (endLabels m).map Fin.val = pairColours m fun i _ => i from
    map_endLabels_eq_pairColours m id, hA]
  constructor
  · intro h i hi
    refine (isLoop_iff ho hA hi).2 (Prod.ext (h (i, false) hi) ?_)
    rcases hb : (o (i, false)).2 with _ | _
    · exact absurd (hb.symm.trans (ho (i, false) hi).2.1) (by simp)
    · rfl
  · rintro h ⟨i, b⟩ hi
    have := (isLoop_iff ho hA hi).1 (h i hi)
    cases b
    · rw [this]
    · have h' := (ho (i, false) hi).2.2
      rw [this] at h'
      rw [h']

/-- Two pairs may be closed in either order. -/
theorem closeAt_comp_closeAt : ∀ {i j m : ℕ}, i ≤ j → j ≤ m →
    FramedHom.stacking.comp (closeAt j m) (closeAt i (m + 1)) =
      FramedHom.stacking.comp (closeAt i m) (closeAt (j + 1) (m + 1))
  | 0, j, m, _, _ => by
    refine Eq.trans (b := FramedHom.stacking.tensor (FramedHom.cup false) (closeAt j m)) ?_ ?_
    · refine Eq.trans ?_ ((FramedHom.stacking.tensor_comp (FramedHom.strands [])
        (FramedHom.cup false) (closeAt j m) (FramedHom.strands _)).symm.trans ?_)
      · rw [FramedHom.stacking.strands_nil_tensor]
        rfl
      · rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands]
    · refine Eq.trans ?_ (FramedHom.stacking.tensor_comp (FramedHom.cup false)
        (FramedHom.strands _) (FramedHom.strands _) (closeAt j m))
      rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands]
  | i + 1, j + 1, m + 1, hij, hjm => by
    refine (FramedHom.stacking.tensor_comp (FramedHom.strands _) (FramedHom.strands _)
      (closeAt j m) (closeAt i (m + 1))).symm.trans (Eq.trans ?_
        (FramedHom.stacking.tensor_comp (FramedHom.strands _) (FramedHom.strands _)
          (closeAt i m) (closeAt (j + 1) (m + 1))))
    rw [closeAt_comp_closeAt (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hjm)]

/-- Two different pairs of ends, closed one after the other. -/
theorem exists_close_close {m a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1) (hab : a ≠ b)
    (T : FramedHom (cutWord (m + 2)) []) :
    ∃ R : FramedHom (cutWord m) [],
      (∃ b' ≤ m, (if b' < a then b' else b' + 1) = b ∧
        FramedHom.stacking.comp (closeAt b' m)
          (FramedHom.stacking.comp (closeAt a (m + 1)) T) = R) ∧
      ∃ a' ≤ m, (if a' < b then a' else a' + 1) = a ∧
        FramedHom.stacking.comp (closeAt a' m)
          (FramedHom.stacking.comp (closeAt b (m + 1)) T) = R := by
  have key : ∀ {a b : ℕ}, b ≤ m + 1 → a < b →
      FramedHom.stacking.comp (closeAt (b - 1) m) (FramedHom.stacking.comp (closeAt a (m + 1)) T) =
        FramedHom.stacking.comp (closeAt a m)
          (FramedHom.stacking.comp (closeAt b (m + 1)) T) := by
    intro a b hb hab
    have h := closeAt_comp_closeAt (i := a) (j := b - 1) (m := m) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact (FramedHom.stacking.comp_assoc _ _ _).symm.trans
      ((congrArg (FramedHom.stacking.comp · T) h).trans (FramedHom.stacking.comp_assoc _ _ _))
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨_, ⟨b - 1, by omega, by rw [if_neg (by omega)]; omega, rfl⟩,
      a, by omega, if_pos h, (key hb h).symm⟩
  · exact ⟨_, ⟨b, by omega, if_pos h, rfl⟩,
      a - 1, by omega, by rw [if_neg (by omega)]; omega, key ha h⟩

end FurtherTheory
