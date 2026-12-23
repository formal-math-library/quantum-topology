import Canon.Lemmas.TemperleyLieb.Pairing
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Relation

/-!
# The components left by joining pairs of points of a pairing

Join pairs of points of a pairing one after the other, next to a relation `R` that avoids these
points.  The components of the pairing, `R` and the pairs together are the components of the
joined pairing and `R` on the other points, and one component for each join that closes up a
curve.

## Main results

* `TemperleyLiebB.joinRel_iff`: the components away from the joined points.
* `TemperleyLiebB.exists_joinRel_outside`: every point reaches an outside point or a closing pair.
* `TemperleyLiebB.not_joinRel_closes`, `TemperleyLiebB.eq_of_joinRel_closes`: the closed
  components are new and different from each other.
-/

namespace TemperleyLiebB

variable {W : Type*}

/-- The steps along a pairing, a relation and the pairs of a list. -/
def JoinStepRel (σ : W → W) (R : W → W → Prop) (L : List (W × W)) (a b : W) : Prop :=
  σ a = b ∨ R a b ∨ (a, b) ∈ L

/-- Being in one component of a pairing, a relation and the pairs of a list. -/
def JoinRel (σ : W → W) (R : W → W → Prop) (L : List (W × W)) : W → W → Prop :=
  Relation.EqvGen (JoinStepRel σ R L)

variable [DecidableEq W] {σ : W → W} {D : Set W} {R : W → W → Prop} {u v : W}

omit [DecidableEq W] in
/-- A point outside the pairs of a list and the head pair. -/
theorem notMem_pairPoints_cons {y : W × W} {L : List (W × W)} {a : W}
    (h : a ∉ pairPoints (y :: L)) : a ≠ y.1 ∧ a ≠ y.2 ∧ a ∉ pairPoints L :=
  ⟨fun e => h ⟨y, List.mem_cons_self, .inl e⟩, fun e => h ⟨y, List.mem_cons_self, .inr e⟩,
    fun ⟨z, hz, e⟩ => h ⟨z, List.mem_cons_of_mem _ hz, e⟩⟩

omit [DecidableEq W] in
/-- The points of a joinable list avoid the given set. -/
theorem notMem_of_joinable : ∀ (L : List (W × W)) (S : Set W), Joinable S L →
    ∀ w ∈ pairPoints L, w ∉ S := by
  intro L
  induction L with
  | nil => rintro S - w ⟨z, hz, -⟩; exact absurd hz List.not_mem_nil
  | cons y L ih =>
    rintro S ⟨h1, h2, -, h4⟩ w ⟨z, hz, he⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases he with rfl | rfl
      · exact h1
      · exact h2
    · exact fun hS => ih _ h4 w ⟨z, hz, he⟩ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hS))

/-- One join, seen from the other points: the new pairing has the same components. -/
theorem eqvGen_splice_iff (hP : IsPairing σ D) (hu : u ∉ D) (hv : v ∉ D) (huv : u ≠ v)
    {S : W → W → Prop} (hS : ∀ a b, S a b → (a ≠ u ∧ a ≠ v) ∧ b ≠ u ∧ b ≠ v) {a b : W}
    (ha : a ≠ u ∧ a ≠ v) (hb : b ≠ u ∧ b ≠ v) :
    Relation.EqvGen (fun a b => σ a = b ∨ S a b ∨ (a = u ∧ b = v)) a b ↔
      Relation.EqvGen (fun a b => splice σ u v a = b ∨ S a b) a b := by
  obtain ⟨hinv, hfix⟩ := hP
  have hσu : σ u ≠ u := fun e => hu ((hfix _).1 e)
  have hσv : σ v ≠ v := fun e => hv ((hfix _).1 e)
  constructor
  · intro h
    -- send the two joined points to the partner of the first
    let ρ : W → W := fun w => if w = u ∨ w = v then (if σ u = v then u else σ u) else w
    have key : ∀ a b, Relation.EqvGen (fun a b => σ a = b ∨ S a b ∨ (a = u ∧ b = v)) a b →
        Relation.EqvGen (fun a b => splice σ u v a = b ∨ S a b) (ρ a) (ρ b) := fun a b h => by
      induction h with
      | rel a b h =>
        rcases h with h | h | ⟨rfl, rfl⟩
        · subst h
          by_cases he : σ u = v
          · have he' : σ v = u := by rw [← he, hinv]
            by_cases hau : a = u ∨ a = v
            · have : σ a = u ∨ σ a = v := by rcases hau with rfl | rfl <;> simp [he, he']
              simp only [ρ, if_pos hau, if_pos this]
              exact .refl _
            · have hσa : ¬(σ a = u ∨ σ a = v) := by
                rintro (e | e)
                · exact hau (.inr (by rw [← hinv a, e, he]))
                · exact hau (.inl (by rw [← hinv a, e, he']))
              simp only [ρ, if_neg hau, if_neg hσa]
              push Not at hau hσa
              exact .rel _ _ (.inl (splice_of_ne hau.1 hau.2 hσa.1 hσa.2))
          · have hjoin : splice σ u v (σ u) = σ v := by simp [splice, hσu, he, hinv]
            have hσvu : σ v ≠ u := fun e => he (by rw [← e, hinv])
            by_cases hau : a = u
            · subst hau
              simp only [ρ, if_neg he, if_pos (Or.inl rfl),
                if_neg (show ¬(σ a = a ∨ σ a = v) by simp [hσu, he])]
              exact .refl _
            by_cases hav : a = v
            · subst hav
              simp only [ρ, if_neg he, if_pos (Or.inr rfl),
                if_neg (show ¬(σ a = u ∨ σ a = a) by simp [hσv, hσvu])]
              exact .rel _ _ (.inl hjoin)
            by_cases h1 : σ a = u
            · have : a = σ u := by rw [← h1, hinv]
              simp only [ρ, if_neg (not_or.2 ⟨hau, hav⟩)]
              rw [h1, if_pos (Or.inl rfl), if_neg he, this]
              exact .refl _
            by_cases h2 : σ a = v
            · have : a = σ v := by rw [← h2, hinv]
              simp only [ρ, h2, if_neg he, or_true, if_true, if_neg (not_or.2 ⟨hau, hav⟩)]
              exact .symm _ _ (.rel _ _ (.inl (hjoin.trans this.symm)))
            simp only [ρ, if_neg (not_or.2 ⟨hau, hav⟩), if_neg (not_or.2 ⟨h1, h2⟩)]
            exact .rel _ _ (.inl (splice_of_ne hau hav h1 h2))
        · obtain ⟨ha', hb'⟩ := hS a b h
          simp only [ρ, if_neg (not_or.2 ha'), if_neg (not_or.2 hb')]
          exact .rel _ _ (.inr h)
        · simp only [ρ, true_or, or_true, if_true]
          exact .refl _
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    simpa only [ρ, if_neg (not_or.2 ha), if_neg (not_or.2 hb)] using key a b h
  · intro h
    clear ha hb
    induction h with
    | rel a b h =>
      rcases h with h | h
      · subst h
        have huv' : Relation.EqvGen (fun a b => σ a = b ∨ S a b ∨ (a = u ∧ b = v)) u v :=
          .rel _ _ (.inr (.inr ⟨rfl, rfl⟩))
        simp only [splice]
        split_ifs with h1 h2 h3
        · exact .refl _
        · exact ((Relation.EqvGen.rel a u (.inl h2)).trans _ _ _ huv').trans _ _ _
            (.rel v _ (.inl rfl))
        · exact ((Relation.EqvGen.rel a v (.inl h3)).trans _ _ _ (huv'.symm _ _)).trans _ _ _
            (.rel u _ (.inl rfl))
        · exact .rel _ _ (.inl rfl)
      · exact .rel _ _ (.inr (.inl h))
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The components after a first join, seen from the points outside it. -/
theorem joinRel_cons_iff {y : W × W} {L : List (W × W)} (hP : IsPairing σ D)
    (hj : Joinable D (y :: L))
    (hR : ∀ a b, R a b → a ∉ pairPoints (y :: L) ∧ b ∉ pairPoints (y :: L))
    {a b : W} (ha : a ≠ y.1 ∧ a ≠ y.2) (hb : b ≠ y.1 ∧ b ≠ y.2) :
    JoinRel σ R (y :: L) a b ↔ JoinRel (splice σ y.1 y.2) R L a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hj
  have hS : ∀ a b, (R a b ∨ (a, b) ∈ L) → (a ≠ y.1 ∧ a ≠ y.2) ∧ b ≠ y.1 ∧ b ≠ y.2 := by
    rintro p q (h | h)
    · obtain ⟨hp, hq⟩ := hR p q h
      exact ⟨⟨(notMem_pairPoints_cons hp).1, (notMem_pairPoints_cons hp).2.1⟩,
        (notMem_pairPoints_cons hq).1, (notMem_pairPoints_cons hq).2.1⟩
    · have hp := notMem_of_joinable L _ h4 p ⟨(p, q), h, .inl rfl⟩
      have hq := notMem_of_joinable L _ h4 q ⟨(p, q), h, .inr rfl⟩
      simp only [Set.mem_insert_iff, not_or] at hp hq
      exact ⟨⟨hp.1, hp.2.1⟩, hq.1, hq.2.1⟩
  have e : ∀ p q, JoinStepRel σ R (y :: L) p q ↔
      (σ p = q ∨ (R p q ∨ (p, q) ∈ L) ∨ (p = y.1 ∧ q = y.2)) := fun p q => by
    rw [JoinStepRel, List.mem_cons, Prod.ext_iff]
    tauto
  have hfun : JoinStepRel σ R (y :: L) =
      fun p q => σ p = q ∨ (R p q ∨ (p, q) ∈ L) ∨ (p = y.1 ∧ q = y.2) :=
    funext fun p => funext fun q => propext (e p q)
  rw [JoinRel, hfun]
  exact eqvGen_splice_iff hP h1 h2 h3 hS ha hb

/-- **Components away from the joined points.** -/
theorem joinRel_iff (L : List (W × W)) : ∀ (σ : W → W) (k : ℕ) (D : Set W), IsPairing σ D →
    Joinable D L → (∀ a b, R a b → a ∉ pairPoints L ∧ b ∉ pairPoints L) →
    ∀ {a b : W}, a ∉ pairPoints L → b ∉ pairPoints L →
      (JoinRel σ R L a b ↔ JoinRel (L.foldl joinStep (σ, k)).1 R [] a b) := by
  induction L with
  | nil => intro σ k D _ _ _ a b _ _; rfl
  | cons y L ih =>
    intro σ k D hP hj hR a b ha hb
    obtain ⟨ha1, ha2, ha3⟩ := notMem_pairPoints_cons ha
    obtain ⟨hb1, hb2, hb3⟩ := notMem_pairPoints_cons hb
    rw [joinRel_cons_iff hP hj hR ⟨ha1, ha2⟩ ⟨hb1, hb2⟩]
    exact ih _ _ _ (isPairing_splice hP hj.1 hj.2.1 hj.2.2.1) hj.2.2.2
      (fun p q h => ⟨(notMem_pairPoints_cons (hR p q h).1).2.2,
        (notMem_pairPoints_cons (hR p q h).2).2.2⟩) ha3 hb3

/-- The join with number `i` closes up a curve, whose point is `w`. -/
def Closes (σ : W → W) (k : ℕ) (L : List (W × W)) (i : ℕ) (w : W) : Prop :=
  ∃ h : i < L.length, ((L.take i).foldl joinStep (σ, k)).1 (L[i]).1 = (L[i]).2 ∧ w = (L[i]).1

/-- A closing join adds one loop, every other join none. -/
theorem count_take_succ (σ : W → W) (k : ℕ) (L : List (W × W)) {i : ℕ} (h : i < L.length) :
    ((L.take (i + 1)).foldl joinStep (σ, k)).2 = ((L.take i).foldl joinStep (σ, k)).2 +
      if ((L.take i).foldl joinStep (σ, k)).1 (L[i]).1 = (L[i]).2 then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.foldl_cons, List.foldl_nil,
    joinStep_snd]
  split_ifs <;> rfl

omit [DecidableEq W] in
/-- A curve closed by the first join stays by itself. -/
theorem joinRel_head_closed {y : W × W} {L : List (W × W)} (hP : IsPairing σ D)
    (hj : Joinable D (y :: L))
    (hR : ∀ a b, R a b → a ∉ pairPoints (y :: L) ∧ b ∉ pairPoints (y :: L))
    (he : σ y.1 = y.2) {a : W} (ha : JoinRel σ R (y :: L) y.1 a) : a = y.1 ∨ a = y.2 := by
  obtain ⟨hinv, -⟩ := hP
  have he' : σ y.2 = y.1 := by rw [← he, hinv]
  have key : ∀ p q, JoinRel σ R (y :: L) p q → ((p = y.1 ∨ p = y.2) ↔ (q = y.1 ∨ q = y.2)) :=
    fun p q h => by
    induction h with
    | rel p q h =>
      rcases h with h | h | h
      · subst h
        constructor
        · rintro (rfl | rfl) <;> simp [he, he']
        · rintro (e | e)
          · exact .inr (by rw [← hinv p, e, he])
          · exact .inl (by rw [← hinv p, e, he'])
      · obtain ⟨hp, hq⟩ := hR p q h
        obtain ⟨p1, p2, -⟩ := notMem_pairPoints_cons hp
        obtain ⟨q1, q2, -⟩ := notMem_pairPoints_cons hq
        simp [p1, p2, q1, q2]
      · rcases List.mem_cons.1 h with e | h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp
        · have hp := notMem_of_joinable L _ hj.2.2.2 p ⟨(p, q), h, .inl rfl⟩
          have hq := notMem_of_joinable L _ hj.2.2.2 q ⟨(p, q), h, .inr rfl⟩
          simp only [Set.mem_insert_iff, not_or] at hp hq
          simp [hp.1, hp.2.1, hq.1, hq.2.1]
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ ha).1 (.inl rfl)

/-- **Every point reaches an outside point or a closing pair.** -/
theorem exists_joinRel_outside (L : List (W × W)) : ∀ (σ : W → W) (k : ℕ) (D : Set W),
    IsPairing σ D → Joinable D L → (∀ a b, R a b → a ∉ pairPoints L ∧ b ∉ pairPoints L) →
    ∀ w, w ∉ D → (∃ a, a ∉ D ∧ a ∉ pairPoints L ∧ JoinRel σ R L w a) ∨
      ∃ i z, Closes σ k L i z ∧ JoinRel σ R L w z := by
  induction L with
  | nil =>
    intro σ k D _ _ _ w hw
    exact .inl ⟨w, hw, fun ⟨z, hz, _⟩ => absurd hz List.not_mem_nil, .refl _⟩
  | cons y L ih =>
    intro σ k D hP hj hR w hw
    have hP' := isPairing_splice hP hj.1 hj.2.1 hj.2.2.1
    have hR' : ∀ a b, R a b → a ∉ pairPoints L ∧ b ∉ pairPoints L := fun p q h =>
      ⟨(notMem_pairPoints_cons (hR p q h).1).2.2, (notMem_pairPoints_cons (hR p q h).2).2.2⟩
    -- a point outside the first pair
    have step : ∀ w, w ∉ D → w ≠ y.1 → w ≠ y.2 →
        (∃ a, a ∉ D ∧ a ∉ pairPoints (y :: L) ∧ JoinRel σ R (y :: L) w a) ∨
          ∃ i z, Closes σ k (y :: L) i z ∧ JoinRel σ R (y :: L) w z := by
      intro w hw h1 h2
      rcases ih (splice σ y.1 y.2) (joinStep (σ, k) y).2 _ hP' hj.2.2.2 hR' w
          (by simp [hw, h1, h2]) with ⟨a, ha, ha', h⟩ | ⟨i, z, hc, h⟩
      · simp only [Set.mem_insert_iff, not_or] at ha
        refine .inl ⟨a, ha.2.2, ?_, (joinRel_cons_iff hP hj hR ⟨h1, h2⟩ ⟨ha.1, ha.2.1⟩).2 h⟩
        rintro ⟨z, hz, e⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact e.elim ha.1 ha.2.1
        · exact ha' ⟨z, hz, e⟩
      · obtain ⟨hi, hc, rfl⟩ := hc
        have hz := notMem_of_joinable L _ hj.2.2.2 (L[i]).1 ⟨_, List.getElem_mem hi, .inl rfl⟩
        simp only [Set.mem_insert_iff, not_or] at hz
        refine .inr ⟨i + 1, _, ⟨by simpa using hi, ?_, rfl⟩,
          (joinRel_cons_iff hP hj hR ⟨h1, h2⟩ ⟨hz.1, hz.2.1⟩).2 h⟩
        simpa [joinStep] using hc
    by_cases hwy : w = y.1 ∨ w = y.2
    · have hto : JoinRel σ R (y :: L) w y.1 := by
        rcases hwy with rfl | rfl
        · exact .refl _
        · exact .symm _ _ (.rel _ _ (.inr (.inr List.mem_cons_self)))
      by_cases he : σ y.1 = y.2
      · exact .inr ⟨0, y.1, ⟨by simp, by simpa using he, rfl⟩, hto⟩
      · have hd : σ y.1 ∉ D := fun e => by
          have := (hP.2 _).2 e
          rw [hP.1] at this
          exact hj.1 (this ▸ e)
        have hto' : JoinRel σ R (y :: L) w (σ y.1) := hto.trans _ _ _ (.rel _ _ (.inl rfl))
        rcases step (σ y.1) hd (fun e => hj.1 ((hP.2 _).1 e)) he with ⟨a, h1, h2, h⟩ | ⟨i, z, hc, h⟩
        · exact .inl ⟨a, h1, h2, hto'.trans _ _ _ h⟩
        · exact .inr ⟨i, z, hc, hto'.trans _ _ _ h⟩
    · push Not at hwy
      exact step w hw hwy.1 hwy.2

/-- **A closed curve meets no point outside the pairs.** -/
theorem not_joinRel_closes (L : List (W × W)) : ∀ (σ : W → W) (k : ℕ) (D : Set W),
    IsPairing σ D → Joinable D L → (∀ a b, R a b → a ∉ pairPoints L ∧ b ∉ pairPoints L) →
    ∀ i z a, Closes σ k L i z → a ∉ pairPoints L → ¬JoinRel σ R L z a := by
  induction L with
  | nil => intro σ k D _ _ _ i z a ⟨h, _⟩; simp at h
  | cons y L ih =>
    intro σ k D hP hj hR i z a hc ha h
    obtain ⟨hi, hc, rfl⟩ := hc
    obtain ⟨ha1, ha2, ha3⟩ := notMem_pairPoints_cons ha
    cases i with
    | zero =>
      exact (joinRel_head_closed hP hj hR (by simpa using hc) (by simpa using h)).elim ha1 ha2
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have hz := notMem_of_joinable L _ hj.2.2.2 (L[i]).1 ⟨_, List.getElem_mem hi', .inl rfl⟩
      simp only [Set.mem_insert_iff, not_or] at hz
      refine ih _ (joinStep (σ, k) y).2 _ (isPairing_splice hP hj.1 hj.2.1 hj.2.2.1) hj.2.2.2
        (fun p q h => ⟨(notMem_pairPoints_cons (hR p q h).1).2.2,
          (notMem_pairPoints_cons (hR p q h).2).2.2⟩) i _ a
        ⟨hi', by simpa [joinStep] using hc, rfl⟩ ha3
        ((joinRel_cons_iff hP hj hR ⟨hz.1, hz.2.1⟩ ⟨ha1, ha2⟩).1 (by simpa using h))

/-- **Two closed curves are different.** -/
theorem eq_of_joinRel_closes (L : List (W × W)) : ∀ (σ : W → W) (k : ℕ) (D : Set W),
    IsPairing σ D → Joinable D L → (∀ a b, R a b → a ∉ pairPoints L ∧ b ∉ pairPoints L) →
    ∀ i j z z', Closes σ k L i z → Closes σ k L j z' → JoinRel σ R L z z' → i = j := by
  induction L with
  | nil => intro σ k D _ _ _ i j z z' ⟨h, _⟩; simp at h
  | cons y L ih =>
    intro σ k D hP hj hR i j z z' hc hc' h
    obtain ⟨hi, hc, rfl⟩ := hc
    obtain ⟨hj', hc', rfl⟩ := hc'
    have hne : ∀ (l : ℕ) (hl : l < L.length), (L[l]).1 ≠ y.1 ∧ (L[l]).1 ≠ y.2 := fun l hl => by
      have hz := notMem_of_joinable L _ hj.2.2.2 (L[l]).1 ⟨_, List.getElem_mem hl, .inl rfl⟩
      simp only [Set.mem_insert_iff, not_or] at hz
      exact ⟨hz.1, hz.2.1⟩
    match i, j, hi, hj', hc, hc', h with
    | 0, 0, _, _, _, _, _ => rfl
    | 0, j + 1, _, hj', hc, _, h =>
      exact absurd (joinRel_head_closed hP hj hR (by simpa using hc) (by simpa using h))
        (not_or.2 (hne j _))
    | i + 1, 0, hi, _, _, hc', h =>
      have hi' : i < L.length := by simpa using hi
      exact absurd (joinRel_head_closed hP hj hR (by simpa using hc')
          (show JoinRel σ R (y :: L) y.1 L[i].1 from Relation.EqvGen.symm _ _ h))
        (not_or.2 (hne i (by simpa using hi)))
    | i + 1, j + 1, hi, hj', hc, hc', h =>
      have hi' : i < L.length := by simpa using hi
      have hj'' : j < L.length := by simpa using hj'
      refine congrArg (· + 1) (ih _ (joinStep (σ, k) y).2 _
        (isPairing_splice hP hj.1 hj.2.1 hj.2.2.1) hj.2.2.2
        (fun p q h => ⟨(notMem_pairPoints_cons (hR p q h).1).2.2,
          (notMem_pairPoints_cons (hR p q h).2).2.2⟩) i j _ _
        ⟨hi', by simpa [joinStep] using hc, rfl⟩ ⟨hj'', by simpa [joinStep] using hc', rfl⟩
        ((joinRel_cons_iff hP hj hR (hne i hi') (hne j hj'')).1 (by simpa using h)))

end TemperleyLiebB
