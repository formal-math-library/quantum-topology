/-
The braid of the block sum of two grid diagrams.
-/
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Grid.EventBraidWord
import Canon.Lemmas.Grid.EventDiagram
import Canon.Lemmas.Grid.EventState
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.Torsion.BlockSum

/-!
# The braid of a block sum

In the block sum of two diagrams in normal form the top row of the first is the bottom row of the
second.  The columns of the first make their crossings among the lowest strands and those of the
second make theirs among the highest, the two families sharing one strand.  The column on the left
of the second block starts the second word, and the last column ends both words.

## Main results

* `Grid.Events.strands_word_block`: the strands and the crossings of the lists of events.
* `Grid.Diagram.exists_markovEquiv_blockSum`: the braid of the block sum.
-/

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H]

/-- A property of all rows met and of all rows reached is kept along a list. -/
theorem forall_mem_after {P : H → Prop} {A : Finset H} {L : List (H × H)}
    (hA : ∀ y ∈ A, P y) (hL : ∀ e ∈ L, P e.2) : ∀ y ∈ after A L, P y := by
  induction L generalizing A with
  | nil => exact hA
  | cons e L ih =>
    refine ih (fun y hy => ?_) fun e' he' => hL e' (List.mem_cons_of_mem _ he')
    rw [step, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hL e List.mem_cons_self
    · exact hA y (Finset.mem_of_mem_erase hy)

/-- Strands above all events of a list are not touched by it. -/
theorem runs_union_above {A U : Finset H} {L : List (H × H)}
    (hL : ∀ e ∈ L, ∀ u ∈ U, e.1 < u ∧ e.2 < u) (h : Runs A L) :
    Runs (A ∪ U) L ∧ jw (A ∪ U) L = jw A L ∧ after (A ∪ U) L = after A L ∪ U := by
  induction L generalizing A with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have he := hL e List.mem_cons_self
    have hsym : sym (A ∪ U) e = sym A e := by
      have hf : ∀ y, (∀ u ∈ U, y < u) → (A ∪ U).filter (· < y) = A.filter (· < y) := by
        intro y hy
        rw [Finset.filter_union, Finset.filter_eq_empty_iff.2 fun u hu => lt_asymm (hy u hu),
          Finset.union_empty]
      simp only [sym, Finset.filter_erase, hf e.1 fun u hu => (he u hu).1,
        hf e.2 fun u hu => (he u hu).2]
    have hstep : step (A ∪ U) e = step A e ∪ U := by
      ext y
      simp only [step, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, ne_eq]
      have : y ∈ U → ¬ y = e.1 := fun hy hye => ((he y hy).1).ne hye.symm
      tauto
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) h3
    refine ⟨⟨Finset.mem_union_left _ h1, ?_, hstep ▸ ih1⟩, ?_, ?_⟩
    · rw [Finset.mem_union, not_or]
      exact ⟨h2, fun hu => lt_irrefl _ (he e.2 hu).2⟩
    · simp only [jw, hsym, hstep, ih2]
    · rw [after_cons, after_cons, hstep, ih3]

/-- The crossings of a jump moved up by `c`. -/
theorem letters_shift (c p q : ℕ) :
    letters (c + p) (c + q) = (letters p q).map fun a => (c + a.1, a.2) := by
  unfold letters
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]
  split_ifs <;>
    simp only [← List.map_add_range' (a := c), List.map_reverse, List.map_map] <;> rfl

/-- A jump downwards is the jump to a rank in between and the jump from there. -/
theorem letters_trans {p q r : ℕ} (hqr : q ≤ r) (hrp : r ≤ p) :
    letters p q = letters p r ++ letters r q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hqr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hrp
  rw [letters_add_left (q + a) b, letters_add_left q a, Nat.add_assoc, letters_add_left,
    Nat.add_comm a b, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega

/-- Strands below all events of a list shift its crossings and are not touched by it. -/
theorem runs_union_below {A U : Finset H} {L : List (H × H)}
    (hAU : ∀ u ∈ U, ∀ a ∈ A, a < u) (hL : ∀ e ∈ L, ∀ a ∈ A, a < e.1 ∧ a < e.2) (h : Runs U L) :
    Runs (A ∪ U) L ∧
      wordOf (jw (A ∪ U) L) = (wordOf (jw U L)).map (fun a => (A.card + a.1, a.2)) ∧
      after (A ∪ U) L = A ∪ after U L := by
  induction L generalizing U with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have he := hL e List.mem_cons_self
    have hd : ∀ T : Finset H, T ⊆ U → ∀ y, (∀ a ∈ A, a < y) →
        ((A ∪ T).filter (· < y)).card = A.card + (T.filter (· < y)).card := by
      intro T hT y hy
      rw [Finset.filter_union, Finset.filter_true_of_mem hy, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.2 fun a ha ha' =>
        lt_irrefl a (hAU a (hT (Finset.mem_filter.1 ha').1) a ha)
    have herase : (A ∪ U).erase e.1 = A ∪ U.erase e.1 := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (s := A)]
      exact fun ha => lt_irrefl _ (he _ ha).1
    have hstep : step (A ∪ U) e = A ∪ step U e := by
      rw [step, step, herase, Finset.union_insert]
    have hAU' : ∀ u ∈ step U e, ∀ a ∈ A, a < u := by
      intro u hu a ha
      rw [step, Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact (he a ha).2
      · exact hAU u (Finset.mem_of_mem_erase hu) a ha
    obtain ⟨ih1, ih2, ih3⟩ := ih hAU' (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) h3
    refine ⟨⟨Finset.mem_union_right _ h1, ?_, hstep ▸ ih1⟩, ?_, ?_⟩
    · rw [Finset.mem_union, not_or]
      exact ⟨fun ha => lt_irrefl _ (he _ ha).2, h2⟩
    · simp only [wordOf] at ih2
      simp only [jw, wordOf, List.flatMap_cons, List.map_append, hstep, ih2, sym, herase,
        hd U subset_rfl e.1 fun a ha => (he a ha).1,
        hd _ (Finset.erase_subset _ _) e.2 fun a ha => (he a ha).2, letters_shift]
    · rw [after_cons, after_cons, hstep, ih3]

/-- **The block sum of two lists of events.**  The first list lies below `t` and its last event
leaves `t`; the second lies above `t`, its first event leaves `t` and its last one reaches it. -/
theorem strands_word_block {L M : List (H × H)} {t y₁ y₂ T : H}
    (h₁ : Valid (L ++ [(t, y₁)])) (h₂ : Valid (((t, y₂) :: M) ++ [(T, t)]))
    (hE : Valid (L ++ (((t, y₂) :: M) ++ [(T, y₁)])))
    (hle : ∀ y ∈ (L ++ [(t, y₁)]).map Prod.fst, y ≤ t)
    (hge : ∀ y ∈ (((t, y₂) :: M) ++ [(T, t)]).map Prod.fst, t ≤ y) :
    ∃ k w w' : _, strands (L ++ [(t, y₁)]) = k + 1 ∧ word (L ++ [(t, y₁)]) = w ++ w' ∧
      strands (L ++ (((t, y₂) :: M) ++ [(T, y₁)])) + 1 =
        k + 1 + strands (((t, y₂) :: M) ++ [(T, t)]) ∧
      word (L ++ (((t, y₂) :: M) ++ [(T, y₁)])) =
        w ++ (word (((t, y₂) :: M) ++ [(T, t)])).map (fun a => (k + a.1, a.2)) ++ w' := by
  set I₁ := init (L ++ [(t, y₁)]) with hI₁
  set I₂ := init (((t, y₂) :: M) ++ [(T, t)]) with hI₂
  set M' := (t, y₂) :: M with hM'
  have hr₁ := h₁.runs_init
  rw [runs_append] at hr₁
  obtain ⟨hL, htA, hyA, -⟩ := hr₁
  have hr₂ := h₂.runs_init
  rw [runs_append] at hr₂
  obtain ⟨hM, hTB, htB, -⟩ := hr₂
  have ha₁ := h₁.after_init
  rw [after_append, after_cons, after_nil] at ha₁
  have ha₂ := h₂.after_init
  rw [after_append, after_cons, after_nil] at ha₂
  set A := after I₁ L with hA
  set B := after I₂ M' with hB
  simp only [← hI₁, ← hI₂] at hL htA hyA hM hTB htB ha₁ ha₂
  simp only [step] at ha₁ ha₂
  have htI₂ : t ∈ I₂ := hM.1
  have hI₁le : ∀ y ∈ I₁, y ≤ t := fun y hy =>
    hle y (List.mem_toFinset.1 (Finset.mem_filter.1 hy).1)
  have hI₂ge : ∀ y ∈ I₂, t ≤ y := fun y hy =>
    hge y (List.mem_toFinset.1 (Finset.mem_filter.1 hy).1)
  have hsnd₁ : ∀ e ∈ L ++ [(t, y₁)], e.1 ≤ t ∧ e.2 ≤ t := fun e he =>
    ⟨hle _ (List.mem_map_of_mem he), hle _ ((h₁.2.2.1 _).2 (List.mem_map_of_mem he))⟩
  have hsnd₂ : ∀ e ∈ M' ++ [(T, t)], t ≤ e.1 ∧ t ≤ e.2 := fun e he =>
    ⟨hge _ (List.mem_map_of_mem he), hge _ ((h₂.2.2.1 _).2 (List.mem_map_of_mem he))⟩
  have hAle : ∀ y ∈ A, y ≤ t :=
    forall_mem_after hI₁le fun e he => (hsnd₁ e (List.mem_append_left _ he)).2
  have hy₁ : y₁ < t := lt_of_le_of_ne (hsnd₁ (t, y₁) (by simp)).2 (h₁.2.2.2 (t, y₁) (by simp)).symm
  have hAlt : ∀ y ∈ A.erase t, y < t := fun y hy =>
    lt_of_le_of_ne (hAle y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
  have hBge : ∀ y ∈ B, t ≤ y :=
    forall_mem_after hI₂ge fun e he => (hsnd₂ e (List.mem_append_left _ he)).2
  have hTt : t < T := lt_of_le_of_ne (hBge T hTB) (fun e => htB (e ▸ hTB))
  have hBgt : ∀ y ∈ B, t < y := fun y hy => lt_of_le_of_ne (hBge y hy) fun e => htB (e ▸ hy)
  set U := B.erase T with hU
  have hUgt : ∀ y ∈ U, t < y := fun y hy => hBgt y (Finset.mem_of_mem_erase hy)
  obtain ⟨r₁, w₁, a₁⟩ := runs_union_above (U := U) (fun e he u hu =>
    ⟨(hsnd₁ e (List.mem_append_left _ he)).1.trans_lt (hUgt u hu),
      (hsnd₁ e (List.mem_append_left _ he)).2.trans_lt (hUgt u hu)⟩) hL
  obtain ⟨r₂, w₂, a₂⟩ := runs_union_below (A := A.erase t)
    (fun u hu a ha => (hAlt a ha).trans_le (hI₂ge u hu))
    (fun e he a ha => ⟨(hAlt a ha).trans_le (hsnd₂ e (List.mem_append_left _ he)).1,
      (hAlt a ha).trans_le (hsnd₂ e (List.mem_append_left _ he)).2⟩) hM
  rw [← hA] at a₁
  rw [← hB] at a₂
  have hmid : A ∪ U = A.erase t ∪ I₂ := by
    rw [← ha₂, Finset.union_insert, ← Finset.insert_union, Finset.insert_erase htA]
  have hd : ∀ S : Finset H, S ⊆ B → Disjoint (A.erase t) S := fun S hS =>
    Finset.disjoint_left.2 fun a ha ha' => lt_asymm (hAlt a ha) (hBgt a (hS ha'))
  have hinit : init (L ++ (M' ++ [(T, y₁)])) = I₁ ∪ U := by
    refine hE.init_eq_of_runs ?_ fun y hy => ?_
    · rw [runs_append, runs_append]
      refine ⟨r₁, ?_, ?_⟩
      · rw [a₁, hmid]
        exact r₂
      · rw [a₁, hmid, a₂]
        refine ⟨Finset.mem_union_right _ hTB, ?_, trivial⟩
        rw [Finset.mem_union, not_or]
        exact ⟨fun h => hyA (Finset.mem_of_mem_erase h),
          fun h => lt_asymm hy₁ (hBgt _ h)⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, hM']
      rcases Finset.mem_union.1 hy with hy | hy
      · have := List.mem_toFinset.1 (Finset.mem_filter.1 hy).1
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at this
        tauto
      · have hy' : y ∈ I₂ := ha₂ ▸ Finset.mem_insert_of_mem hy
        have := List.mem_toFinset.1 (Finset.mem_filter.1 hy').1
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at this
        tauto
  have hcardA : A.card = I₁.card := hL.card_after
  have hcardB : B.card = I₂.card := hM.card_after
  have hApos : 0 < A.card := Finset.card_pos.2 ⟨t, htA⟩
  have hBpos : 0 < B.card := Finset.card_pos.2 ⟨T, hTB⟩
  refine ⟨(A.erase t).card, wordOf (jw I₁ L), wordOf (jw A [(t, y₁)]), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem htA]
    change I₁.card = _
    omega
  · rw [word, jw_append, ← hI₁, ← hA]
    simp [wordOf]
  · have hdis : Disjoint I₁ U := Finset.disjoint_left.2 fun a ha ha' =>
      (hI₁le a ha).not_gt (hUgt a ha')
    simp only [strands, hinit, ← hI₂]
    rw [Finset.card_union_of_disjoint hdis, hU, Finset.card_erase_of_mem hTB,
      Finset.card_erase_of_mem htA]
    omega
  · rw [word, word, hinit, jw_append, jw_append, ← hI₂, jw_append, ← hB, w₁, a₁, hmid, a₂]
    simp only [wordOf] at w₂ ⊢
    simp only [List.flatMap_append, w₂, List.map_append, jw, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, sym, List.append_assoc]
    congr 2
    have e₁ : ((A.erase t ∪ B).filter (· < T)).card =
        (A.erase t).card + (B.filter (· < T)).card := by
      rw [Finset.filter_union, Finset.filter_true_of_mem fun a ha => (hAlt a ha).trans hTt,
        Finset.card_union_of_disjoint (hd _ (Finset.filter_subset _ _))]
    have e₂ : ((A.erase t ∪ B).erase T).filter (· < y₁) = (A.erase t).filter (· < y₁) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨⟨-, ha | ha⟩, hay⟩
        · exact ⟨ha, hay⟩
        · exact absurd (hay.trans hy₁) (lt_asymm (hBgt a ha))
      · rintro ⟨ha, hay⟩
        exact ⟨⟨fun e => lt_asymm hTt (e ▸ hay.trans hy₁), Or.inl ha⟩, hay⟩
    have e₃ : (A.filter (· < t)).card = (A.erase t).card := by
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, hAlt a (Finset.mem_erase.2 h)⟩⟩
    have e₄ : (B.erase T).filter (· < t) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun a ha => lt_asymm (hBgt a (Finset.mem_of_mem_erase ha))
    rw [e₁, e₂, e₃, e₄, Finset.card_empty, letters_trans (r := (A.erase t).card)
      (Finset.card_filter_le _ _) (Nat.le_add_right _ _)]
    congr 1
    conv_lhs => arg 2; rw [← Nat.add_zero (A.erase t).card]
    exact letters_shift _ _ _

end Events

namespace Diagram

open Events Braid

variable {o k : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- **The braid of the block sum**: up to conjugation, the braids of the two diagrams on the
lowest and on the highest strands, which share one strand. -/
theorem exists_markovEquiv_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    ∃ (a b : ℕ) (w₁ : List (Fin (a + 1 - 1) × Bool)) (w₂ : List (Fin (b + 1 - 1) × Bool)),
      MarkovEquiv ⟨G₁.braidStrands, BraidGroup.mk _ (FreeGroup.mk G₁.braidWord)⟩
        ⟨a + 1, BraidGroup.mk _ (FreeGroup.mk w₁)⟩ ∧
      MarkovEquiv ⟨G₂.braidStrands, BraidGroup.mk _ (FreeGroup.mk G₂.braidWord)⟩
        ⟨b + 1, BraidGroup.mk _ (FreeGroup.mk w₂)⟩ ∧
      MarkovEquiv
        ⟨(blockSum G₁ h₂).braidStrands,
          BraidGroup.mk _ (FreeGroup.mk (blockSum G₁ h₂).braidWord)⟩
        ⟨a + b + 1, BraidGroup.mk _ (FreeGroup.mk (Braid.blockSum w₁ w₂))⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h₂.k_ne_zero
  set γ : Fin (o + 1 + (k + 1)) → ℝ := fun r => (r : ℕ) with hγ
  set β₁ : Fin (o + 1) → ℝ := fun r => (r : ℕ) with hβ₁
  set β₂ : Fin (k + 1 + 1) → ℝ := fun r => ((o + r : ℕ) : ℝ) with hβ₂
  have hγm : StrictMono γ := fun i j hij => by simpa [hγ] using hij
  have hβ₁m : StrictMono β₁ := fun i j hij => by simpa [hβ₁] using hij
  have hβ₂m : StrictMono β₂ := fun i j hij => by simpa [hβ₂] using hij
  set L : List (ℝ × ℝ) := List.ofFn fun j : Fin o => (β₁ (G₁.X j.castSucc), β₁ (G₁.O j.castSucc))
  set M : List (ℝ × ℝ) :=
    List.ofFn fun j : Fin k => (β₂ (G₂.X j.succ.castSucc), β₂ (G₂.O j.succ.castSucc))
  set t : ℝ := ((o : ℕ) : ℝ)
  set y₁ := β₁ (G₁.O (Fin.last o))
  set y₂ := β₂ (G₂.O 0)
  set T := β₂ (Fin.last (k + 1))
  have hE₁ : G₁.IsDiagOf (L ++ [(t, y₁)]) := ⟨β₁, hβ₁m, by
    rw [List.ofFn_succ', List.concat_eq_append, h₁]
    simp [L, t, y₁, hβ₁]⟩
  have hE₂ : G₂.IsDiagOf (((t, y₂) :: M) ++ [(T, t)]) := ⟨β₂, hβ₂m, by
    rw [List.ofFn_succ', List.concat_eq_append, List.ofFn_succ, Fin.castSucc_zero, h₂.1,
      h₂.2.1, h₂.2.2]
    simp [M, t, y₂, T, hβ₂]⟩
  have hT : (G₂.O * Equiv.swap 0 (Fin.last (k + 1))) 0 = 0 := h₂.O_mul_swap_zero
  have hsum : ∀ j : Fin (k + 1), γ (Fin.natAdd (o + 1) j) = β₂ j.succ := fun j => by
    simp only [hγ, hβ₂, Fin.val_natAdd, Fin.val_succ]
    norm_num
    ring
  have hlow : ∀ i : Fin (o + 1), γ (Fin.castAdd (k + 1) i) = β₁ i := fun i => by
    simp [hγ, hβ₁]
  have hE : (blockSum G₁ h₂).IsDiagOf (L ++ (((t, y₂) :: M) ++ [(T, y₁)])) := ⟨γ, hγm, by
    rw [List.ofFn_add, List.ofFn_succ', List.concat_eq_append, List.ofFn_succ',
      List.concat_eq_append, List.append_assoc]
    have htop : blockTop o (k + 1) = Fin.natAdd (o + 1) (Fin.last k) :=
      blockTop_eq_natAdd (by simp)
    have hX : ∀ j, β₂ (tailPerm G₂.X j).succ = β₂ (G₂.X j.succ) := fun j => by
      rw [succ_tailPerm _ h₂.1]
    have hO : ∀ j, β₂ (tailPerm (G₂.O * Equiv.swap 0 (Fin.last (k + 1))) j).succ =
        β₂ ((G₂.O * Equiv.swap 0 (Fin.last (k + 1))) j.succ) := fun j => by
      rw [succ_tailPerm _ hT]
    congr 1
    · refine congrArg List.ofFn (funext fun j => ?_)
      have hne : Fin.castAdd (k + 1) j.castSucc ≠ Fin.castAdd (k + 1) (Fin.last o) :=
        fun h => j.castSucc_ne_last (Fin.castAdd_injective _ _ h)
      have hne' : Fin.castAdd (k + 1) j.castSucc ≠ blockTop o (k + 1) := by
        rw [htop]
        exact (castAdd_lt_natAdd _ _).ne
      change _ = (γ (blockX G₁ G₂ (Fin.castAdd (k + 1) j.castSucc)),
        γ (blockO G₁ G₂ (Fin.castAdd (k + 1) j.castSucc)))
      rw [blockX, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hne',
        blockPerm_castAdd, blockPerm_castAdd, hlow, hlow]
    · simp only [List.cons_append, List.nil_append, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · change _ = (γ (blockX G₁ G₂ (Fin.castAdd (k + 1) (Fin.last o))),
          γ (blockO G₁ G₂ (Fin.castAdd (k + 1) (Fin.last o))))
        rw [blockX, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_left, htop, blockPerm_natAdd,
          blockPerm_castAdd, hlow, hsum, h₁, hO, Equiv.Perm.mul_apply, Fin.succ_last,
          Equiv.swap_apply_right]
        rfl
      · congr 1
        · refine congrArg List.ofFn (funext fun j => ?_)
          have hne : Fin.natAdd (o + 1) j.castSucc ≠ blockTop o (k + 1) := by
            rw [htop]
            exact fun h => j.castSucc_ne_last (Fin.natAdd_injective _ _ h)
          change _ = (γ (blockX G₁ G₂ (Fin.natAdd (o + 1) j.castSucc)),
            γ (blockO G₁ G₂ (Fin.natAdd (o + 1) j.castSucc)))
          rw [blockX, blockO, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne' hne, blockPerm_natAdd,
            blockPerm_natAdd, hsum, hsum, hX, hO, Fin.succ_castSucc, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.castSucc_ne_last _)]
        · simp only [List.cons.injEq, and_true]
          change _ = (γ (blockX G₁ G₂ (Fin.natAdd (o + 1) (Fin.last k))),
            γ (blockO G₁ G₂ (Fin.natAdd (o + 1) (Fin.last k))))
          rw [blockX, blockO, Equiv.Perm.mul_apply, ← htop, Equiv.swap_apply_right, htop,
            blockPerm_natAdd, blockPerm_castAdd, hlow, hsum, hX, Fin.succ_last, h₂.2.1]⟩
  have hle : ∀ y ∈ (L ++ [(t, y₁)]).map Prod.fst, y ≤ t := by
    intro y hy
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
      L, List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hy
    rcases hy with ⟨j, rfl⟩ | rfl
    · simpa [hβ₁, t] using Nat.lt_succ_iff.1 (G₁.X j.castSucc).isLt
    · exact le_rfl
  have hge : ∀ y ∈ (((t, y₂) :: M) ++ [(T, t)]).map Prod.fst, t ≤ y := by
    intro y hy
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, M, List.map_ofFn, List.mem_ofFn,
      Function.comp_apply] at hy
    rcases hy with (rfl | ⟨j, rfl⟩) | rfl <;> simp [hβ₂, t, T]
    positivity
  obtain ⟨a, w, w', hs₁, hw₁, hs, hw⟩ :=
    strands_word_block hE₁.valid hE₂.valid hE.valid hle hge
  obtain ⟨b, hb⟩ : ∃ b, strands (((t, y₂) :: M) ++ [(T, t)]) = b + 1 :=
    Nat.exists_eq_add_one_of_ne_zero
      (hE₂.braidStrands_eq ▸ (G₂.braidStrands_pos (Nat.succ_pos _)).ne')
  set W₂ := word (((t, y₂) :: M) ++ [(T, t)]) with hW₂
  have aux : ∀ {n : ℕ} {D : Diagram n} {E : List (ℝ × ℝ)} {s : ℕ}, D.IsDiagOf E →
      strands E = s → (⟨D.braidStrands, BraidGroup.mk _ (FreeGroup.mk D.braidWord)⟩ :
        (j : ℕ) × BraidGroup j) = ⟨s, BraidGroup.mk _ (FreeGroup.mk (finWord s (word E)))⟩ := by
    rintro n D E s hD rfl
    rw [← hD.braidLetters_eq, ← hD.braidStrands_eq]
    rfl
  have happ : ∀ s v u, finWord s (v ++ u) = finWord s v ++ finWord s u := fun _ _ _ =>
    List.filterMap_append
  have hshift : ∀ (c m N : ℕ) (u : List (ℕ × Bool)) (h : c + m ≤ N), (∀ x ∈ u, x.1 + 1 < m) →
      finWord N (u.map fun x => (c + x.1, x.2)) = (finWord m u).map (shiftLetter c h) := by
    intro c m N u h hu
    induction u with
    | nil => rfl
    | cons x u ih =>
      have hx : x.1 < m - 1 := by
        have := hu x List.mem_cons_self
        omega
      have hx' : c + x.1 < N - 1 := by omega
      have ih' := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
      simp only [finWord] at ih' ⊢
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, dif_pos hx', dif_pos hx,
        List.map_cons, ih']
      rfl
  have hlt₁ : ∀ x ∈ w' ++ w, x.1 + 1 < a + 1 := fun x hx => by
    refine hs₁ ▸ hE₁.valid.lt_of_mem_word ?_
    rw [hw₁]
    simp only [List.mem_append] at hx ⊢
    tauto
  refine ⟨a, b, finWord (a + 1) (w' ++ w), finWord (b + 1) W₂, ?_, ?_, ?_⟩
  · rw [aux hE₁ hs₁, hw₁]
    refine Relation.EqvGen.rel _ _ (Or.inl ⟨BraidGroup.mk _ (FreeGroup.mk (finWord _ w)), ?_⟩)
    simp only [happ, ← FreeGroup.mul_mk, map_mul, inv_mul_cancel_left]
  · rw [aux hE₂ hb]
    exact Relation.EqvGen.refl _
  · rw [aux hE (s := a + b + 1) (by omega), hw]
    refine Relation.EqvGen.rel _ _ (Or.inl ⟨BraidGroup.mk _ (FreeGroup.mk
      (finWord _ (w ++ W₂.map fun x => (a + x.1, x.2)))), ?_⟩)
    rw [Braid.blockSum, ← hshift 0 (a + 1) (a + b + 1) _ (by omega) hlt₁,
      ← hshift a (b + 1) (a + b + 1) W₂ (by omega)
        fun x hx => hb ▸ hE₂.valid.lt_of_mem_word hx]
    simp only [Nat.zero_add, Prod.mk.eta, List.map_id', happ, ← FreeGroup.mul_mk, map_mul,
      mul_inv_rev, inv_mul_cancel_left, mul_assoc]

end Diagram

end Grid
