/-
The number of colourings of ladders with given ends.
-/
import Canon.Lemmas.Bicategory.PresentedPathCounts
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition
import Canon.Lemmas.FoamCategories.Sl2.PathsBetween
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.MirrorImages
import Mathlib.Data.List.FinRange

/-!
# Counting the colourings of ladders

Isomorphic ladders have equally many colourings with given ends, and a ladder that is the sum of two
shifts of another one has twice as many. So a ladder of cups above caps is known from these numbers,
up to isomorphism.

* `FoamCat.Sl2.count`: the number of colourings with given ends.
* `FoamCat.Sl2.NormalLadder.ladderIso_of_count_eq`: **ladders with the same colourings.**
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {s t t' : Labels m} {u v C : List (Rung m)} {L M R : Colouring m}

/-- The number of colourings of a ladder with the colourings `L` and `R` of its ends. -/
def count (w : List (Rung m)) (L R : Colouring m) : ℕ :=
  Nat.card (Between Colouring.rungMove w L R)

/-- A ladder has finitely many colourings. -/
instance (w : List (Rung m)) (L R : Colouring m) : Finite (Between Colouring.rungMove w L R) :=
  (List.finite_length_eq (Colouring m) (w.length + 1)).subset fun _ h => h.1.length_eq

/-- The colourings of a ladder above another one. -/
theorem count_append (u v : List (Rung m)) (L R : Colouring m) :
    count (u ++ v) L R = ∑ M, count u L M * count v M R := by
  rw [count, Nat.card_congr (Between.appendEquiv Colouring.rungMove u v L R), Nat.card_sigma]
  exact Finset.sum_congr rfl fun M _ => Nat.card_prod ..

/-- The colourings of no rungs. -/
theorem count_nil (L R : Colouring m) :
    count ([] : List (Rung m)) L R = if L = R then 1 else 0 := by
  split_ifs with h
  · subst h
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨[L], ⟨L, rfl⟩, rfl, rfl⟩, fun ⟨s, ⟨c, hc⟩, h, _⟩ => ?_⟩
    subst hc
    exact Subtype.ext (congrArg (fun c => [c]) (Option.some.inj h))
  · have : IsEmpty (Between (Colouring.rungMove (m := m)) [] L R) :=
      ⟨fun ⟨s, ⟨c, hc⟩, h₁, h₂⟩ => h (by
        subst hc
        exact (Option.some.inj h₁).symm.trans (Option.some.inj h₂))⟩
    exact Nat.card_of_isEmpty

/-- The colourings of the opposite ladder. -/
theorem count_revWord (u : List (Rung m)) (L R : Colouring m) :
    count (revWord u) L R = count u R L := by
  have hu : revWord (revWord u) = u := by
    have : Rung.rev ∘ Rung.rev = (id : Rung m → Rung m) := funext fun l => by
      cases l <;> simp [Rung.rev]
    simp [revWord, List.map_reverse, this]
  refine Nat.card_congr
    { toFun := fun s => ⟨s.1.reverse, by
        have := isChain_reverse s.2.1
        rwa [hu] at this, by rw [List.head?_reverse, s.2.2.2], by
        rw [List.getLast?_reverse, s.2.2.1]⟩
      invFun := fun s => ⟨s.1.reverse, isChain_reverse s.2.1, by
        rw [List.head?_reverse, s.2.2.2], by rw [List.getLast?_reverse, s.2.2.1]⟩
      left_inv := fun s => Subtype.ext (List.reverse_reverse _)
      right_inv := fun s => Subtype.ext (List.reverse_reverse _) }

variable [FoamRelations m]

/-- Sums of shifts have more colourings. -/
theorem count_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : ι → Cell m}
    (hP : ∀ i, P i ∈ foamCells (some (Colouring.labels R)) u v)
    (hQ : ∀ i, Q i ∈ foamCells (some (Colouring.labels R)) v u)
    (h₁ : ∑ i, P i * Q i - 1 ∈ foamIdeal (some (Colouring.labels R)) u u)
    (h₂ : ∀ i j, Q i * P j - (if i = j then 1 else 0) ∈
      foamIdeal (some (Colouring.labels R)) v v) (L : Colouring m) :
    count u L R = Fintype.card ι * count v L R := by
  let x : Bool → ℚ := fun p => if p then 1 else -1
  have key : ∀ {u v : List (Rung m)} {ρ : Cell m} {s : List (Colouring m)},
      ρ ∈ foamIdeal (some (Colouring.labels R)) u v →
      IsPath Colouring.fits Colouring.rungMove (some (Colouring.labels R)) u s →
      pathOp ℤ (Colouring.genOp x) ρ (single s 1) = 0 := fun hρ hs =>
    Colouring.pathOp_eq_zero_of_mem_ideal_relations (by norm_num [x]) (by norm_num [x]) hρ
      (Finsupp.single_mem_supported ℚ 1 hs)
  have h := card_paths_eq_mul Colouring.fits_step Colouring.genOp_mem (K := ℚ)
    (loc := Colouring.genOp x) hP hQ (fun s hs => ?_) (fun i j s hs => ?_) (some L) (some R)
  · have hc : ∀ w : List (Rung m), Nat.card {s |
        IsPath Colouring.fits Colouring.rungMove (some (Colouring.labels R)) w s ∧
          s.head? = some L ∧ s.getLast? = some R} = count w L R := fun w =>
      Nat.card_congr (Equiv.subtypeEquivRight fun s =>
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, R, h.2.2, rfl⟩, h.2⟩⟩)
    rwa [hc, hc] at h
  · have := key h₁ hs
    rwa [map_sub, LinearMap.sub_apply, pathOp_one, LinearMap.id_apply, sub_eq_zero] at this
  · have := key (h₂ i j) hs
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    rw [this]
    split_ifs
    · rw [pathOp_one, LinearMap.id_apply]
    · rw [map_zero, LinearMap.zero_apply]

/-- Isomorphic ladders have the same colourings. -/
theorem LadderIso.count_eq (h : LadderIso (some (Colouring.labels R)) u v) (L : Colouring m) :
    count u L R = count v L R := by
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := h
  simpa using count_eq_mul (ι := Unit) (P := fun _ => α) (Q := fun _ => β) (fun _ => hα.1)
    (fun _ => hβ.1) (by simpa using h₁) (by simpa using h₂) L

/-- A ladder that is the sum of two shifts has twice as many colourings. -/
theorem SplitsTwo.count_eq (h : SplitsTwo (some (Colouring.labels R)) u v) (L : Colouring m) :
    count u L R = 2 * count v L R := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', h₁, h₂, h₃, h₄, h₅⟩ := h
  simpa using count_eq_mul (ι := Fin 2) (P := ![p, p']) (Q := ![q, q'])
    (Fin.forall_fin_two.2 ⟨hp.1, hp'.1⟩) (Fin.forall_fin_two.2 ⟨hq.1, hq'.1⟩) (by simpa using h₅)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄]) L

omit [FoamRelations m] in
/-- The labels above a colouring. -/
theorem labels_eq_of_count_ne_zero {w : List (Rung m)} (h : count w L R ≠ 0)
    (hw : wordAct Rung.act w (some (Colouring.labels R)) = some t) : Colouring.labels L = t := by
  obtain ⟨⟨s⟩, -⟩ := Nat.card_ne_zero.1 h
  have h₁ := s.2.1
  have h₂ := s.2.2.2
  rw [← s.cons_tail] at h₁ h₂
  have := h₁.ok_head Colouring.fits_step h₂ (a := some (Colouring.labels R)) rfl
  rw [hw] at this
  exact (Option.some.inj this).symm

/-- A colouring above a cap goes on below it, to one that is below no other colouring. -/
theorem IsCap.exists_count_eq_one (hC : IsCap s t C) (hM : Colouring.labels M = t) :
    ∃ R, Colouring.labels R = s ∧ count C M R = 1 ∧ ∀ M' ≠ M, count C M' R = 0 := by
  subst hM
  have key : ∀ M', ∑ R, count C M' R * count C M R = 2 * if M' = M then 1 else 0 := fun M' => by
    have := hC.circle.count_eq M'
    rw [count_append, count_nil] at this
    simpa only [count_revWord] using this
  obtain ⟨R, -, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun R => count C M R * count C M R) (by rw [key M, if_pos rfl]; decide)
  have h₀ : count C M R ≠ 0 := left_ne_zero_of_mul hR
  refine ⟨R, ?_, ?_, fun M' hM' => ?_⟩
  · exact labels_eq_of_count_ne_zero (by rwa [count_revWord]) (wordAct_revWord hC.act)
  · have := Finset.single_le_sum (f := fun R => count C M R * count C M R)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ R)
    rw [key M, if_pos rfl] at this
    nlinarith [Nat.pos_of_ne_zero h₀]
  · have := key M'
    rw [if_neg hM', mul_zero, Finset.sum_eq_zero_iff] at this
    exact (mul_eq_zero.1 (this R (Finset.mem_univ R))).resolve_right h₀

/-- Below caps every colouring goes on in a way that is the only one with these ends. -/
theorem CapLadder.exists_count_eq_one {w : List (Rung m)} (h : CapLadder s t w)
    (hL : Colouring.labels L = t) : ∃ R, Colouring.labels R = s ∧ count w L R = 1 := by
  induction h with
  | nil _ => exact ⟨L, hL, by rw [count_nil, if_pos rfl]⟩
  | cons hC _ ih =>
    obtain ⟨M, hM, h₁⟩ := ih hL
    obtain ⟨R, hR, h₂, h₃⟩ := hC.exists_count_eq_one hM
    refine ⟨R, hR, ?_⟩
    rw [count_append, Finset.sum_eq_single M (fun M' _ h => by rw [h₃ M' h, mul_zero]) (by simp),
      h₁, h₂]

/-- Cups above caps have a colouring that is the only one with its ends. -/
theorem NormalLadder.exists_count_eq_one {w : List (Rung m)} (h : NormalLadder s t w) :
    ∃ L R, Colouring.labels R = s ∧ count w L R = 1 := by
  induction h with
  | @caps t w h =>
    obtain ⟨L, hL⟩ := exists_labels_eq t
    exact ⟨L, h.exists_count_eq_one hL⟩
  | @cup t t' C w hC hw ih =>
    obtain ⟨M, R, rfl, h₁⟩ := ih
    obtain ⟨L, -, h₂, h₃⟩ := hC.exists_count_eq_one
      (labels_eq_of_count_ne_zero (by rw [h₁]; exact one_ne_zero) hw.act)
    refine ⟨L, R, rfl, ?_⟩
    simp only [count_append, count_revWord]
    rw [Finset.sum_eq_single M (fun M' _ h => by rw [h₃ M' h, zero_mul]) (by simp), h₁, h₂]

/-- **Ladders of cups above caps with the same colourings** are isomorphic. -/
theorem NormalLadder.ladderIso_of_count_eq {S T : List (Rung m)} (hS : NormalLadder s t S)
    (hT : NormalLadder s t T)
    (h : ∀ L R, Colouring.labels R = s → count S L R = count T L R) : LadderIso (some s) S T := by
  induction hn : ones s + ones t using Nat.strong_induction_on generalizing s t S T with
  | _ n ih =>
    have hcup : ∀ {t' : Labels m} {C S T : List (Rung m)}, IsCap t t' C → NormalLadder s t' S →
        NormalLadder s t T →
        (∀ L R, Colouring.labels R = s → count (revWord C ++ S) L R = count T L R) →
        LadderIso (some s) (revWord C ++ S) T := by
      intro t' C S T hC hS hT h
      have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
      have key : ∀ L R, Colouring.labels R = s → count (C ++ T) L R = 2 * count S L R := by
        rintro L R rfl
        have h₁ := (hC.circle.whisk_right S hS.act).count_eq L
        rw [List.nil_append, List.append_assoc, count_append] at h₁
        rw [count_append, ← h₁]
        exact Finset.sum_congr rfl fun M _ => by rw [h M R rfl]
      rcases exists_push hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, hi⟩
      · obtain ⟨L, R, rfl, h₁⟩ := hN.exists_count_eq_one
        have := key L R rfl
        rw [hi.count_eq, h₁] at this
        omega
      · refine ((ih _ hlt hS hN (fun L R hR => ?_) rfl).whisk_left (revWord C)).trans hi.symm
        have h₁ := key L R hR
        subst hR
        rw [hsp.count_eq] at h₁
        omega
    have hcap : ∀ {s' : Labels m} {C S T : List (Rung m)}, IsCap s s' C → CapLadder s' t S →
        CapLadder s t T → (∀ L R, Colouring.labels R = s → count (S ++ C) L R = count T L R) →
        LadderIso (some s) (S ++ C) T := by
      intro s' C S T hC hS hT h
      have hlt : ones s' + ones t < n := by have := hC.ones_add_two; omega
      have key : ∀ L R, Colouring.labels R = s' →
          count (T ++ revWord C) L R = 2 * count S L R := by
        rintro L R rfl
        have h₁ := (hC.circle.whisk_left S).count_eq L
        rw [List.append_nil, ← List.append_assoc, count_append] at h₁
        rw [count_append, ← h₁]
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases h₀ : count (revWord C) M R = 0
        · rw [h₀, mul_zero, mul_zero]
        · rw [h L M (labels_eq_of_count_ne_zero h₀ (wordAct_revWord hC.act))]
      rcases exists_push_below hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, hi⟩
      · obtain ⟨L, R, rfl, h₁⟩ := hN.exists_count_eq_one
        have := key L R rfl
        rw [hi.count_eq, h₁] at this
        omega
      · refine ((ih _ hlt (.caps hS) (.caps hN) (fun L R hR => ?_) rfl).whisk_right C
          hC.act).trans hi.symm
        have h₁ := key L R hR
        subst hR
        rw [hsp.count_eq] at h₁
        omega
    cases hS with
    | cup hC hS => exact hcup hC hS hT h
    | caps hS =>
      cases hT with
      | cup hC hT => exact (hcup hC hT (.caps hS) fun L R hR => (h L R hR).symm).symm
      | caps hT =>
        cases hS with
        | cons hC hS => exact hcap hC hS hT h
        | nil hs =>
          cases hT with
          | nil _ => exact LadderIso.refl _ _
          | cons hC hT => exact (hcap hC hT (.nil hs) fun L R hR => (h L R hR).symm).symm

/-- Ladders of cups above caps, multiples of which have the same colourings. -/
theorem NormalLadder.eq_and_ladderIso {S T : List (Rung m)} (hS : NormalLadder s t S)
    (hT : NormalLadder s t T) {n k : ℕ}
    (h : ∀ L R, Colouring.labels R = s → 2 ^ n * count S L R = 2 ^ k * count T L R) :
    n = k ∧ LadderIso (some s) S T := by
  have key : ∀ {n k : ℕ} {S T : List (Rung m)}, NormalLadder s t S →
      (∀ L R, Colouring.labels R = s → 2 ^ n * count S L R = 2 ^ k * count T L R) → k ≤ n := by
    intro n k S T hS h
    obtain ⟨L, R, hR, h₁⟩ := hS.exists_count_eq_one
    have := h L R hR
    rw [h₁, mul_one] at this
    exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ⟨_, this⟩
  obtain rfl := le_antisymm (key hT fun L R hR => (h L R hR).symm) (key hS h)
  exact ⟨rfl, hS.ladderIso_of_count_eq hT fun L R hR =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) (h L R hR)⟩

/-- The same between labels that are not sorted. -/
theorem Sorting.eq_and_ladderIso {ℓ ℓ' : Labels m} {P Q N N' : List (Rung m)} (hP : Sorting ℓ s P)
    (hQ : Sorting ℓ' t Q) (hN : NormalLadder s t N) (hN' : NormalLadder s t N') {n k : ℕ}
    (h : ∀ L R, Colouring.labels R = ℓ → 2 ^ n * count (revWord Q ++ N ++ P) L R =
      2 ^ k * count (revWord Q ++ N' ++ P) L R) :
    n = k ∧ LadderIso (some ℓ) (revWord Q ++ N ++ P) (revWord Q ++ N' ++ P) := by
  have hPi := hP.inversePair
  have hQi := hQ.inversePair
  have hiso : ∀ {N}, NormalLadder s t N →
      LadderIso (some s) (Q ++ (revWord Q ++ N ++ P) ++ revWord P) N := fun {N} hN => by
    have a₁ := hQi.iso'.whisk_right (N ++ P ++ revWord P) (x := some s) (by
      rw [wordAct_append, wordAct_append, hPi.act', hPi.act, hN.act])
    have a₂ := hPi.iso'.whisk_left N
    simp only [List.append_assoc, List.nil_append, List.append_nil] at a₁ a₂ ⊢
    exact a₁.trans a₂
  obtain ⟨hnk, hi⟩ := hN.eq_and_ladderIso hN' (n := n) (k := k) fun L R hR => by
    subst hR
    rw [← (hiso hN).count_eq, ← (hiso hN').count_eq, count_append, count_append, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hM : count (revWord P) M R = 0
    · rw [hM, mul_zero, mul_zero, mul_zero, mul_zero]
    rw [← mul_assoc, ← mul_assoc, count_append, count_append, Finset.mul_sum, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun L' _ => ?_)
    rw [mul_left_comm, mul_left_comm (2 ^ k), h _ _ (labels_eq_of_count_ne_zero hM hPi.act')]
  refine ⟨hnk, ?_⟩
  simpa only [List.append_assoc] using (hi.whisk_right P hPi.act).whisk_left (revWord Q)

end FoamCat.Sl2
