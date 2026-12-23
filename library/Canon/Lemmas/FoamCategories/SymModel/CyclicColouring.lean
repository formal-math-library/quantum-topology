/-
Every web within the labels can be coloured.
-/
import Canon.Lemmas.FoamCategories.SymModel.FoamWeight
import Mathlib.Order.Interval.Finset.Nat

/-!
# The cyclic colouring

The flow to the left of an edge is the same at every height, so colouring an edge by the residues
modulo `n` of the interval between the flow to its left and the flow up to its right gives a
colouring of every web whose labels are at most `n`.

* `FoamCat.SymModel.band`, `FoamCat.SymModel.cyclicColouring`: the colouring.
* `FoamCat.SymModel.exists_isPath_cyclic`: it passes every web that avoids the zero object.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- The pigments congruent modulo `n` to one of `h, …, h + a - 1`. -/
def band (n h a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r => (r : ℕ) ∈ (Finset.Ico h (h + a)).image (· % n)

/-- A band has as many pigments as it is wide. -/
theorem card_band {h a : ℕ} (ha : a ≤ n) : (band n h a).card = a := by
  have e : (band n h a).map Fin.valEmbedding = (Finset.Ico h (h + a)).image (· % n) := by
    ext r
    simp only [band, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
    rw [Finset.mem_Ico] at hi
    exact ⟨⟨i % n, Nat.mod_lt _ (by omega)⟩, hr, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_image_of_injOn
    ((Nat.mod_injOn_Ico h n).mono fun i hi => by
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi ⊢; omega),
    Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Two neighbouring bands make one band. -/
theorem band_union (h a b : ℕ) : band n h a ∪ band n (h + a) b = band n h (a + b) := by
  rw [band, band, band, ← Finset.filter_or]
  refine Finset.filter_congr fun r _ => ?_
  rw [← Finset.mem_union, ← Finset.image_union, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right h a)
    (Nat.le_add_right _ b), Nat.add_assoc]

/-- Two neighbouring bands within `n` are disjoint. -/
theorem disjoint_band {h a b : ℕ} (hab : a + b ≤ n) :
    Disjoint (band n h a) (band n (h + a) b) := by
  rw [← Finset.card_union_eq_card_add_card, band_union, card_band hab, card_band (by omega),
    card_band (by omega)]

/-- The colouring of a sequence of labels that starts after the flow `h`. -/
def cyclicColouring (n : ℕ) : ℕ → List ℕ → List (Finset (Fin n))
  | _, [] => []
  | h, a :: l => band n h a :: cyclicColouring n (h + a) l

/-- It is a colouring. -/
theorem colours_cyclicColouring {h : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a ≤ n) :
    Colours l (cyclicColouring n h l) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    simp only [Colours, cyclicColouring, List.map_cons, List.cons.injEq]
    exact ⟨card_band (hl a (by simp)), ih fun b hb => hl b (by simp [hb])⟩

/-- The cyclic colouring passes a merge. -/
theorem cyclicColouring_mem_mergeSucc {p h : ℕ} {l l' : List ℕ}
    (e : WebStep.mergeLabels n p l = some l') :
    cyclicColouring n h l' ∈ mergeSucc p (cyclicColouring n h l) ∧
      ((∀ a ∈ l, a ≤ n) → ∀ a ∈ l', a ≤ n) := by
  induction p generalizing h l l' with
  | zero =>
    match l, e with
    | a :: b :: r, e =>
      simp only [WebStep.mergeLabels, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨⟨ha, hb, hab⟩, rfl⟩ := e
      simp only [cyclicColouring, mergeSucc, card_band (show a ≤ n by omega),
        card_band (show b ≤ n by omega), ha, hb, disjoint_band hab, and_self, if_true, band_union,
        Finset.mem_singleton, Nat.add_assoc, true_and]
      intro hl c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact hl c (by simp [hc])
    | [a], e => simp [WebStep.mergeLabels] at e
    | [], e => simp [WebStep.mergeLabels] at e
  | succ p ih =>
    match l, e with
    | a :: r, e =>
      simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at e
      obtain ⟨r', hr, rfl⟩ := e
      obtain ⟨h₁, h₂⟩ := ih (h := h + a) hr
      simp only [cyclicColouring, mergeSucc, Finset.mem_image]
      refine ⟨⟨_, h₁, rfl⟩, fun hl c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hl c (by simp)
      · exact h₂ (fun d hd => hl d (by simp [hd])) c hc
    | [], e => simp [WebStep.mergeLabels] at e

/-- The cyclic colouring passes a split. -/
theorem cyclicColouring_mem_splitSucc {p a h : ℕ} {l l' : List ℕ}
    (e : WebStep.splitLabels a p l = some l') (hl : ∀ b ∈ l, b ≤ n) :
    cyclicColouring n h l' ∈ splitSucc p a (cyclicColouring n h l) ∧ ∀ b ∈ l', b ≤ n := by
  induction p generalizing h l l' with
  | zero =>
    match l, e with
    | c :: r, e =>
      simp only [WebStep.splitLabels, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨⟨ha, hac⟩, rfl⟩ := e
      have hc : c ≤ n := hl c (by simp)
      refine ⟨?_, fun b hb => ?_⟩
      · have hu : band n h a ∪ band n (h + a) (c - a) = band n h c := by
          rw [band_union, Nat.add_sub_cancel' hac.le]
        simp only [cyclicColouring, splitSucc, card_band hc, if_pos (And.intro ha hac),
          Finset.mem_image]
        refine ⟨band n h a, Finset.mem_powersetCard.2
          ⟨hu ▸ Finset.subset_union_left, card_band (by omega)⟩, ?_⟩
        rw [← hu, Finset.union_sdiff_cancel_left (disjoint_band (by omega)),
          show h + a + (c - a) = h + c by omega]
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | rfl | hb
        · omega
        · omega
        · exact hl b (by simp [hb])
    | [], e => simp [WebStep.splitLabels] at e
  | succ p ih =>
    match l, e with
    | b :: r, e =>
      simp only [WebStep.splitLabels, Option.map_eq_some_iff] at e
      obtain ⟨r', hr, rfl⟩ := e
      obtain ⟨h₁, h₂⟩ := ih (h := h + b) hr fun d hd => hl d (by simp [hd])
      simp only [cyclicColouring, splitSucc, Finset.mem_image]
      refine ⟨⟨_, h₁, rfl⟩, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hl c (by simp)
      · exact h₂ c hc
    | [], e => simp [WebStep.splitLabels] at e

/-- The cyclic colouring passes a web from labels at most `n` to a sequence. -/
theorem exists_isPath_cyclic {l l' : List ℕ} (hl : ∀ a ∈ l, a ≤ n) {w : List WebStep}
    (e : wordAct (webAct n) w (some l) = some l') :
    (∀ a ∈ l', a ≤ n) ∧
      ∃ s, IsPath (succStep webSucc) w (cyclicColouring n 0 l) (cyclicColouring n 0 l') s := by
  induction w generalizing l' with
  | nil =>
    cases e
    exact ⟨hl, _, rfl, rfl⟩
  | cons v w ih =>
    rw [PresentedBicategory.wordAct_cons] at e
    obtain ⟨l₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨hl₁, s, hs⟩ := ih h₁
    cases v with
    | merge p =>
      obtain ⟨h₃, h₄⟩ := cyclicColouring_mem_mergeSucc (h := 0) h₂
      exact ⟨h₄ hl₁, _, _, s, hs, h₃, rfl⟩
    | split p a =>
      obtain ⟨h₃, h₄⟩ := cyclicColouring_mem_splitSucc (h := 0) h₂ hl₁
      exact ⟨h₄, _, _, s, hs, h₃, rfl⟩

end FoamCat.SymModel
