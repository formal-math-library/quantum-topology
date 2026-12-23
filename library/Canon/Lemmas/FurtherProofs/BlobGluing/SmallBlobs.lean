/-
Small blobs suffice: the induction over degrees and sizes.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.FrozenParts

/-!
# Small elements suffice

Elements are ordered by lying inside each other, and each element `T` has complexes `E p` of finite
sets of elements inside it, one for each `p` over `T`.  If exactness inside an element passes to
everything around it, and cycles of small elements bound after adding a few elements of smaller
rank, then the complexes of small elements are exact.

## Main results

* `FurtherProofs.BlobGluing.exists_sub_of_exactAt`: cycles can be moved to small elements.
* `FurtherProofs.BlobGluing.exactAt_of_rank`: the complexes of small elements are exact.
-/

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type*} [CommRing R] {γ : Type*} [LinearOrder γ]

/-- If the small elements inside each other element form exact complexes, whatever else is
present, then a chain with boundary on small elements is one on small elements up to a
boundary. -/
theorem exists_sub_of_exactAt {L : Type*} [AddCommGroup L] [Module R L]
    {V : Finset γ → Submodule R L} (hV : ∀ B, ∀ c ∈ B, V B ≤ V (B.erase c))
    (inside : γ → γ → Prop) [IsStrictOrder γ inside] {A S : Set γ} (hSA : S ⊆ A) (m : ℕ)
    (hex : ∀ Φ : Finset γ, (Φ : Set γ) ⊆ A → ∀ T ∈ Φ, T ∉ S → (∀ p ∈ Φ, ¬inside p T) → ∀ e,
      e + Φ.card = m → ExactAt R {p | p ∈ S ∧ inside p T} (fun P => V (Φ ∪ P)) e)
    {z : Finset γ →₀ L} (hz : z ∈ chainsOn {B | (B : Set γ) ⊆ A ∧ B.card = m} V)
    (hdz : ∀ B : Finset γ, setDiff R L z B ≠ 0 → (B : Set γ) ⊆ S) :
    ∃ w ∈ chainsOn {B | (B : Set γ) ⊆ A ∧ B.card = m + 1} V,
      z - setDiff R L w ∈ chainsOn {B | (B : Set γ) ⊆ S ∧ B.card = m} V := by
  classical
  let V' : Finset γ → Submodule R L := fun B => if (B : Set γ) ⊆ A then V B else ⊥
  have hpos : ∀ B : Finset γ, (B : Set γ) ⊆ A → V' B = V B := fun B h => if_pos h
  have hA : ∀ B : Finset γ, V' B ≠ ⊥ → (B : Set γ) ⊆ A := fun B h => by
    by_contra h'
    exact h (if_neg h')
  have herase : ∀ (B : Finset γ) (c : γ), ((B.erase c : Finset γ) : Set γ) ⊆ B := fun B c =>
    Finset.coe_subset.2 (Finset.erase_subset c B)
  have hV' : ∀ B, ∀ c ∈ B, V' B ≤ V' (B.erase c) := fun B c hc => by
    by_cases h : (B : Set γ) ⊆ A
    · rw [hpos B h, hpos _ ((herase B c).trans h)]
      exact hV B c hc
    · exact (if_neg h).trans_le bot_le
  have hconv : ∀ {m : ℕ} {z : Finset γ →₀ L}, z ∈ chainsOn {B | B.card = m} V' ↔
      z ∈ chainsOn {B | (B : Set γ) ⊆ A ∧ B.card = m} V := by
    intro m z
    refine ⟨fun h B hB => ?_, fun h B hB => ?_⟩
    · obtain ⟨h1, h2⟩ := h B hB
      have h3 := hA B fun h3 => hB ((Submodule.mem_bot R).1 (h3 ▸ h2))
      exact ⟨⟨h3, h1⟩, hpos B h3 ▸ h2⟩
    · obtain ⟨⟨h3, h1⟩, h2⟩ := h B hB
      exact ⟨h1, (hpos B h3).symm ▸ h2⟩
  obtain ⟨w, hw, hdw⟩ := exists_setDiff_of_inner hV' inside {p | p ∉ S} {B | (B : Set γ) ⊆ S} m
    (fun B hB c _ => (herase B c).trans hB) (fun B _ _ hB p hp => not_not.1 (hB p hp))
    (fun Φ P T hT hTS _ _ hΦ => absurd (hΦ hT) hTS)
    (fun Φ T hT hTS hΦ hmin e he => by
      by_cases hΦA : (Φ : Set γ) ⊆ A
      · have key : ∀ {e : ℕ} {y : Finset γ →₀ L},
            y ∈ chainsOn {P | (P : Set γ) ⊆ {p | p ∉ {p | p ∉ S} ∧ inside p T} ∧ P.card = e}
              (fun P => V' (Φ ∪ P)) ↔
            y ∈ chainsOn {P | (P : Set γ) ⊆ {p | p ∈ S ∧ inside p T} ∧ P.card = e}
              (fun P => V (Φ ∪ P)) := by
          intro e y
          simp only [mem_chainsOn, Set.mem_ofPred_eq, not_not]
          refine forall₂_congr fun P _ => and_congr_right fun hP => ?_
          rw [hpos _ (by
            rw [Finset.coe_union]
            exact Set.union_subset hΦA fun p hp => hSA (hP.1 hp).1)]
        intro y hy hdy
        obtain ⟨w, hw, hdw⟩ := hex Φ hΦA T hT hTS hmin e he y (key.1 hy) hdy
        exact ⟨w, key.2 hw, hdw⟩
      · intro y hy _
        refine ⟨0, zero_mem _, ?_⟩
        ext P
        by_contra h
        rw [map_zero] at h
        have h2 : y P ∈ V' (Φ ∪ P) := (hy P (Ne.symm h)).2
        rw [show V' (Φ ∪ P) = ⊥ from if_neg fun h' => hΦA fun p hp =>
          h' (Finset.coe_subset.2 Finset.subset_union_left hp)] at h2
        exact h ((Submodule.mem_bot R).1 h2).symm)
    (hconv.2 hz) fun B hB => by
      by_contra h
      exact hB (hdz B h)
  refine ⟨w, hconv.1 hw, fun B hB => ?_⟩
  have hmem : z - setDiff R L w ∈ chainsOn {B | B.card = m} V :=
    sub_mem (fun B hB => ⟨(hz B hB).1.2, (hz B hB).2⟩) (setDiff_mem_chainsOn
      (fun B hB c hc _ => ⟨by
        show (B.erase c).card = m
        rw [Finset.card_erase_of_mem hc, hB.2, Nat.add_sub_cancel], hV B c hc⟩) (hconv.1 hw))
  refine ⟨⟨?_, (hmem B hB).1⟩, (hmem B hB).2⟩
  by_contra h
  exact hB (by rw [Finsupp.sub_apply, hdw B h, sub_self])

/-- **Small elements suffice.** The elements `T` have complexes `E p` of finite sets of elements
inside them, one for each `p` with `ball p = T`.  Suppose that exactness inside an element passes to
the complexes of everything around it, and that for each class `W` of small elements each `T` is
among elements `β i` with ranks such that each cycle in `β i` that is made of sufficiently small
elements bounds, inside `β i`, a chain made of elements of `W` and of some `β j` of smaller rank.
Then the complexes made of the elements of `W` are exact. -/
theorem exactAt_of_rank {ι : Type*} {M : ι → Type*} [∀ p, AddCommGroup (M p)]
    [∀ p, Module R (M p)] (inside : γ → γ → Prop) [IsStrictOrder γ inside] (ball : ι → γ)
    (E : ∀ p, Finset γ → Submodule R (M p)) (hE : ∀ p B, ∀ c ∈ B, E p B ≤ E p (B.erase c))
    (hEin : ∀ p B, E p B ≠ ⊥ → ∀ q ∈ B, inside q (ball p))
    (hprod : ∀ p (Φ : Finset γ), ∀ T ∈ Φ, (∀ q ∈ Φ, ¬inside q T) → ∀ A ⊆ {q | inside q T}, ∀ e,
      (∀ p', ball p' = T → ExactAt R A (E p') e) → ExactAt R A (fun P => E p (Φ ∪ P)) e)
    (C : Set (Set γ))
    (hC : ∀ W ∈ C, ∀ T e, ∃ (δ : Type) (β : δ → γ) (r : δ → ℕ), T ∈ Set.range β ∧
      ∀ i, β i ∉ W → ∃ W' ∈ C, W' ⊆ W ∧ ∀ p, ball p = β i →
        ∀ y ∈ chainsOn {P | (P : Set γ) ⊆ W' ∧ P.card = e} (E p), setDiff R (M p) y = 0 →
          ∃ w ∈ chainsOn {P | (P : Set γ) ⊆ W ∪ β '' {j | r j < r i} ∧ P.card = e + 1} (E p),
            setDiff R (M p) w = y) (e : ℕ) :
    ∀ W ∈ C, ∀ p, ball p ∉ W → ExactAt R W (E p) e := by
  induction e using Nat.strong_induction_on with
  | _ e ihe =>
  intro W hW p₀ hp₀
  obtain ⟨δ, β, r, ⟨i₀, hi₀⟩, hβ⟩ := hC W hW (ball p₀) e
  -- only elements inside `ball p` matter
  have hres : ∀ {W : Set γ} {p e}, ExactAt R W (E p) e →
      ExactAt R {q | q ∈ W ∧ inside q (ball p)} (E p) e := fun {W p e} h y hy hdy => by
    obtain ⟨w, hw, hdw⟩ := h y (fun P hP =>
      ⟨⟨fun q hq => ((hy P hP).1.1 hq).1, (hy P hP).1.2⟩, (hy P hP).2⟩) hdy
    refine ⟨w, fun P hP => ⟨⟨fun q hq => ⟨(hw P hP).1.1 hq, hEin p P (fun h0 => ?_) q hq⟩,
      (hw P hP).1.2⟩, (hw P hP).2⟩, hdw⟩
    exact hP ((Submodule.mem_bot R).1 (h0 ▸ (hw P hP).2))
  suffices h : ∀ N i, r i = N → ∀ p, ball p = β i → ball p ∉ W → ExactAt R W (E p) e from
    h _ i₀ rfl p₀ hi₀.symm hp₀
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rintro i rfl p hpi hpW y hy hdy
  obtain ⟨W', hW', hW'W, hbound⟩ := hβ i (hpi ▸ hpW)
  -- move the cycle to smaller elements
  obtain ⟨w₁, hw₁, hy₁⟩ := exists_sub_of_exactAt (hE p) inside hW'W e
    (fun Φ _ T hT hTW' hmin e' he' => hprod p Φ T hT hmin _ (fun q hq => hq.2) e' fun p' hp' => by
      have := Finset.card_pos.2 ⟨T, hT⟩
      exact hp' ▸ hres (ihe e' (by omega) W' hW' p' (hp'.symm ▸ hTW')))
    hy fun B hB => absurd (by rw [hdy]; rfl) hB
  -- bound it with a few more elements of smaller rank
  obtain ⟨w₂, hw₂, hdw₂⟩ := hbound p hpi _ hy₁ (by rw [map_sub, hdy, setDiff_setDiff, sub_zero])
  -- remove these elements
  obtain ⟨w₃, hw₃, hw⟩ := exists_sub_of_exactAt (hE p) inside Set.subset_union_left (e + 1)
    (fun Φ hΦ T hT hTW hmin e' he' => hprod p Φ T hT hmin _ (fun q hq => hq.2) e' fun p' hp' => by
      obtain ⟨j, hj, hjT⟩ := (hΦ hT).resolve_left hTW
      have := Finset.card_pos.2 ⟨T, hT⟩
      rcases (show e' ≤ e by omega).lt_or_eq with h | rfl
      · exact hp' ▸ hres (ihe e' h W hW p' (hp'.symm ▸ hTW))
      · exact hp' ▸ hres (ih _ hj j rfl p' (hp'.trans hjT.symm) (hp'.symm ▸ hTW)))
    hw₂ fun B hB => (hy₁ B (hdw₂ ▸ hB)).1.1.trans hW'W
  refine ⟨w₁ + (w₂ - setDiff R (M p) w₃), add_mem hw₁ hw, ?_⟩
  rw [map_add, map_sub, setDiff_setDiff, sub_zero, hdw₂, add_sub_cancel]

end FurtherProofs.BlobGluing

end
