import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Kontsevich.StringLinkTerms

/-!
# Isolating the chords with both feet on one strand

The deframing of a chord diagram on strands is an alternating sum over the sets of chords with
both feet on one strand, in which the chords of the set are made isolated. Making such chords
isolated reorders the feet on every strand, so a functional that counts the feet on the strands
vanishes on the deframing of a diagram with such a chord.

## Main results

* `Kontsevich.stringLinkIntegral.coefficient_eq_zero_of_not_isFeetCode`: a family of words that
  is not the list of the feet of a chord diagram has no coefficient.
* `Kontsevich.stringLinkIntegral.isFeetCode_isolated`: making such chords isolated gives a chord
  diagram.
* `Kontsevich.stringLinkIntegral.legCount_deframed`: the leg-counting functionals on the
  deframing of a chord diagram.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleSpace

variable {m : ℕ}

/-- A family of words that does not list every foot once is the family of the feet of no
pairing, so it has no coefficient in the integral. -/
theorem coefficient_eq_zero_of_not_isFeetCode (T : TangleB m 0) {d : ℕ}
    {W : Fin m → List (Fin d × Bool)} (hW : ¬ IsFeetCode W) : coefficient T d W = 0 := by
  unfold coefficient
  have hint : ∀ τ : Fin d → ℝ,
      (∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := fun τ =>
    finsum_mem_eq_zero_of_forall_eq_zero fun P hP => absurd (isFeetCode_of_isFeetOf hP.2) hW
  simp only [hint]
  simp

variable {d : ℕ} {W : Fin m → List (Fin d × Bool)}

/-- In a chord diagram, a strand that carries one foot of a chord with both feet on one strand
carries both feet of the chord. -/
theorem mem_of_mem_selfChords (hW : IsFeetCode W) {j : Fin d} (hj : j ∈ selfChords W)
    {i : Fin m} {b : Bool} (h : (j, b) ∈ W i) (b' : Bool) : (j, b') ∈ W i := by
  obtain ⟨i', h1, h2⟩ := (Finset.mem_filter.mp hj).2
  have hi : i' = i := by
    by_contra hne
    have hb : (j, b) ∈ W i' := by cases b <;> assumption
    exact hW.2.1 i' i hne hb h
  subst hi
  cases b' <;> assumption

/-- Making chords isolated gives words without repetition. -/
theorem nodup_isolated (hW : IsFeetCode W) (S : Finset (Fin d)) (i : Fin m) :
    (isolated W S i).Nodup := by
  unfold isolated
  refine List.nodup_append'.mpr ⟨List.nodup_flatMap.mpr ⟨fun f hf => ?_, ?_⟩,
    (hW.1 i).filter _, fun f hf hf' => ?_⟩
  · have h2 : f.2 = false := (of_decide_eq_true (List.mem_filter.mp hf).2).2
    rw [List.nodup_cons, List.mem_singleton]
    refine ⟨fun h => ?_, List.nodup_singleton _⟩
    rw [h] at h2
    exact Bool.noConfusion h2
  · refine List.Pairwise.imp_of_mem ?_ ((hW.1 i).filter _)
    intro a b ha hb hab
    have ha2 : a.2 = false := (of_decide_eq_true (List.mem_filter.mp ha).2).2
    have hb2 : b.2 = false := (of_decide_eq_true (List.mem_filter.mp hb).2).2
    intro f hfa hfb
    rw [List.mem_cons, List.mem_singleton] at hfa hfb
    rcases hfa with rfl | rfl <;> rcases hfb with h | h
    · exact hab h
    · rw [h] at ha2
      exact Bool.noConfusion ha2
    · rw [← h] at hb2
      exact Bool.noConfusion hb2
    · exact hab (Prod.ext (Prod.mk.inj h).1 (ha2.trans hb2.symm))
  · obtain ⟨f0, hf0, hff0⟩ := List.mem_flatMap.mp hf
    have h0 : f0.1 ∈ S := (of_decide_eq_true (List.mem_filter.mp hf0).2).1
    have h1 : f.1 ∉ S := of_decide_eq_true (List.mem_filter.mp hf').2
    rw [List.mem_cons, List.mem_singleton] at hff0
    rcases hff0 with rfl | rfl
    · exact h1 h0
    · exact h1 h0

/-- Making chords with both feet on one strand isolated keeps the feet of every strand. -/
theorem mem_isolated_iff (hW : IsFeetCode W) {S : Finset (Fin d)} (hS : S ⊆ selfChords W)
    (i : Fin m) (f : Fin d × Bool) : f ∈ isolated W S i ↔ f ∈ W i := by
  unfold isolated
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨f0, hf0, hff0⟩ | hf)
    · have h0 := List.mem_filter.mp hf0
      rw [List.mem_cons, List.mem_singleton] at hff0
      rcases hff0 with rfl | rfl
      · exact h0.1
      · have hS0 : f0.1 ∈ S := (of_decide_eq_true h0.2).1
        exact mem_of_mem_selfChords hW (hS hS0) (b := f0.2) h0.1 true
    · exact (List.mem_filter.mp hf).1
  · intro hf
    by_cases hfS : f.1 ∈ S
    · refine Or.inl ⟨(f.1, false), List.mem_filter.mpr
        ⟨mem_of_mem_selfChords hW (hS hfS) (b := f.2) hf false, decide_eq_true ⟨hfS, rfl⟩⟩, ?_⟩
      rw [List.mem_cons, List.mem_singleton]
      obtain ⟨j, b⟩ := f
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inr (List.mem_filter.mpr ⟨hf, decide_eq_true hfS⟩)

/-- Making chords with both feet on one strand isolated reorders the feet on every strand. -/
theorem isolated_perm (hW : IsFeetCode W) {S : Finset (Fin d)} (hS : S ⊆ selfChords W)
    (i : Fin m) : (isolated W S i).Perm (W i) :=
  (List.perm_ext_iff_of_nodup (nodup_isolated hW S i) (hW.1 i)).mpr
    fun f => mem_isolated_iff hW hS i f

/-- Making chords with both feet on one strand isolated gives a chord diagram. -/
theorem isFeetCode_isolated (hW : IsFeetCode W) {S : Finset (Fin d)} (hS : S ⊆ selfChords W) :
    IsFeetCode (isolated W S) := by
  refine ⟨nodup_isolated hW S, fun i i' hii' f hf hf' => ?_, fun f => ?_⟩
  · exact hW.2.1 i i' hii' ((mem_isolated_iff hW hS i f).mp hf)
      ((mem_isolated_iff hW hS i' f).mp hf')
  · obtain ⟨i, hi⟩ := hW.2.2 f
    exact ⟨i, (mem_isolated_iff hW hS i f).mpr hi⟩

/-- A functional that counts the legs of the diagrams without trivalent vertices takes on a chord
diagram on strands its value at the numbers of feet on the strands. -/
theorem legCount_ofFeet (hW : IsFeetCode W) (g : (Fin m → ℕ) → ℂ) :
    legCount ℂ (fun _ : Fin m => SiteKind.interval) g (ofFeet W) = g fun i => (W i).length := by
  unfold ofFeet
  rw [dif_pos hW, legCount_of, if_pos (by rfl)]
  rfl

/-- A functional that counts the legs of the diagrams without trivalent vertices sees the
deframing of a chord diagram on strands only if no chord has both feet on one strand: making
such chords isolated keeps the numbers of feet on the strands, and the signs of the deframing
cancel. -/
theorem legCount_deframed (hW : IsFeetCode W) (g : (Fin m → ℕ) → ℂ) :
    legCount ℂ (fun _ : Fin m => SiteKind.interval) g (deframed W) =
      if selfChords W = ∅ then g fun i => (W i).length else 0 := by
  classical
  unfold deframed
  have h1 : ∀ S ∈ (selfChords W).powerset,
      legCount ℂ (fun _ : Fin m => SiteKind.interval) g
          ((-1 : ℂ) ^ S.card • ofFeet (isolated W S)) =
        (((-1 : ℤ) ^ S.card : ℤ) : ℂ) * g fun i => (W i).length := by
    intro S hS
    have hS' := Finset.mem_powerset.mp hS
    have h2 : (fun i => (isolated W S i).length) = fun i => (W i).length :=
      funext fun i => (isolated_perm hW hS' i).length_eq
    rw [map_smul, legCount_ofFeet (isFeetCode_isolated hW hS'), h2, smul_eq_mul]
    push_cast
    rfl
  rw [map_sum, Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Int.cast_sum,
    Finset.sum_powerset_neg_one_pow_card]
  split_ifs
  · rw [Int.cast_one, one_mul]
  · rw [Int.cast_zero, zero_mul]

end stringLinkIntegral

end Kontsevich

end
