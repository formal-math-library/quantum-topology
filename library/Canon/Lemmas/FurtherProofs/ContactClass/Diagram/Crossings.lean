/-
Where the circles of a diagram of an open book cross.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram

/-!
# The crossings of a diagram of an open book

A lower circle of a diagram of an open book is a climbing arc with its half turn, an upper circle
is a level arc with its half turn back.  They cross once on the page of the strips, if they belong
to the same strip; every other crossing is a point of the climbing arc that returns to the level
arc after a whole turn of the pages.

## Main results

* `FurtherProofs.ContactClass.IsBookDiagram.eq_or_exists_return`.
-/

open Set Function FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ c : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M} {H : ℝ → M ≃ₜ M} {H₁ H₂ : Set M} {a b : Fin d → Circle → M} {w : M}

/-- The ends of a strip lie in the binding. -/
theorem mem_binding_of_isStripSystem (h : IsStripSystem ρ T δ F) (i : Fin d) {s u : ℝ}
    (hs : s = 0 ∨ s = 1) (hu : u ∈ Icc (-1 : ℝ) 1) : F i (s, u) ∈ ⋃ j, range (L j) := by
  rcases hs with rfl | rfl
  · obtain ⟨j, t, r, k, -, -, -, he⟩ := h.exists_end_zero i
    rw [he 0 ⟨le_rfl, h.pos.le⟩ u hu]
    simp only [mul_zero, neg_zero, Complex.ofReal_zero]
    rw [T.core]
    exact mem_iUnion.2 ⟨j, mem_range_self _⟩
  · obtain ⟨j, t, r, k, -, -, -, he⟩ := h.exists_end_one i
    rw [he 1 ⟨by linarith [h.pos], le_rfl⟩ u hu]
    simp only [sub_self, mul_zero, neg_zero, Complex.ofReal_zero]
    rw [T.core]
    exact mem_iUnion.2 ⟨j, mem_range_self _⟩

/-- **The crossings of a diagram of an open book.**  Apart from the crossing on the page of the
strips, a lower and an upper circle meet where a climbing arc returns to a level arc after a whole
turn of the pages. -/
theorem IsBookDiagram.eq_or_exists_return (h : IsBookDiagram ρ T δ (H π) c F H₁ H₂ a b w)
    (hH : IsContactDiagram.IsPageTurn L ρ H) (hadd : ∀ x, H (2 * π) x = H π (H π x)) {i j : Fin d}
    {x : M} (hi : x ∈ range (a i)) (hj : x ∈ range (b j)) :
    (i = j ∧ x = F i (crossTime c, stripHeight c)) ∨
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, x = H π (F i (s, climb s)) ∧
        H (2 * π) (F i (s, climb s)) = F j (t, stripHeight c) := by
  obtain ⟨-, -, hfix, hturn⟩ := hH
  have hS := h.isStripSystem
  have hc := h.abs_lt
  have hclimb : ∀ s, climb s ∈ Icc (-1 : ℝ) 1 := fun s =>
    abs_le.1 ((abs_climb_lt s).le.trans (by norm_num))
  have hlevel : stripHeight c ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((abs_stripHeight_lt_half (by linarith)).le.trans (by norm_num))
  have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec hc).2.1.le (mem_image_of_mem _ (by norm_num))
  -- the two arcs on the page of the strips
  have hcase : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F i (s, climb s) = F j (t, stripHeight c) →
        i = j ∧ F i (s, climb s) = F i (crossTime c, stripHeight c) := by
    intro s hs t ht he
    obtain ⟨hij, hst⟩ := hS.eq_of_apply_eq (p := (s, climb s)) (q := (t, stripHeight c))
      ⟨hs, hclimb s⟩ ⟨ht, hlevel⟩ he
    have h1 : climb s = stripHeight c := congrArg Prod.snd hst
    have h2 : s = crossTime c :=
      strictMonoOn_climb.injOn hs hct (h1.trans (climb_crossTime hc).symm)
    exact ⟨hij, by rw [h2, climb_crossTime hc]⟩
  have hpage : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, F k (s, u) ∉ ⋃ j, range (L j) →
      s ∈ Ioo (0 : ℝ) 1 ∧ ρ (F k (s, u)) = -1 := by
    intro k s hs u hu hL
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.lt_of_ne fun h0 => hL
      (mem_binding_of_isStripSystem hS k (Or.inl h0.symm) hu), hs.2.lt_of_ne fun h1 => hL
      (mem_binding_of_isStripSystem hS k (Or.inr h1) hu)⟩
    exact ⟨hs', (hS.mem_page k _ ⟨hs', hu⟩).1⟩
  have hoff : ∀ t, ∀ q ∉ ⋃ i, range (L i), H t q ∉ ⋃ i, range (L i) := fun t q hq h =>
    hq (by rwa [← (H t).injective (hfix t _ h)])
  -- a point on the page of the strips does not come back after half a turn
  have hhalf : ∀ y, y ∉ ⋃ i, range (L i) → ρ y = -1 → ρ (H π y) ≠ -1 := by
    intro y hy hy1 h1
    rw [hturn π y hy, hy1, Circle.coe_exp, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  -- the crossings off the page of the strips
  have hback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F j (t, stripHeight c) = H π (F i (s, climb s)) →
        H π (F i (s, climb s)) = F i (s, climb s) := by
    intro s hs t ht he
    by_contra hne
    have hy : F i (s, climb s) ∉ ⋃ i, range (L i) := fun hy => hne (hfix π _ hy)
    refine hhalf _ hy (hpage i s hs _ (hclimb s) hy).2 ?_
    rw [← he]
    refine (hpage j t ht _ hlevel ?_).2
    rw [he]
    exact hoff π _ hy
  rw [h.range_lower] at hi
  rw [h.range_upper] at hj
  rcases hi with ⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩ <;> rcases hj with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact Or.inl (hcase s hs t ht he.symm)
  · exact Or.inl (hcase s hs t ht ((hback s hs t ht he).symm.trans he.symm))
  · have h1 := hback s hs t ht he
    simp only at he ⊢
    rw [h1] at he ⊢
    exact Or.inl (hcase s hs t ht he.symm)
  · simp only at he ⊢
    rw [← hadd] at he
    by_cases hy : F i (s, climb s) ∈ ⋃ i, range (L i)
    · rw [hfix _ _ hy] at he ⊢
      exact Or.inl (hcase s hs t ht he.symm)
    · refine Or.inr ⟨s, (hpage i s hs _ (hclimb s) hy).1, t, (hpage j t ht _ hlevel ?_).1, rfl,
        he.symm⟩
      rw [he]
      exact hoff _ _ hy

end FurtherProofs.ContactClass
