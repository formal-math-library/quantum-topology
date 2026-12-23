/-
Foams that are read as words.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Beside
import Canon.Lemmas.FoamCategories.SpaceFoam.BoxWords

/-!
# Foams that are read as words

A left-directed foam that is read as a word is in general position, and it is read as the same word
when it is made smaller.

## Main results

* `FoamCat.SpaceFoam.Reads.isGeneric`: general position.
* `FoamCat.SpaceFoam.Reads.half`: smaller foams.
-/

open Set

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F : SpaceFoam ι} {x y : List ℕ} {D : List Layer}
  {t₀ t₁ t : ℝ}

/-- Every slice of a foam that is read is a web or carries one node. -/
theorem Reads.isSlice_or (h : F.Reads κ t₀ x D t₁ y) (ht : t ∈ Icc t₀ t₁) :
    (∃ w, F.IsSlice univ t w) ∨ ∃ l, F.IsLayerAt κ t l := by
  induction h with
  | nil _ slice => exact .inl ⟨_, slice t ht⟩
  | @cons t₀ s t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    rcases lt_trichotomy t s with h | rfl | h
    · exact .inl ⟨_, below t ⟨ht.1, h⟩⟩
    · exact .inr ⟨_, node⟩
    · rcases le_total t t' with h' | h'
      · exact .inl ⟨_, above t ⟨h, h'⟩⟩
      · exact ih ⟨h', ht.2⟩

/-- At most two seams meet at a node, and they cross each other. -/
theorem IsNodeAt.mul_ne_mul {z : ℂ} {g : Node} (h : F.IsNodeAt κ z g) {k l : ℕ} (hkl : k ≠ l)
    (hk : F.gap k z = 0) (hl : F.gap l z = 0) :
    dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z ∧
      ∀ m, m ≠ k → m ≠ l → F.gap m z ≠ 0 := by
  cases g with
  | cup m =>
    have h1 : ∀ l, F.gap l z = 0 → l = m := fun l hl => by_contra fun h2 => h.2.2.2.1 l h2 hl
    exact (hkl ((h1 k hk).trans (h1 l hl).symm)).elim
  | cap m =>
    have h1 : ∀ l, F.gap l z = 0 → l = m := fun l hl => by_contra fun h2 => h.2.2.2.1 l h2 hl
    exact (hkl ((h1 k hk).trans (h1 l hl).symm)).elim
  | cross m n =>
    obtain ⟨-, -, h₂, h₃, h₄, h₅, -⟩ := h
    have h1 : ∀ l, F.gap l z = 0 → l = m ∨ l = n := fun l hl => by
      by_contra! h2
      exact h₅ l h2.1 h2.2 hl
    have h2 := mt (div_eq_div_iff h₂ h₃).2 h₄.ne
    rcases h1 k hk with rfl | rfl <;> rcases h1 l hl with rfl | rfl
    · exact (hkl rfl).elim
    · exact ⟨fun h => h2 (by linarith), h₅⟩
    · exact ⟨fun h => h2 (by linarith), fun m hm hm' => h₅ m hm' hm⟩
    · exact (hkl rfl).elim
  | dot b a j => exact (h.1 k hk).elim

theorem IsNodeAt.gap_ne_zero_of_dot {z : ℂ} {g : Node} (h : F.IsNodeAt κ z g) {i : ι}
    (hi : F.dot i = z) : (∀ k, F.gap k z ≠ 0) ∧ ∀ j, F.dot j = z → j = i := by
  cases g with
  | cup m => exact (h.2.2.2.2 i hi).elim
  | cap m => exact (h.2.2.2.2 i hi).elim
  | cross m n => exact (h.2.2.2.2.2.2 i hi).elim
  | dot b a j =>
    obtain ⟨h1, i', -, -, h2⟩ := h
    exact ⟨h1, fun j hj => (h2 j hj).trans (h2 i hi).symm⟩

/-- **A foam that is read as a word is in general position.** -/
theorem Reads.isGeneric (h : F.Reads κ (-1) x D 1 y) (hF : F.IsLeftDirected κ N) : F.IsGeneric := by
  have h1 : ∀ z, ((∀ i, F.dot i ≠ z) ∧ ∀ k l, F.gap k z = 0 → F.gap l z = 0 → k = l) ∨
      ∃ g, F.IsNodeAt κ z g := fun z => by
    have h2 : ∀ {I w}, F.IsSlice I z.im w → z.re ∈ I → (∀ i, F.dot i ≠ z) ∧
        ∀ k l, F.gap k z = 0 → F.gap l z = 0 → k = l := fun hw hz =>
      ⟨fun i hi => hw.dot_notMem i (by rw [hi]) (by rwa [hi]), fun k l => hw.eq_of_gap_eq_zero hz⟩
    have h3 : (∃ w, F.IsSlice univ z.im w) ∨ ∃ l, F.IsLayerAt κ z.im l := by
      by_cases hz : 1 ≤ |z.im|
      · exact .inl (hF.ends _ hz)
      · exact h.isSlice_or (abs_le.1 (not_le.1 hz).le)
    obtain ⟨w, hw⟩ | ⟨l, a, hg, hl, hr⟩ := h3
    · exact .inl (h2 hw (mem_univ _))
    · rcases lt_trichotomy z.re a with hz | rfl | hz
      · exact .inl (h2 hl hz)
      · exact .inr ⟨_, hg⟩
      · exact .inl (h2 hr hz)
  have h2 : ∀ {k l z}, k ≠ l → F.gap k z = 0 → F.gap l z = 0 →
      dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z ∧
        ∀ m, m ≠ k → m ≠ l → F.gap m z ≠ 0 := fun {k l z} hkl hk hl =>
    (h1 z).elim (fun h2 => (hkl (h2.2 k l hk hl)).elim) fun ⟨g, hg⟩ => hg.mul_ne_mul hkl hk hl
  have h3 : ∀ i, (∀ k, F.gap k (F.dot i) ≠ 0) ∧ ∀ j, F.dot j = F.dot i → j = i := fun i =>
    (h1 (F.dot i)).elim (fun h2 => (h2.1 i rfl).elim) fun ⟨g, hg⟩ => hg.gap_ne_zero_of_dot rfl
  exact ⟨fun k l z hkl hk hl => (h2 hkl.ne hk hl).1,
    fun k l m z hkl hlm hk hl => (h2 hkl.ne hk hl).2 m (hkl.trans hlm).ne' hlm.ne',
    fun i => (h3 i).1, fun i j hij => (h3 j).2 i hij⟩

/-! ### Smaller foams -/

theorem IsSlice.restrict {w : List ℕ} (h : F.IsSlice univ t w) (hF : F.IsLeftDirected κ N) :
    F.IsSlice (Icc (-1) 1) t w := by
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨⟨xs, h₀, h₁, fun x k => (and_congr_left fun hk => ?_).trans (h₂ x k)⟩,
    fun x _ => h₃ x (mem_univ x), fun i hi _ => h₄ i hi (mem_univ _)⟩
  exact iff_of_true (abs_le.1 (not_le.1 fun hx => hF.side k ⟨x, t⟩ hx hk).le) (mem_univ x)

/-- The words of a foam do not change where its slices are webs. -/
theorem IsSlice.of_forall [Finite ι] {w : List ℕ} {s : ℝ} {J : Set ℝ} (h : F.IsSlice univ s w)
    (hF : F.IsLeftDirected κ N) (hJ : IsPreconnected J) (hw : ∀ t ∈ J, ∃ w, F.IsSlice univ t w)
    (hs : s ∈ J) (ht : t ∈ J) : F.IsSlice univ t w :=
  ((h.restrict hF).of_isPreconnected hF hJ (fun _ _ => hF.isWall (by simp))
    (fun _ _ => hF.isWall (by simp)) (fun t ht => (hw t ht).imp fun _ h => h.restrict hF) hs
      ht).of_subset hF (subset_univ _) fun _ _ hx => abs_le.1 hx.le

theorem Reads.isSlice_left (h : F.Reads κ t₀ x D t₁ y) : F.IsSlice univ t₀ x := by
  cases h with
  | nil h slice => exact slice _ (left_mem_Icc.2 h)
  | cons h₀ h₁ below node above rest => exact below _ (left_mem_Ico.2 h₀)

theorem Reads.isSlice_right (h : F.Reads κ t₀ x D t₁ y) : F.IsSlice univ t₁ y := by
  induction h with
  | nil h slice => exact slice _ (right_mem_Icc.2 h)
  | cons _ _ _ _ _ _ ih => exact ih

/-- A foam is read in the same way when it is made smaller. -/
theorem Reads.half [Finite ι] (h : F.Reads κ (-1) x D 1 y) (hF : F.IsLeftDirected κ N) :
    (F.move 2 0 2 0).Reads κ (-1) x D 1 y := by
  have hT := isTransport_move hF (m := 2) (n := 2) (b' := 0) (c' := 0) (r := 1) (by norm_num)
    (by norm_num) le_rfl
  have hG := hF.move (m := 2) (n := 2) (b' := 0) (c' := 0) (by norm_num) (by norm_num)
  have h1 : (F.move 2 0 2 0).Reads κ (-1 / 2) x D (1 / 2) y := hT.reads (by norm_num)
    (by norm_num) (by norm_num; exact h)
  have hw : ∀ t ∈ Icc (-1 : ℝ) 1, 1 / 2 ≤ |t| → ∃ w, (F.move 2 0 2 0).IsSlice univ t w :=
    fun t ht ht' => (hF.ends (2 * t + 0) (by
      rw [add_zero, abs_mul, abs_two]
      linarith)).imp fun w hw => by simpa using hT.isSlice ht hw
  have h2 : ∀ t ∈ Icc (-1 : ℝ) (-1 / 2), (F.move 2 0 2 0).IsSlice univ t x := fun t ht =>
    h1.isSlice_left.of_forall hG isPreconnected_Icc (fun t ht => hw t ⟨ht.1, by linarith [ht.2]⟩
      (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])) (by norm_num) ht
  have h3 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, (F.move 2 0 2 0).IsSlice univ t y := fun t ht =>
    h1.isSlice_right.of_forall hG isPreconnected_Icc (fun t ht => hw t ⟨by linarith [ht.1], ht.2⟩
      (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)) (by norm_num) ht
  simpa using (h1.lower (by norm_num) h2).append (.nil (by norm_num) h3)

end FoamCat.SpaceFoam
