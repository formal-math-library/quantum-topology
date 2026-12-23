/-
Rows of strands that move by one column.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Hops
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Layers
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Stacks

/-!
# Rows of strands that move by one column

Strands at the positions `X` are followed by the same strands at the positions `Y`. If one strand
has moved by one column, then the heights of one column change, and the picture of the two rows is
carried onto straight strands.

* `FoamCat.Sl2.IsHop.exists_draws`: the picture.
* `FoamCat.Sl2.IsHop.isClose`: the edges between the two rows.
-/

open Set Jordan Skein.WebDrawing Function

/-- An arc between strands, read backwards. -/
theorem Skein.WebDrawing.IsSideArc.symm {h : ℝ} {l : ℕ} {g : ℝ → ℝ} {p q : ℂ} {A : Set ℂ}
    (H : IsSideArc h l g p q A) : IsSideArc h l g q p A :=
  ⟨H.continuous, H.nonneg, H.isArc.symm, H.ends.symm, fun z hz =>
    ⟨(H.mem z hz).1, or_left_comm.1 (H.mem z hz).2⟩⟩

namespace FoamCat.Sl2

variable {t : List ℤ} {X Y : ℤ → ℤ} {θ θ' : ℝ ≃o ℝ} {i j k : ℤ}

/-- The height of a column depends on the strands on its left. -/
theorem level_eq_of_le_iff (h : ∀ k, X k ≤ i ↔ Y k ≤ j) : level X t i = level Y t j := by
  induction t generalizing X Y with
  | nil => rfl
  | cons c t ih => rw [level_cons, level_cons, if_congr (h 0) rfl rfl, ih fun k => h (k + 1)]

/-- The height does not change between two strands. -/
theorem level_sub_one (hX : StrictMono X) (h₁ : X k < i) (h₂ : i < X (k + 1)) :
    level X t (i - 1) = level X t i := level_eq_of_le_iff fun j => by
  rcases le_or_gt j k with h | h
  · have := hX.monotone h
    omega
  · have := hX.monotone (Int.add_one_le_of_lt h)
    omega

/-- A strand that moves to the right changes one column. -/
theorem level_of_right (hY : StrictMono Y) (h : ∀ j ≠ k, X j = Y j) (hk : Y k = X k + 1)
    (h₁ : Y (k - 1) < X k) :
    level Y t = update (level X t) (X k) (level X t (X k - 1)) := by
  have key {i : ℤ} (hi : i ≠ X k) : level Y t i = level X t i := level_eq_of_le_iff fun j => by
    rcases eq_or_ne j k with rfl | hj
    · omega
    · rw [h j hj]
  refine eq_update_iff.2 ⟨?_, fun i hi => key hi⟩
  rw [← level_sub_one hY h₁ (by rw [sub_add_cancel]; omega), key (by omega)]

/-- A strand that moves to the left changes one column. -/
theorem level_of_left (hY : StrictMono Y) (h : ∀ j ≠ k, X j = Y j) (hk : Y k = X k - 1)
    (h₁ : X k < Y (k + 1)) :
    level Y t = update (level X t) (Y k) (level X t (Y k + 1)) := by
  have key {i : ℤ} (hi : i ≠ Y k) : level Y t i = level X t i := level_eq_of_le_iff fun j => by
    rcases eq_or_ne j k with rfl | hj
    · omega
    · rw [h j hj]
  refine eq_update_iff.2 ⟨?_, fun i hi => key hi⟩
  have := level_sub_one (t := t) hY (lt_add_one (Y k)) (by omega)
  rw [add_sub_cancel_right] at this
  rw [this, key (by omega)]

/-- The strands of a repeated row are uprights. -/
theorem rowPicture_self (hX : StrictMono X) (ht : ∀ c ∈ t, c ≠ 0) :
    rowPicture (level X t) (level X t) = uprights {i | ∃ k < t.length, i = X (k : ℕ)} := by
  ext z
  rw [mem_rowPicture_self]
  simp only [uprights, mem_ofPred_eq, level_ne_iff hX ht, and_comm]

/-- If no strand moves, then the heights are the same. If the strand `a` moves by one column, then
the heights of one column change. -/
theorem IsHop.exists_eq (h : IsHop t.length X Y) :
    ((∀ k : ℕ, k < t.length → X k = Y k) ∧ level Y t = level X t) ∨
    ∃ a r : ℕ, t.length = a + 1 + r ∧
      (KeepsSides X Y a 1 1 r (X a) (X a + 1) ∧ Y a = X a + 1 ∧
        level Y t = update (level X t) (X a) (level X t (X a - 1)) ∨
      KeepsSides X Y a 1 1 r (Y a) (Y a + 1) ∧ X a = Y a + 1 ∧
        level Y t = update (level X t) (Y a) (level X t (Y a + 1))) := by
  obtain ⟨hX, hY, h | ⟨a, h₀, h₁, h, hk⟩⟩ := h
  · have h (k : ℕ) (hk : k < t.length) := h k (by omega) (by omega)
    exact .inl ⟨h, funext fun i => (level_congr h).symm⟩
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
  have h₂ := hX (lt_add_one (a : ℤ))
  have h₃ := hX (sub_one_lt (a : ℤ))
  have h₄ := hY (lt_add_one (a : ℤ))
  have h₅ := hY (sub_one_lt (a : ℤ))
  have e₁ := h (a + 1) (by omega)
  have e₂ := h (a - 1) (by omega)
  have K (A : ℤ) (hA : A ≤ X a ∧ X a ≤ A + 1) (hA' : A ≤ Y a ∧ Y a ≤ A + 1) (hXY : X a ≠ Y a) :
      KeepsSides X Y a 1 1 (t.length - (a + 1)) A (A + 1) := by
    refine ⟨hX, hY, fun k hk => (h k (by omega)).symm, fun k hk => (h _ (by omega)).symm, by omega,
      by push_cast; omega, fun k hk hk' => ?_⟩
    obtain rfl : k = a := by omega
    exact hA
  refine .inr ⟨a, t.length - (a + 1), by omega, hk.imp (fun hk => ?_) fun hk => ?_⟩
  · exact ⟨K _ (by omega) (by omega) (by omega), hk, level_of_right hY h hk (by omega)⟩
  · exact ⟨K _ (by omega) (by omega) (by omega), by omega, level_of_left hY h hk (by omega)⟩

/-- Strands that move by one column are carried onto straight strands. -/
theorem IsHop.exists_draws (h : IsHop t.length X Y) (ht : ∀ c ∈ t, c ≠ 0)
    (hθ : ∀ k : ℤ, θ (X k) = k) (hθ' : ∀ k : ℤ, θ' (Y k) = k) :
    ∃ ψ, CarriesRows (level X t) (level Y t) θ θ' (vertical 2 t.length) ∅ ψ := by
  obtain ⟨h', e⟩ | ⟨a, r, hr, hK⟩ := h.exists_eq
  · obtain ⟨Λ, hΛ⟩ := exists_blend θ θ'
    have hΛ : IsBlend θ θ' Λ := hΛ
    refine ⟨Λ, hΛ.joins (φ := .refl ℂ) fun _ _ => rfl, ?_, by rw [e, rowNodes_self, image_empty]⟩
    have := hΛ.image_uprights (a := t.length) (m := 0) (n := 0) (r := 0) (X := fun k => X k)
      (Y := fun k => X k) (fun k hk => ⟨by simpa using hθ k, ?_⟩) nofun
    · rw [e, rowPicture_self h.1 ht]
      simpa [sideStrands, Skein.WebDrawing.vertical] using this
    · simpa [h' k hk] using hθ' k
  have hv := isSideArc_vertical (h := 2) two_pos a
  have ha := hθ a
  have ha' := hθ' a
  rw [Int.cast_natCast] at ha ha'
  have hne := (level_ne_iff h.1 ht (i := X a)).2 ⟨a, by omega, rfl⟩
  rw [hr, vertical_eq]
  obtain ⟨K, hk, e⟩ | ⟨K, hk, e⟩ := hK
  · have h₁ := level_sub_one (t := t) K.lower (lt_add_one (X a)) (by simpa using K.lt_right.1)
    rw [hk] at ha'
    push_cast at ha'
    rw [add_sub_cancel_right] at h₁
    rw [e]
    exact K.exists_arc ht hr hθ hθ' hne (.inr ⟨rfl, rfl⟩) (.inl ⟨h₁.symm, rfl⟩) hv
      ⟨by simp, by simp⟩ (.inr ⟨rfl, by rw [ha]⟩) (.inl ⟨rfl, by rw [ha']⟩)
  · have h₁ := level_sub_one (t := t) K.lower (K.lt_left.1) (by rw [sub_add_cancel]; omega)
    rw [hk] at ha hne
    push_cast at ha
    rw [add_sub_cancel_right] at hne
    rw [e]
    exact K.exists_arc ht hr hθ hθ' hne.symm (.inl ⟨h₁, rfl⟩) (.inr ⟨rfl, rfl⟩) hv.symm
      ⟨by simp, by simp⟩ (.inl ⟨rfl, by rw [ha']⟩) (.inr ⟨rfl, by rw [ha]⟩)

/-- The edges between the two rows are labelled at most `2`. -/
theorem IsHop.isClose (h : IsHop t.length X Y) (ht : ∀ c ∈ t, c.natAbs ≤ 2) :
    IsClose (level X t) (level Y t) := by
  have hT := natAbs_level_sub_le h.1 ht
  obtain ⟨-, e⟩ | ⟨a, r, hr, ⟨K, hk, e⟩ | ⟨K, hk, e⟩⟩ := h.exists_eq
  · rw [e]
    exact ⟨by simp, fun i => ⟨hT i, by simp, hT i⟩⟩
  · rw [e]
    have := level_sub_one (t := t) K.lower (lt_add_one (X a)) (by simpa using K.lt_right.1)
    refine isClose_update hT (hT _) ?_
    rw [← this, add_sub_cancel_right]
    exact hT _
  · rw [e]
    refine isClose_update hT ?_ (by simp)
    have := hT (Y a + 1)
    rwa [add_sub_cancel_right, ← neg_sub, Int.natAbs_neg] at this

end FoamCat.Sl2
