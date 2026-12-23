/-
The rotation on the pairings of the Temperley–Lieb planar algebra.
-/
import Canon.Lemmas.TemperleyLieb.BoxOperations
import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.Published2.AnnularTangle

/-!
# The rotation of pairings

The compatible colourings of the value of a tangle in the Temperley–Lieb planar algebra are computed
slice by slice.  For the rotation they are the colourings that the turned pairing has.

## Main results

* `Published2.AnnularTangle.isRel_rotation`: the compatible colourings of a turned pairing.
-/

open ShadedPlanar TemperleyLiebB

namespace Published2.AnnularTangle

variable {ι : Type} {X : ι → Colour} {s : Bool} {x : ∀ i, TemperleyLiebSpace (X i)} {c : ℕ}

/-- Writing the number of points in another way does not change the compatible colourings. -/
theorem isRel_subst {a b : ℕ} (h : a = b) {v : Diagram 0 a →₀ ℂ}
    {R : (ℕ → Bool) → (ℕ → Bool) → Prop} (hv : IsRel v R) : IsRel (h ▸ v : Diagram 0 b →₀ ℂ) R := by
  subst h
  exact hv

/-- The compatible colourings of a slice, from those of what it draws between its two edges. -/
theorem isRel_layer {g : Slice ι} (h : g.Fits X s c) {R : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hR : IsRel (g.filling x) R) :
    IsRel (g.layer x h) fun A B => ((∀ t < g.pos, A t = B t) ∧
      R (fun t => A (g.pos + t)) fun t => B (g.pos + t)) ∧
        ∀ t < c - g.pos - g.inp, A (g.pos + g.inp + t) = B (g.pos + g.out X + t) := by
  obtain ⟨D, hD, h'⟩ := ((isRel_id (k := ℂ) g.pos).tensor hR).tensor
    (isRel_id (k := ℂ) (c - g.pos - g.inp))
  unfold Slice.layer
  rw [hD, Finsupp.mapDomain_single]
  exact isRel_single_cast _ _ ⟨D, rfl, h'⟩

/-- The colourings of a minimum. -/
theorem isRel_layer_min {p : ℕ} (h : (Slice.min p : Slice ι).Fits X s c) :
    IsRel ((Slice.min p).layer x h) fun A B => (∀ t < p, A t = B t) ∧ B p = B (p + 1) ∧
      ∀ t, p ≤ t → t < c → A t = B (t + 2) := by
  refine (isRel_layer h (isRel_box Diagram.cup)).congr fun A B => ?_
  rw [boxCompat_cup, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h t h₁ h₂ => ?_, fun h t ht => ?_⟩)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have := h t (by change t < c - p - 0; omega)
    exact this.trans (congrArg B (Nat.add_right_comm p 2 t))
  · change t < c - p - 0 at ht
    exact (h (p + t) (Nat.le_add_right p t) (by omega)).trans
      (congrArg B (Nat.add_right_comm p t 2))

/-- The colourings of a maximum. -/
theorem isRel_layer_max {p : ℕ} (h : (Slice.max p : Slice ι).Fits X s c) :
    IsRel ((Slice.max p).layer x h) fun A B => (∀ t < p, A t = B t) ∧ A p = A (p + 1) ∧
      ∀ t, p ≤ t → t + 2 < c → A (t + 2) = B t := by
  have h₀ : IsRel ((Slice.max p : Slice ι).filling x) fun A _ => A 0 = A 1 :=
    ⟨Diagram.arcDown, rfl, fun A B => ⟨fun h => h (.inl (1 : Fin 2)), fun h => by
      rintro (i | i)
      · fin_cases i
        exacts [h.symm, h]
      · exact i.elim0⟩⟩
  refine (isRel_layer h h₀).congr fun A B => ?_
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h t h₁ h₂ => ?_, fun h t ht => ?_⟩)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have := h t (by change t < c - p - 2; omega)
    exact (congrArg A (Nat.add_right_comm p t 2)).trans this
  · change t < c - p - 2 at ht
    exact (congrArg A (Nat.add_right_comm p 2 t)).trans
      (h (p + t) (Nat.le_add_right p t) (by omega))

/-- The colourings of a disc that holds a pairing. -/
theorem isRel_layer_disc {p : ℕ} {i : ι} (h : (Slice.disc p i).Fits X s c)
    {D : Diagram 0 (2 * (X i).2)} (hD : x i = Finsupp.single D 1) :
    IsRel ((Slice.disc p i).layer x h) fun A B => (∀ t < p, A t = B t) ∧
      D.BoxCompat (fun t => B (p + t)) ∧ ∀ t, p ≤ t → t < c → A t = B (t + 2 * (X i).2) := by
  refine (isRel_layer h (by
    change IsRel (x i) _
    rw [hD]
    exact isRel_box D)).congr fun A B => ?_
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h t h₁ h₂ => ?_, fun h t ht => ?_⟩)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have := h t (by change t < c - p - 0; omega)
    exact this.trans (congrArg B (Nat.add_right_comm p _ t))
  · change t < c - p - 0 at ht
    exact (h (p + t) (Nat.le_add_right p t) (by omega)).trans
      (congrArg B (Nat.add_right_comm p t _))

/-- **The rotation of pairings.**  The compatible colourings of a turned pairing. -/
theorem isRel_rotation (δ : ℝ) {m : ℕ} (D : Diagram 0 (2 * (m + 1))) :
    IsRel ((temperleyLieb δ).act (rotation s m) fun _ => Finsupp.single D 1) fun _ B =>
      D.BoxCompat fun t => B ((t + 2) % (2 * (m + 1))) := by
  have hv := (rotation s m).valid
  -- two strings that will pass below the disc
  have h₁ : IsRel _ fun _ B : ℕ → Bool => B 0 = B 1 :=
    (IsRel.comp (δ : ℂ) (isRel_box (k := ℂ) (Diagram.id 0))
      (isRel_layer_min (x := fun _ => Finsupp.single D 1) hv.1) (fun A _ => A)
      fun _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)).congr fun A B =>
    ⟨fun h => h.2.2.1, fun h => ⟨boxCompat_id_zero _, fun _ h => absurd h (Nat.not_lt_zero _), h,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  have h₂ : IsRel _ fun _ B : ℕ → Bool => B 0 = B 3 ∧ B 1 = B 2 :=
    (IsRel.comp (δ : ℂ) h₁ (isRel_layer_min (x := fun _ => Finsupp.single D 1) hv.2.1)
      (fun _ B t => if t < 1 then B t else B (t + 2)) (by
        rintro - A B - ⟨h, -, h'⟩ i (hi : i < 2)
        split_ifs with h₀
        exacts [h i h₀, h' i (not_lt.1 h₀) hi])).congr fun _ B =>
    ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, fun t ht => if_pos ht, h.2,
      fun t ht _ => if_neg (not_lt.2 ht)⟩⟩
  have h₃ : IsRel _ fun _ B : ℕ → Bool => (B 0 = B (3 + 2 * (m + 1)) ∧
      B 1 = B (2 + 2 * (m + 1))) ∧ D.BoxCompat fun t => B (2 + t) :=
    (IsRel.comp (δ : ℂ) h₂ (isRel_layer_disc (x := fun _ => Finsupp.single D 1) hv.2.2.1 rfl)
      (fun _ B t => if t < 2 then B t else B (t + 2 * (m + 1))) (by
        rintro - A B - ⟨h, -, h'⟩ i (hi : i < 4)
        split_ifs with h₀
        exacts [h i h₀, h' i (not_lt.1 h₀) hi])).congr fun _ B =>
    ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, fun t ht => if_pos ht, h.2,
      fun t ht _ => if_neg (not_lt.2 ht)⟩⟩
  have h₄ : IsRel _ fun _ B : ℕ → Bool => B 0 = B (2 * m + 3) ∧
      D.BoxCompat fun t => if t < 2 * m + 1 then B (2 + t) else B 1 :=
    (IsRel.comp (δ : ℂ) h₃ (isRel_layer_max (x := fun _ => Finsupp.single D 1) hv.2.2.2.1)
      (fun _ B t => if t < 2 * m + 3 then B t else if t < 2 * m + 5 then B 1 else B (t - 2)) (by
        rintro - A B ⟨⟨h₀, h₁⟩, -⟩ ⟨h, h', h''⟩ i hi
        have h₅ : A (2 * m + 4) = B 1 :=
          (congrArg A (by omega)).trans (h₁.symm.trans (h 1 (by omega)))
        split_ifs with h₂ h₃
        · exact h i h₂
        · obtain rfl | rfl : i = 2 * m + 3 ∨ i = 2 * m + 4 := by omega
          exacts [h'.trans h₅, h₅]
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h₃)
          exact h'' (i + (2 * m + 3)) (by omega) hi)).congr fun _ B => by
    have e : (D.BoxCompat fun t => if 2 + t < 2 * m + 3 then B (2 + t) else
        if 2 + t < 2 * m + 5 then B 1 else B (2 + t - 2)) ↔
          D.BoxCompat fun t => if t < 2 * m + 1 then B (2 + t) else B 1 :=
      Diagram.BoxCompat.congr D fun t ht => by split_ifs <;> first | rfl | omega
    have e₀ : (if 3 + 2 * (m + 1) < 2 * m + 3 then B (3 + 2 * (m + 1)) else
        if 3 + 2 * (m + 1) < 2 * m + 5 then B 1 else B (3 + 2 * (m + 1) - 2)) = B (2 * m + 3) := by
      rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg B (by omega)
    refine ⟨fun h => ⟨h.1.1.1.trans e₀, e.1 h.1.2⟩, fun h => ⟨⟨⟨h.1.trans e₀.symm, ?_⟩, e.2 h.2⟩,
      fun t ht => if_pos ht, ?_, fun t ht _ => ?_⟩⟩
    · change B 1 = if 2 + 2 * (m + 1) < 2 * m + 3 then _ else if 2 + 2 * (m + 1) < 2 * m + 5 then _
        else _
      rw [if_neg (by omega), if_pos (by omega)]
    · dsimp only
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
  have h₅ : IsRel _ fun _ B : ℕ → Bool => D.BoxCompat fun t => B ((t + 2) % (2 * (m + 1))) :=
    (IsRel.comp (δ : ℂ) h₄ (isRel_layer_max (x := fun _ => Finsupp.single D 1) hv.2.2.2.2.1)
      (fun _ B t => if t < 2 * m + 2 then B t else B 0) (by
        rintro - A B ⟨h₀, -⟩ ⟨h, h', -⟩ i hi
        have h₅ : A (2 * m + 3) = B 0 := h₀.symm.trans (h 0 (by omega))
        split_ifs with h₂
        · exact h i h₂
        · have hi : i < 2 * m + 4 := hi.trans_eq (by
            change 0 + 2 + 2 + 2 * (m + 1) - 2 = _
            omega)
          obtain rfl | rfl : i = 2 * m + 2 ∨ i = 2 * m + 3 := by omega
          exacts [h'.trans h₅, h₅])).congr fun _ B => by
    have e : (D.BoxCompat fun t => if t < 2 * m + 1 then
        if 2 + t < 2 * m + 2 then B (2 + t) else B 0 else if 1 < 2 * m + 2 then B 1 else B 0) ↔
          D.BoxCompat fun t => B ((t + 2) % (2 * (m + 1))) :=
      Diagram.BoxCompat.congr D fun t ht => by
        obtain h | rfl | rfl : t < 2 * m ∨ t = 2 * m ∨ t = 2 * m + 1 := by omega
        · rw [if_pos (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
        · rw [if_pos (by omega), if_neg (by omega)]
          exact congrArg B (Nat.mod_self _).symm
        · rw [if_neg (by omega), if_pos (by omega),
            show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun h => e.1 h.1.2, fun h => ⟨⟨?_, e.2 h⟩, fun t ht => if_pos ht, ?_, fun t ht h => ?_⟩⟩
    · dsimp only
      rw [if_pos (by omega), if_neg (by omega)]
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
    · change t + 2 < 0 + 2 + 2 + 2 * (m + 1) - 2 at h
      omega
  exact isRel_subst _ h₅

end Published2.AnnularTangle
