/-
Homeomorphisms of the plane that join two order isomorphisms of the line.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Positions
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.RowPictures

/-!
# Blends of two order isomorphisms of the line

In the strip between the heights `-2` and `0` a homeomorphism of the plane leads from one order
isomorphism of the line to another one. It carries uprights onto straight strands, and the arcs and
stars along the bricks between them onto arcs and stars between these strands.

* `FoamCat.Sl2.IsBlend`: such homeomorphisms.
* `FoamCat.Sl2.IsBlend.image_uprights`: straight strands.
* `FoamCat.Sl2.IsBlend.isSideArc`, `FoamCat.Sl2.IsBlend.isSideStar`: arcs and stars.
-/

open Set Jordan Skein.WebDrawing

namespace FoamCat.Sl2

/-- The legs of a vertex at two neighbouring columns. -/
def brickLeg (A : ℝ) : Fin 3 → Set ℂ :=
  ![upright A 0 (-1 / 2) ∪ (bar A ∪ upright (A + 1) (-3 / 2) (-1 / 2)), upright (A + 1) (-1 / 2) 0,
    bar (A + 1) ∪ upright (A + 1 + 1) (-3 / 2) 0]

/-- The homeomorphism `Λ` of the plane joins two order isomorphisms of the line: it is given by the
first one below the height `-2` and by the second one above the real line. -/
def IsBlend (θ θ' : ℝ ≃o ℝ) (Λ : ℂ ≃ₜ ℂ) : Prop := ∀ z, Λ z =
  ⟨(1 - ramp (-2) z.im) * θ z.re + ramp (-2) z.im * θ' z.re, z.im⟩

namespace IsBlend

variable {θ θ' : ℝ ≃o ℝ} {Λ : ℂ ≃ₜ ℂ} {a m n r : ℕ} {z : ℂ}

/-- Heights are kept. -/
theorem im_eq (h : IsBlend θ θ' Λ) (z : ℂ) : (Λ z).im = z.im := by rw [h z]

/-- Below it is the first isomorphism. -/
theorem of_le (h : IsBlend θ θ' Λ) (hz : z.im ≤ -2) : Λ z = ⟨θ z.re, z.im⟩ := by
  rw [h z, ramp_of_le hz]
  simp

/-- Above it is the second isomorphism. -/
theorem of_ge (h : IsBlend θ θ' Λ) (hz : 0 ≤ z.im) : Λ z = ⟨θ' z.re, z.im⟩ := by
  rw [h z, ramp_of_ge (by linarith)]
  simp

/-- The images of the points of a vertical line. -/
theorem re_eq_iff (h : IsBlend θ θ' Λ) {x p q : ℝ} (hp : θ x = p) (hq : θ' x = q) :
    (Λ z).re = (1 - ramp (-2) z.im) * p + ramp (-2) z.im * q ↔ z.re = x := by
  have e : (Λ ⟨x, z.im⟩).re = (1 - ramp (-2) z.im) * p + ramp (-2) z.im * q := by
    rw [h, hp, hq]
  rw [← e]
  constructor
  · intro h'
    exact congrArg Complex.re (Λ.injective (Complex.ext h' (by rw [h.im_eq, h.im_eq])))
  · rintro rfl
    rfl

/-- The images of points between two vertical lines. -/
theorem mem_Ioo (h : IsBlend θ θ' Λ) {A B : ℝ} (h₁ : a - 1 < θ A) (h₂ : a - 1 < θ' A)
    (h₃ : θ B < a + m) (h₄ : θ' B < a + n) (hz : z.re ∈ Icc A B) :
    (Λ z).re ∈ Ioo (a - 1 : ℝ) (a + gain m n (-2) z.im) := by
  obtain ⟨k₁, k₂⟩ := ramp_mem (-2) z.im
  have e₁ := θ.monotone hz.1
  have e₂ := θ'.monotone hz.1
  have e₃ := θ.monotone hz.2
  have e₄ := θ'.monotone hz.2
  rw [h z, gain]
  rcases k₁.eq_or_lt with k | k
  · rw [← k]
    constructor <;> simp only <;> linarith
  · constructor <;> simp only <;> nlinarith

/-- The images of the uprights. -/
theorem image_uprights (h : IsBlend θ θ' Λ) {X Y : ℕ → ℤ}
    (hX : ∀ k < a, θ (X k) = k ∧ θ' (X k) = k)
    (hY : ∀ k < r, θ (Y k) = a + m + k ∧ θ' (Y k) = a + n + k) :
    Λ '' uprights {i | (∃ k < a, i = X k) ∨ ∃ k < r, i = Y k} =
      sideStrands 2 a r (gain m n (-2)) := by
  have key (z : ℂ) : Λ z ∈ sideStrands 2 a r (gain m n (-2)) ↔
      z ∈ uprights {i | (∃ k < a, i = X k) ∨ ∃ k < r, i = Y k} := by
    simp only [sideStrands, uprights, mem_ofPred_eq, h.im_eq]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · refine ⟨X k, .inl ⟨k, hk, rfl⟩, (h.re_eq_iff (hX k hk).1 (hX k hk).2).1 ?_⟩
        rw [e]
        ring
      · refine ⟨Y k, .inr ⟨k, hk, rfl⟩, (h.re_eq_iff (hY k hk).1 (hY k hk).2).1 ?_⟩
        rw [e, gain]
        ring
    · rintro ⟨i, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, e⟩
      · refine .inl ⟨k, hk, ?_⟩
        rw [(h.re_eq_iff (hX k hk).1 (hX k hk).2).2 e]
        ring
      · refine .inr ⟨k, hk, ?_⟩
        rw [(h.re_eq_iff (hY k hk).1 (hY k hk).2).2 e, gain]
        ring
  ext w
  obtain ⟨z, rfl⟩ := Λ.surjective w
  rw [Λ.injective.mem_set_image, key]

/-- The arc along the bar of a column is carried onto an arc between the strands beside it. -/
theorem isSideArc (h : IsBlend θ θ' Λ) {A u v : ℝ} (h₁ : a - 1 < θ A) (h₂ : a - 1 < θ' A)
    (h₃ : θ (A + 1) < a + m) (h₄ : θ' (A + 1) < a + n) (hu : u = 0 ∨ u = -2)
    (hv : v = 0 ∨ v = -2) :
    IsSideArc 2 a (gain m n (-2)) (Λ ⟨A, u⟩) (Λ ⟨A + 1, v⟩)
      (Λ '' (upright A u (-1 / 2) ∪ (bar A ∪ upright (A + 1) (-3 / 2) v))) := by
  refine ⟨continuous_gain .., fun y _ => gain_nonneg .., (isArc_upright_bar_upright A ?_ ?_).image
    Λ.continuous.continuousOn Λ.injective.injOn, ⟨by rwa [h.im_eq], by rwa [h.im_eq]⟩, ?_⟩
  · rcases hu with rfl | rfl <;> norm_num
  · rcases hv with rfl | rfl <;> norm_num
  rintro - ⟨z, hz, rfl⟩
  have hz' : z.re ∈ Icc A (A + 1) ∧ (z = ⟨A, u⟩ ∨ z = ⟨A + 1, v⟩ ∨ z.im ∈ Ioo (-2) 0) := by
    rcases hz with ⟨rfl, hz⟩ | ⟨hz, e⟩ | ⟨e, hz⟩
    · refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
      rcases hu with rfl | rfl
      · rw [uIcc_of_ge (by norm_num)] at hz
        exact hz.2.eq_or_lt.imp (fun h => Complex.ext rfl h) fun h => .inr ⟨by linarith [hz.1], h⟩
      · rw [uIcc_of_le (by norm_num)] at hz
        exact hz.1.eq_or_lt.imp (fun h => Complex.ext rfl h.symm) fun h =>
          .inr ⟨h, by linarith [hz.2]⟩
    · exact ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩,
        .inr (.inr ⟨by linarith [hz.1], by linarith [hz.2]⟩)⟩
    · refine ⟨⟨by linarith, by linarith⟩, .inr ?_⟩
      rcases hv with rfl | rfl
      · rw [uIcc_of_le (by norm_num)] at hz
        exact hz.2.eq_or_lt.imp (fun h => Complex.ext e h) fun h => ⟨by linarith [hz.1], h⟩
      · rw [uIcc_of_ge (by norm_num)] at hz
        exact hz.1.eq_or_lt.imp (fun h => Complex.ext e h.symm) fun h => ⟨h, by linarith [hz.2]⟩
  refine ⟨?_, hz'.2.imp (congrArg Λ) (Or.imp (congrArg Λ) fun h' => by rwa [h.im_eq])⟩
  rw [h.im_eq]
  exact h.mem_Ioo h₁ h₂ h₃ h₄ hz'.1

/-- The star at two neighbouring columns is carried onto a star between the strands beside it. -/
theorem isSideStar (h : IsBlend θ θ' Λ) {A : ℝ} (h₁ : a - 1 < θ A) (h₂ : a - 1 < θ' A)
    (h₃ : θ (A + 2) < a + m) (h₄ : θ' (A + 2) < a + n) :
    IsSideStar 2 a (gain m n (-2)) (Λ ⟨A + 1, -1 / 2⟩) (fun j : Fin 3 => Λ ⟨A + (j : ℕ), 0⟩)
      fun j => Λ '' brickLeg A j := by
  have hleg (j : Fin 3) : ∀ z ∈ brickLeg A j, z.re ∈ Icc A (A + 2) ∧
      (z = ⟨A + (j : ℕ), 0⟩ ∨ z.im ∈ Ioo (-2) 0) := by
    have key {x y : ℝ} (hy : y ∈ Ioo (-2 : ℝ) 0) {z : ℂ} (hz : z ∈ upright x y 0) :
        z = ⟨x, 0⟩ ∨ z.im ∈ Ioo (-2) 0 := by
      obtain ⟨e, hz⟩ := hz
      rw [uIcc_of_le hy.2.le] at hz
      exact hz.2.eq_or_lt.imp (fun h => Complex.ext e h) fun h => ⟨by linarith [hz.1, hy.1], h⟩
    have hb {x : ℝ} {z : ℂ} (hz : z ∈ bar x) : z.re ∈ Icc x (x + 1) ∧ z.im ∈ Ioo (-2) 0 :=
      ⟨⟨by linarith [hz.2, hz.1.2], by linarith [hz.2, hz.1.1]⟩, by linarith [hz.1.1],
        by linarith [hz.1.2]⟩
    fin_cases j
    · rintro z (hz | hz | ⟨e, hz⟩)
      · refine ⟨⟨hz.1.ge, by linarith [hz.1]⟩, ?_⟩
        rw [upright, uIcc_comm] at hz
        simpa using key (by norm_num) hz
      · exact ⟨⟨(hb hz).1.1, by linarith [(hb hz).1.2]⟩, .inr (hb hz).2⟩
      · rw [uIcc_of_le (by norm_num)] at hz
        exact ⟨⟨by linarith, by linarith⟩, .inr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    · intro z hz
      exact ⟨⟨by linarith [hz.1], by linarith [hz.1]⟩, by simpa using key (by norm_num) hz⟩
    · rintro z (hz | hz)
      · exact ⟨⟨by linarith [(hb hz).1.1], by linarith [(hb hz).1.2]⟩, .inr (hb hz).2⟩
      · refine ⟨⟨by linarith [hz.1], by linarith [hz.1]⟩, ?_⟩
        have := key (by norm_num) hz
        rw [add_assoc, one_add_one_eq_two] at this
        exact this
  have harc (j : Fin 3) : IsArc (brickLeg A j) ⟨A + 1, -1 / 2⟩ ⟨A + (j : ℕ), 0⟩ := by
    fin_cases j
    · simpa [brickLeg] using (isArc_upright_bar_upright A (u := 0) (v := -1 / 2) (by norm_num)
        (by norm_num)).symm
    · simpa [brickLeg] using isArc_upright (A + 1) (u := -1 / 2) (v := 0) (by norm_num)
    · simpa [brickLeg, add_assoc, one_add_one_eq_two] using
        isArc_bar_upright (A + 1) (v := 0) (by norm_num)
  have hinter {i j : Fin 3} (hij : i < j) {z : ℂ} (hi : z ∈ brickLeg A i) (hj : z ∈ brickLeg A j) :
      z = ⟨A + 1, -1 / 2⟩ := by
    have hu {x y y' : ℝ} (hy : y ≤ y') {z : ℂ} (hz : z ∈ upright x y y') :
        z.re = x ∧ y ≤ z.im ∧ z.im ≤ y' := by
      rwa [upright, uIcc_of_le hy] at hz
    have h₀ (hz : z ∈ brickLeg A 0) :
        z.re = A ∨ z ∈ bar A ∨ z.re = A + 1 ∧ -3 / 2 ≤ z.im ∧ z.im ≤ -1 / 2 :=
      hz.imp (fun h => h.1) (Or.imp_right (hu (by norm_num)))
    have h₁ (hz : z ∈ brickLeg A 1) : z.re = A + 1 ∧ -1 / 2 ≤ z.im ∧ z.im ≤ 0 := hu (by norm_num) hz
    have h₂ (hz : z ∈ brickLeg A 2) : z ∈ bar (A + 1) ∨ z.re = A + 2 :=
      hz.imp_right fun h => by rw [h.1]; ring
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ i = 1 ∧ j = 2 := by omega
    · obtain ⟨e, k₁, -⟩ := h₁ hj
      rcases h₀ hi with k | k | k
      exacts [by linarith, by linarith [k.2], Complex.ext e (by linarith [k.2.2])]
    · rcases h₀ hi with k | k | k <;> rcases h₂ hj with k' | k'
      exacts [by linarith [k'.2, k'.1.2], by linarith, by linarith [k.2, k'.2],
        by linarith [k.2, k.1.1], Complex.ext k.1 (by simp only; linarith [k'.2, k.1]), by linarith]
    · obtain ⟨e, -⟩ := h₁ hi
      rcases h₂ hj with k | k
      exacts [Complex.ext e (by simp only; linarith [k.2]), by linarith]
  refine ⟨continuous_gain .., fun y _ => gain_nonneg .., ⟨by rw [h.im_eq]; norm_num, ?_⟩,
    fun j => (harc j).image Λ.continuous.continuousOn Λ.injective.injOn,
    fun j => .inl (by rw [h.im_eq]), ?_, fun i j hij => ?_⟩
  · rw [h.im_eq]
    exact h.mem_Ioo h₁ h₂ h₃ h₄ ⟨by linarith, by linarith⟩
  · rintro j - ⟨z, hz, rfl⟩
    refine ⟨?_, (hleg j z hz).2.imp (congrArg Λ) fun h' => by rwa [h.im_eq]⟩
    rw [h.im_eq]
    exact h.mem_Ioo h₁ h₂ h₃ h₄ (hleg j z hz).1
  · rw [← image_inter Λ.injective, ← image_singleton]
    congr 1
    refine Subset.antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨(harc i).left_mem, (harc j).left_mem⟩)
    exact hij.lt_or_gt.elim (fun h => hinter h hz.1 hz.2) fun h => hinter h hz.2 hz.1

end IsBlend

end FoamCat.Sl2
