/-
The summands of the square and of the cube of the generator, by their weights.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Hook
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Weights
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Neighbours of the generator

* `TubaWenzl.IsVectorLabelling.square`, `TubaWenzl.IsVectorLabelling.square_one`: the weights of the
  simple summands of `X ⊗ X`.
* `TubaWenzl.IsVectorLabelling.exists_mem_of_hook`: two summands of `V ⊗ V` with a common neighbour
  besides `V` give the weight `2 ε₁ + ε₂`.
* `TubaWenzl.IsVectorLabelling.loop_of_hook`: for `𝔰𝔬₃` they give a loop at the weight `2`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe v u

namespace TubaWenzl

variable {n : ℕ} {S loop : Set (Fin n → ℤ)}

/-- The ways to add a weight of the vector representation. -/
def IsVectorNeighbour (loop : Set (Fin n → ℤ)) (x y : Fin n → ℤ) : Prop :=
  y = x ∧ x ∈ loop ∨ VectorStep x y

section Weights

variable {i₀ i₁ : Fin n}

/-- A step from `0` to a dominant weight leads to `ε₁`. -/
theorem VectorStep.eq_single {x : Fin n → ℤ} (h : VectorStep 0 x) (h0 : 0 ≤ x i₀)
    (h1 : ∀ i, |x i| ≤ x i₀) : x = Pi.single i₀ 1 := by
  obtain ⟨i, hi⟩ := h
  by_cases hii : i = i₀
  · subst hii
    rcases hi with rfl | rfl
    · exact zero_add _
    · simp at h0
  · have := h1 i
    rcases hi with rfl | rfl <;> simp [Ne.symm hii] at this

/-- The neighbours of `ε₁`. -/
theorem IsVectorNeighbour.eq_of_single (h01 : i₁ ≠ i₀) (hl : Pi.single i₀ 1 ∉ loop) {x : Fin n → ℤ}
    (h : IsVectorNeighbour loop (Pi.single i₀ 1) x) (h1 : ∀ i, i ≠ i₀ → |x i| ≤ x i₁) :
    x = 0 ∨ x = Pi.single i₀ 2 ∨ x = Pi.single i₀ 1 + Pi.single i₁ 1 := by
  obtain ⟨-, h⟩ | ⟨i, hi⟩ := h
  · exact absurd h hl
  · by_cases hi0 : i = i₀
    · subst hi0
      rcases hi with rfl | rfl
      · exact .inr (.inl (by rw [← Pi.single_add]; rfl))
      · exact .inl (sub_self _)
    · by_cases hi1 : i = i₁
      · subst hi1
        rcases hi with rfl | rfl
        · exact .inr (.inr rfl)
        · have := h1 i h01
          simp [h01] at this
      · have := h1 i hi0
        rcases hi with rfl | rfl <;> simp [hi0, h01, Ne.symm hi1] at this

/-- The common neighbour of `2 ε₁` and `ε₁ + ε₂`. -/
theorem IsVectorNeighbour.common (h01 : i₁ ≠ i₀) {w : Fin n → ℤ}
    (h : IsVectorNeighbour loop (Pi.single i₀ 2) w)
    (h' : IsVectorNeighbour loop (Pi.single i₀ 1 + Pi.single i₁ 1) w) (hw : w ≠ Pi.single i₀ 1)
    (h1 : 0 ≤ w i₁) : w i₀ = 2 ∧ w i₁ = 1 := by
  have hne : w i₁ ≠ 0 := fun h0 => by
    obtain ⟨rfl, -⟩ | ⟨i, hi⟩ := h'
    · simp [h01] at h0
    · by_cases hi1 : i = i₁
      · subst hi1
        rcases hi with rfl | rfl
        · simp [h01] at h0
        · exact hw (add_sub_cancel_right _ _)
      · rcases hi with rfl | rfl <;> simp [h01, Ne.symm hi1] at h0
  obtain ⟨rfl, -⟩ | ⟨i, hi⟩ := h
  · simp [h01] at hne
  · by_cases hi1 : i = i₁
    · subst hi1
      rcases hi with rfl | rfl
      · simp [h01, h01.symm]
      · simp [h01] at h1
    · rcases hi with rfl | rfl <;> simp [h01, Ne.symm hi1] at hne

/-- In a dominant weight the first coordinate is the largest. -/
theorem dominant_of (h01 : i₁ ≠ i₀) (hS : ∀ x ∈ S, x i₁ ≤ x i₀ ∧ ∀ i, i ≠ i₀ → |x i| ≤ x i₁) :
    ∀ x ∈ S, 0 ≤ x i₀ ∧ ∀ i, |x i| ≤ x i₀ := fun x hx => by
  have h0 := ((abs_nonneg _).trans ((hS x hx).2 i₁ h01)).trans (hS x hx).1
  refine ⟨h0, fun i => ?_⟩
  by_cases hi : i = i₀
  · exact hi ▸ (abs_of_nonneg h0).le
  · exact ((hS x hx).2 i hi).trans (hS x hx).1

end Weights

section Labelling

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] {L : (Fin n → ℤ) → C} {X : C}

/-- The neighbours of a weight are the summands of the product with the generator. -/
theorem IsVectorLabelling.nontrivial_iff (hL : IsVectorLabelling S loop L X) {x y : Fin n → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) : Nontrivial (L y ⟶ L x ⊗ X) ↔ IsVectorNeighbour loop x y := by
  have hfin : ∀ X Y : C, Module.Finite ℂ (X ⟶ Y) := IsLocallyFinite.finite_hom
  rw [← finrank_pos_iff (R := ℂ), hL.finrank_hom x hx y hy, IsVectorNeighbour]
  by_cases hyx : y = x
  · subst hyx
    have : ¬VectorStep y y := fun h => h.ne rfl
    by_cases hl : y ∈ loop <;> simp [hl, this]
  · by_cases hs : VectorStep x y
    · have hs' : ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := hs
      simp [hyx, hs, hs']
    · have hs' : ¬∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := hs
      simp [if_neg hs', hyx, hs]

/-- The weight of the generator. -/
theorem IsVectorLabelling.exists_iso [Simple X] (hL : IsVectorLabelling S loop L X)
    (h0 : 0 ∉ loop) {i₀ : Fin n} (hS : ∀ x ∈ S, 0 ≤ x i₀ ∧ ∀ i, |x i| ≤ x i₀) :
    Pi.single i₀ 1 ∈ S ∧ Nonempty (X ≅ L (Pi.single i₀ 1)) := by
  obtain ⟨x, ⟨hx, ⟨e⟩⟩, -⟩ := hL.existsUnique X ‹_›
  have : Nontrivial (X ⟶ X) := ⟨𝟙 X, 0, id_nonzero X⟩
  have h1 : Nontrivial (L x ⟶ L 0 ⊗ X) :=
    (e.homCongr ((λ_ X).symm ≪≫ whiskerRightIso hL.unit.some X)).symm.nontrivial
  obtain ⟨-, h⟩ | h := (hL.nontrivial_iff hL.zero_mem hx).1 h1
  · exact absurd h h0
  · obtain rfl := h.eq_single (hS x hx).1 (hS x hx).2
    exact ⟨hx, ⟨e⟩⟩

/-- The weights of the summands of the square of the generator are neighbours of its weight. -/
theorem IsVectorLabelling.isVectorNeighbour (hL : IsVectorLabelling S loop L X) {v x : Fin n → ℤ}
    (hv : v ∈ S) (e : X ≅ L v) (hx : x ∈ S) (h : Nontrivial (L x ⟶ X ⊗ X)) :
    IsVectorNeighbour loop v x :=
  (hL.nontrivial_iff hv hx).1 ((Iso.refl _).homCongr (whiskerRightIso e X)).symm.nontrivial

/-- Two summands of the square of the generator with a common neighbour, by their weights. -/
theorem IsVectorLabelling.exists_hook [IsSemisimple C] (hL : IsVectorLabelling S loop L X)
    {v : Fin n → ℤ} (hv : v ∈ S) (e : X ≅ L v)
    (hX : ∃ Y Z W : C, Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z)) ∧ Simple W ∧ IsEmpty (W ≅ X) ∧
      Nontrivial (W ⟶ Y ⊗ X) ∧ Nontrivial (W ⟶ Z ⊗ X)) :
    ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, y ≠ z ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ v ∧ IsVectorNeighbour loop v y ∧
      IsVectorNeighbour loop v z ∧ IsVectorNeighbour loop y w ∧ IsVectorNeighbour loop z w := by
  obtain ⟨Y, Z, W, ⟨d⟩, hW, hWX, hY, hZ⟩ := hX
  have hone : ∀ T : C, Simple T → finrank ℂ (T ⟶ X ⊗ X) ≤ 1 := fun T hT => by
    obtain ⟨x, ⟨hx, ⟨i⟩⟩, -⟩ := hL.existsUnique T hT
    rw [(Linear.homCongr ℂ i (whiskerRightIso e X)).finrank_eq, hL.finrank_hom v hv x hx]
    split_ifs <;> omega
  obtain ⟨Y', Z', sY, sZ, dYZ, dY, dZ, hY', hZ', hYW, hZW⟩ := exists_simple_hook ℂ d hY hZ hone
  obtain ⟨y, ⟨hy, ⟨i⟩⟩, -⟩ := hL.existsUnique Y' sY
  obtain ⟨z, ⟨hz, ⟨j⟩⟩, -⟩ := hL.existsUnique Z' sZ
  obtain ⟨w, ⟨hw, ⟨l⟩⟩, -⟩ := hL.existsUnique W hW
  refine ⟨y, hy, z, hz, w, hw, ?_, ?_, ?_, ?_,
    hL.isVectorNeighbour hv e hy (i.homCongr (Iso.refl _)).symm.nontrivial,
    hL.isVectorNeighbour hv e hz (j.homCongr (Iso.refl _)).symm.nontrivial,
    (hL.nontrivial_iff hy hw).1 (l.homCongr (whiskerRightIso i X)).symm.nontrivial,
    (hL.nontrivial_iff hz hw).1 (l.homCongr (whiskerRightIso j X)).symm.nontrivial⟩
  · rintro rfl
    exact dYZ.false (i ≪≫ j.symm)
  · rintro rfl
    exact dY.false (i ≪≫ hL.unit.some.symm)
  · rintro rfl
    exact dZ.false (j ≪≫ hL.unit.some.symm)
  · rintro rfl
    exact hWX.false (l ≪≫ e.symm)

variable [Simple X] {i₀ : Fin n}

/-- The weights of the summands of the square of the generator. -/
theorem IsVectorLabelling.square (hL : IsVectorLabelling S loop L X) {i₁ : Fin n} (h01 : i₁ ≠ i₀)
    (hS : ∀ x ∈ S, x i₁ ≤ x i₀ ∧ ∀ i, i ≠ i₀ → |x i| ≤ x i₁) (h0 : 0 ∉ loop)
    (h1 : Pi.single i₀ 1 ∉ loop) {x : Fin n → ℤ} (hx : x ∈ S) (h : Nontrivial (L x ⟶ X ⊗ X)) :
    x = 0 ∨ x = Pi.single i₀ 2 ∨ x = Pi.single i₀ 1 + Pi.single i₁ 1 := by
  obtain ⟨hv, ⟨e⟩⟩ := hL.exists_iso h0 (i₀ := i₀) (dominant_of h01 hS)
  exact (hL.isVectorNeighbour hv e hx h).eq_of_single h01 h1 (hS x hx).2

/-- Two summands of the square of the generator with a common neighbour besides it. -/
theorem IsVectorLabelling.exists_mem_of_hook [IsSemisimple C] (hL : IsVectorLabelling S loop L X)
    {i₁ : Fin n} (h01 : i₁ ≠ i₀) (hS : ∀ x ∈ S, x i₁ ≤ x i₀ ∧ ∀ i, i ≠ i₀ → |x i| ≤ x i₁)
    (h0 : 0 ∉ loop) (h1 : Pi.single i₀ 1 ∉ loop)
    (hX : ∃ Y Z W : C, Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z)) ∧ Simple W ∧ IsEmpty (W ≅ X) ∧
      Nontrivial (W ⟶ Y ⊗ X) ∧ Nontrivial (W ⟶ Z ⊗ X)) : ∃ w ∈ S, w i₀ = 2 ∧ w i₁ = 1 := by
  obtain ⟨hv, ⟨e⟩⟩ := hL.exists_iso h0 (i₀ := i₀) (dominant_of h01 hS)
  obtain ⟨y, hy, z, hz, w, hw, hyz, hy0, hz0, hwv, h2, h3, h4, h5⟩ := hL.exists_hook hv e hX
  have hw1 := (abs_nonneg _).trans ((hS w hw).2 i₁ h01)
  rcases (h2.eq_of_single h01 h1 (hS y hy).2).resolve_left hy0 with rfl | rfl <;>
    rcases (h3.eq_of_single h01 h1 (hS z hz).2).resolve_left hz0 with rfl | rfl
  · exact absurd rfl hyz
  · exact ⟨w, hw, h4.common h01 h5 hwv hw1⟩
  · exact ⟨w, hw, h5.common h01 h4 hwv hw1⟩
  · exact absurd rfl hyz

end Labelling

/-! ### The Lie algebra `𝔰𝔬₃` -/

section RankOne

variable {S loop : Set (Fin 1 → ℤ)}

/-- The neighbours of a weight of `𝔰𝔬₃`. -/
theorem IsVectorNeighbour.one {x y : Fin 1 → ℤ} (h : IsVectorNeighbour loop x y) :
    y = x ∧ x ∈ loop ∨ y 0 = x 0 + 1 ∨ y 0 = x 0 - 1 := by
  refine h.imp_right ?_
  rintro ⟨i, rfl | rfl⟩ <;> obtain rfl := Subsingleton.elim i 0 <;> simp

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] {L : (Fin 1 → ℤ) → C} {X : C} [Simple X]

/-- The weight of the generator. -/
theorem IsVectorLabelling.exists_iso_one (hL : IsVectorLabelling S loop L X) (h0 : 0 ∉ loop)
    (hS : ∀ x ∈ S, 0 ≤ x 0) : Pi.single 0 1 ∈ S ∧ Nonempty (X ≅ L (Pi.single 0 1)) :=
  hL.exists_iso h0 fun x hx => ⟨hS x hx, fun i => by
    rw [Subsingleton.elim i 0, abs_of_nonneg (hS x hx)]⟩

/-- The weights of the summands of the square of the generator. -/
theorem IsVectorLabelling.square_one (hL : IsVectorLabelling S loop L X) (h0 : 0 ∉ loop)
    (hS : ∀ x ∈ S, 0 ≤ x 0) {x : Fin 1 → ℤ} (hx : x ∈ S) (h : Nontrivial (L x ⟶ X ⊗ X)) :
    x = 0 ∨ x = Pi.single 0 2 ∨ x = Pi.single 0 1 := by
  obtain ⟨hv, ⟨e⟩⟩ := hL.exists_iso_one h0 hS
  simp only [funext_iff, Fin.forall_fin_one, Pi.single_eq_same, Pi.zero_apply]
  obtain ⟨rfl, -⟩ | h | h := (hL.isVectorNeighbour hv e hx h).one
  · simp
  · exact .inr (.inl h)
  · exact .inl h

/-- Two summands of the square of the generator with a common neighbour besides it give a loop at
the weight `2`. -/
theorem IsVectorLabelling.loop_of_hook [IsSemisimple C] (hL : IsVectorLabelling S loop L X)
    (h0 : 0 ∉ loop) (hS : ∀ x ∈ S, 0 ≤ x 0)
    (hX : ∃ Y Z W : C, Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z)) ∧ Simple W ∧ IsEmpty (W ≅ X) ∧
      Nontrivial (W ⟶ Y ⊗ X) ∧ Nontrivial (W ⟶ Z ⊗ X)) :
    Pi.single 0 2 ∈ S ∧ Pi.single 0 2 ∈ loop := by
  obtain ⟨hv, ⟨e⟩⟩ := hL.exists_iso_one h0 hS
  obtain ⟨y, hy, z, hz, w, hw, hyz, hy0, hz0, hwv, h2, h3, h4, h5⟩ := hL.exists_hook hv e hX
  have hfun {x : Fin 1 → ℤ} {a : ℤ} : x = Pi.single 0 a ↔ x 0 = a := by
    rw [funext_iff, Fin.forall_fin_one, Pi.single_eq_same]
  rw [← Pi.single_zero 0, Ne, hfun] at hy0 hz0
  rw [Ne, hfun] at hwv
  rw [Ne, funext_iff, Fin.forall_fin_one] at hyz
  have h2 := h2.one.imp_left fun h => congrFun h.1 0
  have h3 := h3.one.imp_left fun h => congrFun h.1 0
  rw [Pi.single_eq_same] at h2 h3
  have key {y z : Fin 1 → ℤ} (hy : y ∈ S) (hy2 : y 0 = 2) (hz : z 0 = 1)
      (h4 : IsVectorNeighbour loop y w) (h5 : IsVectorNeighbour loop z w) :
      Pi.single 0 2 ∈ S ∧ Pi.single 0 2 ∈ loop := by
    have h5 := h5.one.imp_left fun h => congrFun h.1 0
    have h4 := (h4.one.resolve_right (by omega)).2
    exact hfun.2 hy2 ▸ ⟨hy, h4⟩
  rcases (by omega : y 0 = 2 ∧ z 0 = 1 ∨ z 0 = 2 ∧ y 0 = 1) with h | h
  · exact key hy h.1 h.2 h4 h5
  · exact key hz h.1 h.2 h5 h4

end RankOne

end TubaWenzl
