/-
Endomorphisms of degree two of the state spaces of simple resolutions.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.JointPigments
import Canon.Lemmas.FloerLinks.Sweep.DotLinear

/-!
# Endomorphisms of degree two with zeros

An endomorphism of degree two of the state space of a resolution, diagonal on colourings, vanishes
at a colouring if it does at others that differ by exchanges of pigments.  So it is zero in two
cases: one bigon between two thick edges and one more circle, if it vanishes where the circle has a
pigment of one of the edges; and three circles, if it vanishes where the second has the pigment of
another one.

* `FoamCat.VanishesAt`: an endomorphism that vanishes at pigments.
* `FoamCat.vanishesAt_of_two`, `FoamCat.vanishesAt_of_square`: it does after exchanges.
* `FoamCat.HasDigonLabels.eq_zero`: **two thick edges and a circle.**
* `FoamCat.HasThreadLabels.eq_zero`: **three circles.**
-/

open GlFoam GlFoam.FoamBetween GlFoam.DrawnDiagram
open FloerLinks.Sweep FloerLinks.ClassCyclic FloerLinks.Monochrome

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram} {r : D.State} {v w : ℝ × ℝ → Fin N}
  {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}

/-- The endomorphism has no entry at the coloured resolution with the pigments `v`. -/
def VanishesAt (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r))
    (v : ℝ × ℝ → Fin N) : Prop :=
  ∀ γ, pigments (⟨r, γ⟩ : Coloured N D) = jointPigments r v → mapEntries φ γ γ = 0

/-- The pigments of a segment of a resolution. -/
theorem colour_eq_jointPigments {γ : {γ // γ ∈ (D.resolution r).colourings N}}
    (h : pigments (⟨r, γ⟩ : Coloured N D) = jointPigments r v) (e : Fin (D.resolution r).numEdges) :
    γ.1 e = jointPigments r v (D.pieceAt r e) := by
  rw [← h]
  exact (D.pieceColour_pieceAt γ.1 e).symm

/-- Pigments that agree up to an exchange of `a` and `b` give colourings of one class. -/
theorem sameClass_of_joints {a b : Fin N} {γ δ : {γ // γ ∈ (D.resolution r).colourings N}}
    (hγ : pigments (⟨r, γ⟩ : Coloured N D) = jointPigments r v)
    (hδ : pigments (⟨r, δ⟩ : Coloured N D) = jointPigments r w)
    (h : ∀ p x, x ≠ a → x ≠ b → (v p = x ↔ w p = x)) : SameClass a b γ.1 δ.1 := fun e x ha hb => by
  rw [colour_eq_jointPigments hγ, colour_eq_jointPigments hδ, jointPigments, jointPigments,
    Finset.mem_image, Finset.mem_image]
  exact exists_congr fun p => and_congr_right fun _ => h p x ha hb

section

variable (hD : D.IsUncoloured) (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
  (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
    φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2)) {v₁ v₂ v₃ : ℝ × ℝ → Fin N}
include hD h hdeg

/-- **Two exchanges** of different pigments. -/
theorem vanishesAt_of_two {a b a' b' : Fin N} (hab : a ≠ b) (hab' : a' ≠ b')
    (hne : (a', b') ≠ (a, b)) (hne' : (a', b') ≠ (b, a)) (f₁ : FitsJoints r v₁)
    (f₂ : FitsJoints r v₂) (h₁ : ∀ p x, x ≠ a → x ≠ b → (v p = x ↔ v₁ p = x))
    (h₂ : ∀ p x, x ≠ a' → x ≠ b' → (v p = x ↔ v₂ p = x)) (z₁ : VanishesAt φ v₁)
    (z₂ : VanishesAt φ v₂) : VanishesAt φ v := fun γ hγ => by
  obtain ⟨⟨_, γ₁⟩, rfl, e₁⟩ := f₁.exists_coloured hD
  obtain ⟨⟨_, γ₂⟩, e, e₂⟩ := f₂.exists_coloured hD
  obtain rfl : _ = _ := e
  exact mapEntries_eq_zero_of_two h hdeg hab hab' hne hne' (sameClass_of_joints hγ e₁ h₁)
    (z₁ _ e₁) (sameClass_of_joints hγ e₂ h₂) (z₂ _ e₂)

/-- **A square of exchanges** of the same pigments at different joints. -/
theorem vanishesAt_of_square {a b : Fin N} (hab : a ≠ b) (f₁ : FitsJoints r v₁)
    (f₂ : FitsJoints r v₂) (f₃ : FitsJoints r v₃)
    (h₁ : ∀ p x, x ≠ a → x ≠ b → (v p = x ↔ v₁ p = x))
    (h₂ : ∀ p x, x ≠ a → x ≠ b → (v p = x ↔ v₂ p = x))
    (hs : ∀ p, (∀ q ∈ pieceJoints r p, v₁ q = v q ∧ v₃ q = v₂ q) ∨
      ∀ q ∈ pieceJoints r p, v₂ q = v q ∧ v₃ q = v₁ q) (z₁ : VanishesAt φ v₁)
    (z₂ : VanishesAt φ v₂) (z₃ : VanishesAt φ v₃) : VanishesAt φ v := fun γ hγ => by
  obtain ⟨⟨_, γ₁⟩, rfl, e₁⟩ := f₁.exists_coloured hD
  obtain ⟨⟨_, γ₂⟩, e, e₂⟩ := f₂.exists_coloured hD
  obtain rfl : _ = _ := e
  obtain ⟨⟨_, γ₃⟩, e, e₃⟩ := f₃.exists_coloured hD
  obtain rfl : _ = _ := e
  refine mapEntries_eq_zero_of_square h hdeg hab (sameClass_of_joints hγ e₁ h₁)
    (sameClass_of_joints hγ e₂ h₂) (fun i => ?_) (z₁ _ e₁) (z₂ _ e₂) (z₃ _ e₃)
  rw [colour_eq_jointPigments hγ, colour_eq_jointPigments e₁, colour_eq_jointPigments e₂,
    colour_eq_jointPigments e₃]
  exact (hs _).imp (fun q => ⟨Finset.image_congr fun p hp => (q p hp).1,
    Finset.image_congr fun p hp => (q p hp).2⟩) fun q => ⟨Finset.image_congr fun p hp => (q p hp).1,
    Finset.image_congr fun p hp => (q p hp).2⟩

end

/-- A piece has the pigment of one joint, or those of the two before a thick edge. -/
theorem pieceJoints_subset (r : D.State) (p : D.Piece) : (∃ q, pieceJoints r p ⊆ {q}) ∨
    ∃ c, (r c : ℕ) ≠ 0 ∧ pieceJoints r p ⊆ {D.node c 0, D.node c 1} := by
  obtain e | ⟨c, k⟩ := p
  · refine .inl ⟨D.tail e, ?_⟩
    unfold pieceJoints
    simp only [Sum.elim_inl]
    split_ifs <;> simp
  · by_cases hc : (r c : ℕ) = 0
    · left
      simp only [pieceJoints, Sum.elim_inr, if_pos hc]
      fin_cases k <;> simp
    · by_cases hk : k = 2
      · subst hk
        exact .inr ⟨c, hc, by simp only [pieceJoints, Sum.elim_inr, if_neg hc]; exact subset_rfl⟩
      · left
        simp only [pieceJoints, Sum.elim_inr, if_neg hc]
        fin_cases k <;> first | exact absurd rfl hk | simp

/-- The joints of the resolution `r` have labels so that joints with one label have one pigment:
two labels below and two above two thick edges, and one elsewhere. -/
structure HasDigonLabels (r : D.State) (L : ℝ × ℝ → Fin 5) : Prop where
  /-- The pigments of the labels that fit. -/
  fits_iff {N : ℕ} (w : Fin 5 → Fin N) : FitsJoints r (w ∘ L) ↔
    w 0 ≠ w 1 ∧ (w 2 = w 0 ∧ w 3 = w 1 ∨ w 2 = w 1 ∧ w 3 = w 0)
  /-- All pigments that fit are given by pigments of the labels. -/
  exists_labels {N : ℕ} {v : ℝ × ℝ → Fin N} : FitsJoints r v →
    ∃ w : Fin 5 → Fin N, jointPigments r v = jointPigments r (w ∘ L)
  /-- The last label is not at a thick edge. -/
  thick : ∀ c, (r c : ℕ) ≠ 0 → L (D.node c 0) ≠ 4 ∧ L (D.node c 1) ≠ 4

/-- Labels pass on what is needed of an exchange of pigments. -/
theorem exchange_comp {κ : Type*} {L : ℝ × ℝ → κ} {w w' : κ → Fin N} {a b : Fin N}
    (h : ∀ i, w i = w' i ∨ (w i = a ∨ w i = b) ∧ (w' i = a ∨ w' i = b)) (p : ℝ × ℝ) (x : Fin N)
    (ha : x ≠ a) (hb : x ≠ b) : (w ∘ L) p = x ↔ (w' ∘ L) p = x := by
  have := h (L p)
  simp only [Function.comp_apply]
  grind

/-- **No digon maps.**  An endomorphism of degree two that is diagonal on colourings is zero if it
has no entries where the last label has the pigment of the first label below or above the thick
edges. -/
theorem HasDigonLabels.eq_zero {L : ℝ × ℝ → Fin 5} (H : HasDigonLabels r L) (hD : D.IsUncoloured)
    (hN : 0 < N) (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2))
    (hz : ∀ w : Fin 5 → Fin N, w 0 = w 4 ∨ w 2 = w 4 → VanishesAt φ (w ∘ L))
    (γ γ' : {γ // γ ∈ (D.resolution r).colourings N}) : mapEntries φ γ γ' = 0 := by
  have swapped : ∀ x y z : Fin N, x ≠ y → VanishesAt φ (![x, y, y, x, z] ∘ L) := by
    intro x y z hxy
    by_cases hx : x = z
    · exact hz _ (.inl hx)
    by_cases hy : y = z
    · exact hz _ (.inr hy)
    refine vanishesAt_of_two hD h hdeg (a := x) (b := z) (a' := y) (b' := z) hx hy
      (by simp [hxy.symm]) (by simp [hy])
      ((H.fits_iff ![x, y, y, x, x]).2 ⟨hxy, .inr ⟨rfl, rfl⟩⟩)
      ((H.fits_iff ![x, y, y, x, y]).2 ⟨hxy, .inr ⟨rfl, rfl⟩⟩)
      (exchange_comp ?_) (exchange_comp ?_) (hz _ (.inl rfl)) (hz _ (.inr rfl)) <;>
    simp [Fin.forall_fin_succ]
  have straight : ∀ x y z : Fin N, x ≠ y → VanishesAt φ (![x, y, x, y, z] ∘ L) := by
    intro x y z hxy
    by_cases hx : x = z
    · exact hz _ (.inl hx)
    by_cases hy : y = z
    · subst hy
      refine vanishesAt_of_square hD h hdeg hxy
        ((H.fits_iff ![x, y, y, x, y]).2 ⟨hxy, .inr ⟨rfl, rfl⟩⟩)
        ((H.fits_iff ![x, y, x, y, x]).2 ⟨hxy, .inl ⟨rfl, rfl⟩⟩)
        ((H.fits_iff ![x, y, y, x, x]).2 ⟨hxy, .inr ⟨rfl, rfl⟩⟩)
        (exchange_comp ?_) (exchange_comp ?_) ?_
        (hz _ (.inr rfl)) (hz _ (.inl rfl)) (hz _ (.inl rfl))
      · simp [Fin.forall_fin_succ]
      · simp [Fin.forall_fin_succ]
      · intro p
        have key : ∀ i : Fin 5, i ≠ 4 → (![x, y, x, y, x] : Fin 5 → Fin N) i = ![x, y, x, y, y] i ∧
            (![x, y, y, x, x] : Fin 5 → Fin N) i = ![x, y, y, x, y] i := by
          simp [Fin.forall_fin_succ]
        obtain ⟨q, hq⟩ | ⟨c, hc, hq⟩ := pieceJoints_subset r p
        · by_cases hi : L q = 4
          · refine .inl fun q' hq' => ?_
            obtain rfl := Finset.mem_singleton.1 (hq hq')
            simp [hi]
          · refine .inr fun q' hq' => ?_
            obtain rfl := Finset.mem_singleton.1 (hq hq')
            exact key _ hi
        · refine .inr fun q' hq' => key _ ?_
          obtain rfl | rfl := by simpa using hq hq'
          exacts [(H.thick c hc).1, (H.thick c hc).2]
    · refine vanishesAt_of_two hD h hdeg (a := x) (b := y) (a' := x) (b' := z) hxy hx
        (by simp [Ne.symm hy]) (by simp [hxy])
        ((H.fits_iff ![x, y, y, x, z]).2 ⟨hxy, .inr ⟨rfl, rfl⟩⟩)
        ((H.fits_iff ![x, y, x, y, x]).2 ⟨hxy, .inl ⟨rfl, rfl⟩⟩)
        (exchange_comp ?_) (exchange_comp ?_) (swapped x y z hxy) (hz _ (.inl rfl)) <;>
      simp [Fin.forall_fin_succ]
  by_contra hne
  obtain rfl := h γ γ' hne
  obtain ⟨v, hv, e⟩ := exists_jointPigments hN hD ⟨r, γ⟩
  obtain ⟨w, e'⟩ := H.exists_labels hv
  obtain ⟨h₀₁, hw⟩ := (H.fits_iff w).1 (fitsJoints hD (e.trans e'))
  have hw' : w = ![w 0, w 1, w 2, w 3, w 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hw'] at e'
  obtain ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩ := hw <;> rw [h₂, h₃] at e'
  exacts [hne (straight _ _ _ h₀₁ γ (e.trans e')), hne (swapped _ _ _ h₀₁ γ (e.trans e'))]

/-- The joints of the resolution `r`, which has no thick edges, have three labels so that joints
with one label have one pigment. -/
structure HasThreadLabels (r : D.State) (L : ℝ × ℝ → Fin 3) : Prop where
  /-- There are no thick edges. -/
  thin : ∀ c, (r c : ℕ) = 0
  /-- All pigments fit. -/
  fits {N : ℕ} (w : Fin 3 → Fin N) : FitsJoints r (w ∘ L)
  /-- There are no others. -/
  exists_labels {N : ℕ} {v : ℝ × ℝ → Fin N} : FitsJoints r v →
    ∃ w : Fin 3 → Fin N, jointPigments r v = jointPigments r (w ∘ L)

/-- An endomorphism of degree two that is diagonal on colourings is zero if it has no entries where
the middle label has the pigment of another one. -/
theorem HasThreadLabels.eq_zero {L : ℝ × ℝ → Fin 3} (H : HasThreadLabels r L) (hD : D.IsUncoloured)
    (hN : 0 < N) (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2))
    (hz : ∀ w : Fin 3 → Fin N, w 0 = w 1 ∨ w 1 = w 2 → VanishesAt φ (w ∘ L))
    (γ γ' : {γ // γ ∈ (D.resolution r).colourings N}) : mapEntries φ γ γ' = 0 := by
  have all : ∀ x y z : Fin N, VanishesAt φ (![x, y, z] ∘ L) := by
    intro x y z
    by_cases hx : x = y
    · exact hz _ (.inl hx)
    by_cases hy : y = z
    · exact hz _ (.inr hy)
    by_cases hxz : x = z
    · subst hxz
      refine vanishesAt_of_square hD h hdeg hx (H.fits ![y, y, x]) (H.fits ![x, y, y])
        (H.fits ![y, y, y]) (exchange_comp ?_) (exchange_comp ?_) (fun p => ?_) (hz _ (.inl rfl))
        (hz _ (.inr rfl)) (hz _ (.inl rfl))
      · simp [Fin.forall_fin_succ]
      · simp [Fin.forall_fin_succ]
      · obtain ⟨q, hq⟩ | ⟨c, hc, -⟩ := pieceJoints_subset r p
        · by_cases hi : L q = 2
          · refine .inl fun q' hq' => ?_
            obtain rfl := Finset.mem_singleton.1 (hq hq')
            simp [hi]
          · refine .inr fun q' hq' => ?_
            obtain rfl := Finset.mem_singleton.1 (hq hq')
            simp only [Function.comp_apply]
            generalize L q' = i at hi ⊢
            fin_cases i <;> simp_all
        · exact absurd (H.thin c) hc
    · refine vanishesAt_of_two hD h hdeg (a := x) (b := y) (a' := y) (b' := z) hx hy
        (by simp [Ne.symm hx]) (by simp [Ne.symm hxz])
        (H.fits ![y, y, z]) (H.fits ![x, y, y]) (exchange_comp ?_) (exchange_comp ?_)
        (hz _ (.inl rfl)) (hz _ (.inr rfl)) <;>
      simp [Fin.forall_fin_succ]
  by_contra hne
  obtain rfl := h γ γ' hne
  obtain ⟨v, hv, e⟩ := exists_jointPigments hN hD ⟨r, γ⟩
  obtain ⟨w, e'⟩ := H.exists_labels hv
  have hw : w = ![w 0, w 1, w 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hw] at e'
  exact hne (all _ _ _ γ (e.trans e'))

end FoamCat

end
