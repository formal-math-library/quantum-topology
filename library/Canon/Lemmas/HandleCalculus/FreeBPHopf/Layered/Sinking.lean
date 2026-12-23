/-
A chord descends past the operations on the chords above it.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Pass
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Ops

/-!
# The chord operations are linear at every position

The unit, the integral element and form, the counit, the doubling and the joining of two chords are
linear for the actions which a position outside the ends used fixes on their inputs and outputs.
So a chord descends past their inputs and past their outputs alike.

## Main results

* `RibbonData.merge_linear`, `comul_linear_prefix`.
* `RibbonData.exch_unit`, `exch_Lam`, `exch_lam`, `exch_counit`, `exch_comul`, `exch_merge`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X]

/-- The antipode turns left multiplication into right multiplication. -/
theorem antipode_linear_right : IsLinear μ[X] (rightAct X) 𝒮[X] := by
  simp only [IsLinear, rightAct, HopfObj.mul_antipode]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← tensorHom_def_assoc,
    ← BraidedCategory.braiding_naturality_assoc]

/-- The counit is linear at every position. -/
theorem counit_linear_prefix (p : ℕ) (u : Chord) :
    IsLinear (prefixAct X p u) (trivialAct X (𝟙_ C)) ε[X] := by
  unfold prefixAct
  split_ifs
  · exact trivialAct_linear _
  · simp only [IsLinear, trivialAct, Bimon.mul_counit, tensorHom_def']
    monoidal
  · exact counit_linear

/-- The unit is linear at the positions outside two neighbouring ends. -/
theorem one_linear_prefix {p i : ℕ} (h : p ≠ i) :
    IsLinear (trivialAct X (𝟙_ C)) (prefixAct X p (i, i + 1)) η[X] := by
  rcases Nat.lt_or_ge p i with g | g
  · rw [prefixAct_none g]
    exact trivialAct_linear _
  · rw [prefixAct_both g (by simp only; omega)]
    exact one_linear

namespace RibbonData

variable (K : RibbonData X)

include K in
/-- The antipode is linear for the adjoint action. -/
theorem antipode_linear : IsLinear (adjointAct X) (adjointAct X) 𝒮[X] :=
  IsLinear.antipode K.comul_linear

/-- The inverse of the antipode is linear for the adjoint action. -/
theorem antiInv_linear : IsLinear (adjointAct X) (adjointAct X) K.antiInv :=
  K.antipode_linear.inverse K.antipode_antiInv K.antiInv_antipode

/-- The inverse of the antipode turns right multiplication into left multiplication. -/
theorem antiInv_linear_right : IsLinear (rightAct X) μ[X] K.antiInv :=
  antipode_linear_right.inverse K.antipode_antiInv K.antiInv_antipode

/-- The ribbon morphism is linear at every position. -/
theorem ribbon_linear_prefix (p : ℕ) (u : Chord) :
    IsLinear (prefixAct X p u) (prefixAct X p u) K.ribbon.hom := by
  unfold prefixAct
  split_ifs
  · exact trivialAct_linear _
  · exact K.mul_ribbon
  · exact K.ribbon_linear

/-- The integral element is linear at the positions outside two neighbouring ends. -/
theorem Lam_linear_prefix {p i : ℕ} (h : p ≠ i) :
    IsLinear (trivialAct X (𝟙_ C)) (prefixAct X p (i, i + 1)) K.Lam := by
  rcases Nat.lt_or_ge p i with g | g
  · rw [prefixAct_none g]
    exact trivialAct_linear _
  · rw [prefixAct_both g (by simp only; omega)]
    exact K.Lam_linear

/-- The integral form is linear at the positions outside two neighbouring ends. -/
theorem lam_linear_prefix {p i : ℕ} (h : p ≠ i) :
    IsLinear (prefixAct X p (i, i + 1)) (trivialAct X (𝟙_ C)) K.lam := by
  rcases Nat.lt_or_ge p i with g | g
  · rw [prefixAct_none g]
    exact trivialAct_linear _
  · rw [prefixAct_both g (by simp only; omega)]
    exact K.lam_linear

include K in
/-- The comultiplication is linear at every position. -/
theorem comul_linear_prefix (p : ℕ) (u : Chord) :
    IsLinear (prefixAct X p u) (tensorAct (prefixAct X p u) (prefixAct X p u)) Δ[X] := by
  unfold prefixAct
  split_ifs
  · rw [tensorAct_trivial]
    exact trivialAct_linear _
  · simp only [IsLinear, tensorAct_eq, BimonObj.mul_comul, pairAct, tensorHom_def', Category.assoc]
  · exact K.comul_linear

/-- The joining of two chords, lower first, is linear at every other position. -/
theorem merge_linear {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i) (hb : Has b (i + 1))
    {p : ℕ} (h₁ : p ≠ i) (h₂ : p ≠ i + 1) :
    IsLinear (tensorAct (prefixAct X p b) (prefixAct X p a)) (prefixAct X p (joinChord i a b))
      ((β_ X X).inv ≫ K.mergeMap i a b) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  simp only [Has] at *
  have N : ∀ {x y : ℕ}, p < x → prefixAct X p (x, y) = trivialAct X X := fun h =>
    prefixAct_none h
  have L : ∀ {x y : ℕ}, x ≤ p → p < y → prefixAct X p (x, y) = μ[X] := fun h h' =>
    prefixAct_left h h'
  have B : ∀ {x y : ℕ}, x ≤ p → y ≤ p → prefixAct X p (x, y) = adjointAct X := fun h h' =>
    prefixAct_both h h'
  have outside : ∀ f : X ⊗ X ⟶ X, IsLinear (tensorAct (trivialAct X X) (trivialAct X X))
      (trivialAct X X) f := fun f => by
    rw [tensorAct_trivial]
    exact trivialAct_linear f
  have divLeft : ∀ {T T' U J : X ⊗ X ⟶ X}, IsLinear T T' (𝒮[X]) →
      IsLinear (tensorAct T' U) J μ[X] → IsLinear (tensorAct T U) J (𝒮[X] ▷ X ≫ μ[X]) :=
    fun {_ _ U _} hT hm => by
      rw [← tensorHom_id]
      exact (hT.tensor (IsLinear.id U)).comp hm
  have divRight : ∀ {T T' U J : X ⊗ X ⟶ X}, IsLinear T T' (𝒮[X]) →
      IsLinear (tensorAct U T') J μ[X] → IsLinear (tensorAct U T) J (X ◁ 𝒮[X] ≫ μ[X]) :=
    fun {_ _ U _} hT hm => by
      rw [← id_tensorHom]
      exact ((IsLinear.id U).tensor hT).comp hm
  have mulFirst : IsLinear (tensorAct μ[X] (trivialAct X X)) μ[X] μ[X] := by
    rw [tensorAct_trivial_right]
    exact mul_linear_left
  have mulSecond : IsLinear (tensorAct (trivialAct X X) (rightAct X)) (rightAct X) μ[X] := by
    rw [tensorAct_trivial_left]
    exact mul_linear_right
  have mulBoth := mul_linear_adjoint_adjoint (X := X)
  have mulAdjoint : IsLinear (tensorAct (adjointAct X) μ[X]) μ[X] μ[X] := IsModule.mul.act_linear
  have mulOpposite : IsLinear (tensorAct (rightAct X) μ[X]) (trivialAct X X) μ[X] :=
    (trivialAct_linear μ[X]).trans IsModule.mul.rightAct_act.symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · -- both at left ends
    rcases Nat.lt_or_gt_of_ne d₄ with e | e
    · have hm : (β_ X X).inv ≫ K.mergeMap a₁ (a₁, a₂) (a₁ + 1, b₂) =
          (𝒮[X] ▷ X ≫ μ[X]) ≫ K.antiInv ≫ K.ribbon.hom := by
        simp only [mergeMap, if_pos, e, Category.assoc]
        rw [reassoc_of% K.toIntegrals.mul_antiInv,
          BraidedCategory.braiding_inv_naturality_left_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, K.antipode_antiInv, tensorHom_id]
      rw [show joinChord a₁ (a₁, a₂) (a₁ + 1, b₂) = (a₂, b₂) by simp [joinChord, farEnd, e.le]]
      rcases Nat.lt_or_ge p a₁ with g | g
      · rw [N g, N (by omega), N (by omega)]
        exact outside _
      rcases Nat.lt_or_ge p a₂ with g' | g'
      · rw [hm, L g g', L (by omega) (by omega), N g']
        exact (divLeft antipode_linear_right mulOpposite).comp
          (trivialAct_linear _)
      rcases Nat.lt_or_ge p b₂ with g'' | g''
      · rw [B g g', L (by omega) g'', L g' g'']
        simp only [mergeMap, if_pos, e]
        rw [← tensorHom_id]
        exact (K.braidingInv_linear IsModule.mul).comp ((K.antiInv_linear.tensor
          (IsLinear.id _)).comp (mulAdjoint.comp K.mul_ribbon))
      · rw [hm, B g g', B (by omega) g'', B g' g'']
        exact (divLeft K.antipode_linear mulBoth).comp (K.antiInv_linear.comp K.ribbon_linear)
    · have hm : (β_ X X).inv ≫ K.mergeMap a₁ (a₁, a₂) (a₁ + 1, b₂) = 𝒮[X] ▷ X ≫ μ[X] := by
        simp only [mergeMap, if_pos, if_neg e.not_gt]
        rw [BraidedCategory.braiding_naturality_right_assoc]
        simp
      rw [show joinChord a₁ (a₁, a₂) (a₁ + 1, b₂) = (b₂, a₂) by simp [joinChord, farEnd, e.le],
        hm]
      rcases Nat.lt_or_ge p a₁ with g | g
      · rw [N g, N (by omega), N (by omega)]
        exact outside _
      rcases Nat.lt_or_ge p b₂ with g' | g'
      · rw [L g (by omega), L (by omega) g', N g']
        exact divLeft antipode_linear_right mulOpposite
      rcases Nat.lt_or_ge p a₂ with g'' | g''
      · rw [L g g'', B (by omega) g', L g' g'']
        exact divLeft K.antipode_linear mulAdjoint
      · rw [B g g'', B (by omega) g', B g' g'']
        exact divLeft K.antipode_linear mulBoth
  · -- the higher one at its left end, the lower one at its right end
    rw [show joinChord a₁ (a₁, a₂) (b₁, a₁ + 1) = (b₁, a₂) by
      simp only [joinChord, farEnd, if_pos, if_neg (show b₁ ≠ a₁ + 1 by omega)]
      ext <;> simp <;> omega]
    have hm : (β_ X X).inv ≫ K.mergeMap a₁ (a₁, a₂) (b₁, a₁ + 1) = μ[X] ≫ K.ribbon.hom := by
      simp [mergeMap, show b₁ ≠ a₁ + 1 by omega]
    rw [hm]
    refine IsLinear.comp ?_ (K.ribbon_linear_prefix _ _)
    rcases Nat.lt_or_ge p b₁ with g | g
    · rw [N g, N (by omega), N g]
      exact outside _
    rcases Nat.lt_or_ge p a₁ with g' | g'
    · rw [L g (by omega), N g', L g (by omega)]
      exact mulFirst
    rcases Nat.lt_or_ge p a₂ with g'' | g''
    · rw [B g (by omega), L g' g'', L g g'']
      exact mulAdjoint
    · rw [B g (by omega), B g' g'', B g g'']
      exact mulBoth
  · -- the higher one at its right end, the lower one at its left end
    rw [show joinChord a₂ (a₁, a₂) (a₂ + 1, b₂) = (a₁, b₂) by
      simp only [joinChord, farEnd, if_pos, if_neg la.ne]
      ext <;> simp <;> omega]
    have hm : (β_ X X).inv ≫ K.mergeMap a₂ (a₁, a₂) (a₂ + 1, b₂) = (β_ X X).inv ≫ μ[X] := by
      simp [mergeMap, la.ne]
    rw [hm]
    rcases Nat.lt_or_ge p a₁ with g | g
    · rw [N g, N (by omega), N g]
      exact outside _
    rcases Nat.lt_or_ge p a₂ with g' | g'
    · rw [L g g', N (by omega), L g (by omega)]
      exact (braidingInv_linear_trivial μ[X] X).comp mulFirst
    rcases Nat.lt_or_ge p b₂ with g'' | g''
    · rw [B g g', L (by omega) g'', L g g'']
      exact (K.braidingInv_linear IsModule.mul).comp mulAdjoint
    · rw [B g g', B (by omega) g'', B g g'']
      exact (K.braidingInv_linear IsModule.adjoint).comp mulBoth
  · -- both at right ends
    have hb₁ : b₁ ≠ a₂ + 1 := lb.ne
    rcases Nat.lt_or_gt_of_ne d₁ with e | e
    · have hm : (β_ X X).inv ≫ K.mergeMap a₂ (a₁, a₂) (b₁, a₂ + 1) =
          (X ◁ 𝒮[X] ≫ μ[X]) ≫ K.antiInv ≫ K.ribbon.hom := by
        simp only [mergeMap, if_neg la.ne, if_neg hb₁, e, if_true, Category.assoc]
        rw [reassoc_of% K.toIntegrals.mul_antiInv,
          BraidedCategory.braiding_inv_naturality_right_assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, K.antipode_antiInv, id_tensorHom]
      rw [show joinChord a₂ (a₁, a₂) (b₁, a₂ + 1) = (a₁, b₁) by
        simp [joinChord, farEnd, la.ne, hb₁, e.le], hm]
      rcases Nat.lt_or_ge p a₁ with g | g
      · rw [N g, N (by omega), N g]
        exact outside _
      rcases Nat.lt_or_ge p b₁ with g' | g'
      · rw [L g (by omega), N g', L g g']
        exact (divRight antipode_linear_right mulSecond).comp
          (K.antiInv_linear_right.comp K.mul_ribbon)
      rcases Nat.lt_or_ge p a₂ with g'' | g''
      · rw [L g g'', L g' (by omega), B g g']
        exact (divRight antipode_linear_right mul_linear_adjoint).comp
          (K.antiInv_linear.comp K.ribbon_linear)
      · rw [B g g'', B g' (by omega), B g g']
        exact (divRight K.antipode_linear mulBoth).comp (K.antiInv_linear.comp K.ribbon_linear)
    · have hm : (β_ X X).inv ≫ K.mergeMap a₂ (a₁, a₂) (b₁, a₂ + 1) = X ◁ 𝒮[X] ≫ μ[X] := by
        simp [mergeMap, la.ne, hb₁, e.not_gt, rightAct]
      rw [show joinChord a₂ (a₁, a₂) (b₁, a₂ + 1) = (b₁, a₁) by
        simp [joinChord, farEnd, la.ne, hb₁, e.le], hm]
      rcases Nat.lt_or_ge p b₁ with g | g
      · rw [N g, N (by omega), N g]
        exact outside _
      rcases Nat.lt_or_ge p a₁ with g' | g'
      · rw [L g (by omega), N g', L g g']
        exact divRight (trivialAct_linear _) mulFirst
      rcases Nat.lt_or_ge p a₂ with g'' | g''
      · rw [L g (by omega), L g' g'', B g g']
        exact divRight antipode_linear_right mul_linear_adjoint
      · rw [B g (by omega), B g' g'', B g g']
        exact divRight K.antipode_linear mulBoth

variable {c : Chord}

/-- An inserted unit is passed. -/
theorem exch_unit {i : ℕ} (h : IsPair c (i, i + 1)) :
    (ρ_ X).inv ≫ X ◁ η[X] ≫ K.exch c (i, i + 1) = (λ_ X).inv ≫ η[X] ▷ X :=
  K.sink_insert (one_linear_prefix h.apart.1) (one_linear_prefix h.apart.2.2.1)

/-- An inserted integral element is passed. -/
theorem exch_Lam {i : ℕ} (h : IsPair c (i, i + 1)) :
    (ρ_ X).inv ≫ X ◁ K.Lam ≫ K.exch c (i, i + 1) = (λ_ X).inv ≫ K.Lam ▷ X :=
  K.sink_insert (K.Lam_linear_prefix h.apart.1) (K.Lam_linear_prefix h.apart.2.2.1)

/-- A closed chord is passed. -/
theorem exch_lam {i : ℕ} (h : IsPair c (i, i + 1)) :
    K.exch c (i, i + 1) ≫ K.lam ▷ X ≫ (λ_ X).hom = X ◁ K.lam ≫ (ρ_ X).hom :=
  K.sink_close (K.lam_linear_prefix h.apart.1) (K.lam_linear_prefix h.apart.2.2.1)

/-- An erased chord is passed. -/
theorem exch_counit {u : Chord} :
    K.exch c u ≫ ε[X] ▷ X ≫ (λ_ X).hom = X ◁ ε[X] ≫ (ρ_ X).hom :=
  K.sink_close (counit_linear_prefix _ _) (counit_linear_prefix _ _)

/-- A doubled chord is passed. -/
theorem exch_comul {u : Chord} :
    K.exch c u ≫ (Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom =
      X ◁ (Δ[X] ≫ (β_ X X).inv) ≫ frontTwo (K.exch c u) ≫ X ◁ K.exch c u := by
  refine K.sink_split (IsModule.prefix _ _) (IsModule.prefix _ _) ?_ ?_ <;>
    simpa using K.comul_linear_prefix _ u

/-- Two joined chords are passed. -/
theorem exch_merge {i : ℕ} {a b : Chord} (hab : IsPair a b) (hca : IsPair c a)
    (hcb : IsPair c b) (ha : Has a i) (hb : Has b (i + 1)) :
    frontTwo (K.exch c a) ≫ X ◁ K.exch c b ≫ (α_ X X X).inv ≫ K.mergeMap i a b ▷ X =
      X ◁ K.mergeMap i a b ≫ K.exch c (joinChord i a b) := by
  obtain ⟨_, _, x₁, x₂, x₃, x₄⟩ := hca
  obtain ⟨_, _, y₁, y₂, y₃, y₄⟩ := hcb
  simp only [Has] at ha hb
  refine K.sink_join (IsModule.prefix _ _) (IsModule.prefix _ _)
    (K.merge_linear hab ha hb ?_ ?_) (K.merge_linear hab ha hb ?_ ?_) <;> omega

end RibbonData

end HandleCalculus.FreeBP
