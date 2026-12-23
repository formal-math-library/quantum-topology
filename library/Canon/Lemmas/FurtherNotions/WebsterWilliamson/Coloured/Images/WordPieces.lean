import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Scalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Supports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.KernelPieces

/-!
# The pieces of the weight filtration as direct images of constant sheaves

For all levels of the letters, the piece of the weight filtration of the sheaf of a coloured diagram
is the direct image of the constant sheaf on the closed substack where the first columns of the
square blocks of the letters vanish, with a twist and a shift.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_levelImage_iso`: the pieces for a web with square blocks.
* `FurtherNotions.WebsterWilliamson.nonempty_wordPiece_iso`: the pieces for a coloured diagram, over a
  finite extension of the `ℓ`-adic integers.
* `FurtherNotions.WebsterWilliamson.isZero_closedCohomology_of_iso_kernelPiece`: the degrees of the
  pieces with support in the strata.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

theorem two_mul_choose_two (n : ℕ) : (2 * n.choose 2 : ℤ) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linarith

/-- The twist of a level is half of its shift. -/
theorem two_mul_levelTwist_sub {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {σ : ι → ℤˣ}
    {A : ι → ℕ} : 2 * (levelTwist m σ A - (∑ t, m t * {t | σ t = -1}.indicator A t : ℕ)) =
      -∑ t, (A t * (A t - σ t) : ℤ) := by
  rw [levelTwist, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h₁ := two_mul_choose_two (A t)
  obtain h | h := Int.units_eq_one_or (σ t)
  · simp [h, Set.indicator]
    linarith
  · simp [h, Set.indicator]
    linarith

/-- Functors that commute with shifts. -/
theorem nonempty_obj_obj_shift_iso {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (A : C ⥤ C) [A.CommShift ℤ] (G : C ⥤ D) [G.CommShift ℤ] {X L : C} {n : ℤ}
    (e : L ≅ A.obj (X⟦n⟧)) : Nonempty (G.obj L ≅ (G.obj (A.obj X))⟦n⟧) :=
  ⟨G.mapIso e ≪≫ ((A ⋙ G).commShiftIso n).app X⟩

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) [Fintype ι] {k : Type} [Field k]
  [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- **The pieces for all levels** are direct images of the constant sheaves on the substacks where
the first columns of the square blocks are zero, with a twist and a shift. -/
theorem nonempty_levelImage_iso [DecidableEq ι] [Finite W.Vertex] [Finite W.Edge] {σ : ι → ℤˣ}
    {A : ι → ℕ} (hA : ∀ t, A t ≤ m t) :
    ∃ s : ℤ, 2 * s = -∑ t, (A t * (A t - σ t) : ℤ) ∧ Nonempty (levelImage k F ℓ hκ σ A ≅
      (kernelPiece A hκ F (adicQuotients ℓ ℤ_[ℓ]) (scalarAut _ (twistUnit k ℓ s)))⟦2 * s⟧) := by
  refine ⟨levelTwist m σ A - (∑ t, m t * {t | σ t = -1}.indicator A t : ℕ),
    two_mul_levelTwist_sub, ?_⟩
  obtain ⟨e⟩ := nonempty_sections_constantTwist_iso (k := k) (F := F) (ℓ := ℓ) hκ hA
    (isBlockUnion_kernelEntries A hκ) (fun _ ↦ rfl) rfl rfl (sub_add_cancel (levelTwist m σ A) _)
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ]
    (nonzeroPart (isBlockUnion_kernelEntries A hκ) k) false
  let G := (QuotientStack.inverseImage (F := F) (W.isSmooth_fromRefined (kernelColumns κ A) k)
    ℤ_[ℓ]).rightAdjoint
  let _ := G.rightDerivedPlusCommShift
  exact nonempty_obj_obj_shift_iso (closedPart F ℤ_[ℓ]
    (nonzeroPart (isBlockUnion_kernelEntries A hκ) k) false) G.rightDerivedFunctorPlus e

variable {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

section Word

open Soergel

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The levels of a letter are at most the size of its square block. -/
theorem le_letterSize (I : Levels μ w) (t : Fin w.length) : (I t : ℕ) ≤ letterSize μ w t :=
  (Nat.le_of_lt_succ (I t).2).trans (min_le_right _ _)

variable (k F ℓ O) in
/-- **The pieces of the weight filtration of a coloured diagram** are direct images of the constant
sheaves on the substacks where the first columns of the square blocks are zero, with a twist and a
shift. -/
theorem nonempty_wordPiece_iso (I : Levels μ w) :
    ∃ s : ℤ, 2 * s = -∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ) ∧
      Nonempty (wordPiece k F ℓ O I ≅ (kernelPiece (fun t ↦ (I t : ℕ)) (injective_letterCorner μ w)
        F (adicQuotients ℓ O) (scalarAut _ (Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom
          (twistUnit k ℓ s))))⟦-∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ)⟧) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := nonempty_levelImage_iso (k := k) (F := F) (ℓ := ℓ) (σ := letterSign w)
    (injective_letterCorner μ w) (le_letterSize I)
  obtain ⟨β⟩ := nonempty_adicQuotients_iso ℓ ℤ_[ℓ] O
  obtain ⟨e'⟩ := nonempty_scalarExtension_kernelPiece_iso (F := F) (k := k) β (twistUnit k ℓ s)
    (fun t ↦ (I t : ℕ)) (injective_letterCorner μ w)
  let E := (scalarExtension ((colouredWeb μ w).stack k) F ℤ_[ℓ] O).mapDerivedPlus
  refine ⟨s, hs, ?_⟩
  rw [← hs]
  exact ⟨E.mapIso e ≪≫ (E.commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso e'⟩

end Word

/-- Let the square blocks of sizes `m t` have the ranks `a t` on a closed substack of an open
substack. The degrees of a piece of the weight filtration with support there. -/
theorem isZero_closedCohomology_of_iso_kernelPiece [Finite W.Edge] {J : ι → ℕ} {ε : ι → ℤˣ}
    {q u : Oˣ} (hq : (q : O) = Nat.card k) {X : Plus (WeilSheaf (W.stack k) F O)}
    (e : X ≅ (kernelPiece J hκ F (adicQuotients ℓ O)
      (scalarAut _ u))⟦-∑ t, (J t * (J t - ε t) : ℤ)⟧)
    {U V : OpenPart (W.stack k)} {a : ι → ℕ}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t) {j : ℤ}
    (hj : j < ∑ t, (2 * ((m t - a t) * (m t - a t - J t) : ℕ) + J t * (J t - ε t) : ℤ)) :
    IsZero ((closedCohomology F O U V true j).obj X) := by
  obtain ⟨i⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) true
    (kernelPiece J hκ F (adicQuotients ℓ O) (scalarAut _ u))
    (a := -∑ t, (J t * (J t - ε t) : ℤ)) (j := j) rfl
  refine IsZero.of_iso ?_ ((closedCohomology F O U V true j).mapIso e ≪≫ i)
  refine isZero_restriction_closedPart_kernelPiece hκ hq u h ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hj
  rw [Nat.cast_sum]
  linarith

end FurtherNotions.WebsterWilliamson
