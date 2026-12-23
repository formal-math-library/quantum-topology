/-
Single morphisms with a right adjoint.
-/
import Canon.CobordismLurie.AdjointCells
import Canon.Lemmas.Links2.Proofs.HigherCat.Adjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjointsBasic

/-!
# Single morphisms with a right adjoint

In the proofs a `k`-morphism has a right adjoint, `Canon.MultiSimplicialSpace.HasRightAdjointAt`,
when up to paths it is a 1-morphism of an iterated space of morphisms with a right adjoint there.
In an injectively fibrant complete n-fold Segal space the right adjoints of 1-morphisms are the
official ones, `CobordismLurie.HasRightAdjointCell`.

## Main results

* `Published2.Links.HigherCat.hasRightAdjointAt_one_iff`: 1-morphisms.
* `Published2.Links.HigherCat.hasRightAdjointAt_iff`: morphisms of any dimension.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open Canon.MultiSimplicialSpace

namespace Published2.Links.HigherCat

/-- **A 1-morphism has a right adjoint in the sense of the proofs exactly if it has an official
one**, in an injectively fibrant n-fold Segal space that is complete in its second direction. -/
theorem hasRightAdjointAt_one_iff {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)}
    (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hC : SatisfiesCSS X ⟨1, by omega⟩)
    (c : (X.obj (op (Canon.MultiSimplex.cell 1 (n + 2)))) _⦋0⦌) :
    HasRightAdjointAt 1 X c ↔ HasRightAdjointCell X (cellPoint c) := by
  obtain ⟨x, y, f, rfl⟩ := exists_hom_eq (X := X) c
  exact ⟨fun h => (exists_rightAdjoint_iff hX hN hC f).1 (of_holdsAt_one isPairStable_right hX h),
    fun h => holdsAt_one_iff.2 ⟨x, y, f, rfl, (exists_rightAdjoint_iff hX hN hC f).2 h⟩⟩

/-- Properties of 1-morphisms that agree in complete spaces agree in all dimensions. -/
theorem holdsAt_congr {P Q : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)}
      {x y : X.Object}, (Hom x y).Object → Prop}
    (h : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)}, Canon.IsInjectivelyFibrant X →
      X.IsCompleteNFoldSegalSpace → ∀ {x y : X.Object} (f : (Hom x y).Object), P f ↔ Q f)
    {k n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n} (hX : Canon.IsInjectivelyFibrant X)
    (hC : X.IsCompleteNFoldSegalSpace) (c : (X.obj (op (Canon.MultiSimplex.cell k n))) _⦋0⦌) :
    HoldsAt P k X c ↔ HoldsAt Q k X c := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih =>
    match k, n with
    | 0, 0 => exact Iff.rfl
    | 0, 1 => exact Iff.rfl
    | _ + 1, 0 => exact Iff.rfl
    | 0, _ + 2 =>
      rw [holdsAt_one_iff, holdsAt_one_iff]
      exact exists₃_congr fun x y f => and_congr_right fun _ => h hX hC f
    | _ + 1, _ + 1 =>
      rw [holdsAt_succ_iff, holdsAt_succ_iff]
      exact exists₃_congr fun x y d => and_congr_right fun _ =>
        ih (isInjectivelyFibrant_hom x y hX) (hC.hom hX x y) d

/-- **A morphism of any dimension has a right adjoint in the sense of the proofs exactly if up to
paths it is a 1-morphism of an iterated space of morphisms with an official right adjoint**, in an
injectively fibrant complete n-fold Segal space. -/
theorem hasRightAdjointAt_iff {k n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}
    (hX : Canon.IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace)
    (c : (X.obj (op (Canon.MultiSimplex.cell k n))) _⦋0⦌) :
    HasRightAdjointAt k X c ↔
      HoldsAt (fun {_ Y _ _} f => HasRightAdjointCell Y (cellPoint (k := 1) f.1)) k X c :=
  holdsAt_congr (fun hX hC _ _ f =>
    exists_rightAdjoint_iff hX hC.1 ((isCompleteNFoldSegalSpace_iff.1 hC).2.2 _) f) hX hC c

end Published2.Links.HigherCat
