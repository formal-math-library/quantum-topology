/-
The clasp and the kinked clasp of two arcs as tangles.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspWords
import Canon.Lemmas.FurtherTheory.CylinderValues.OneClasp
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedWrithe

/-!
# The tangles of a clasp and of a kinked clasp

A word of slabs of one top arc and one bottom arc is the word of a diagram of a tangle with standard
ends.  The writhes of the clasp are those of the linking matrix of the product, and the kink of the
other one frames its bottom arc.

## Main results

* `FurtherTheory.CylinderValues.exists_standardEnds_pair`.
* `FurtherTheory.CylinderValues.exists_hookTangle`.
* `FurtherTheory.CylinderValues.exists_kinkedTangle`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations TangleB StrandChord Matrix
open Autonomous.WordCat (Slab IsPath)

/-- A word of slabs that runs through a top arc and a bottom arc is drawn by a tangle with standard
ends, whose writhes are counted along the word. -/
theorem exists_standardEnds_pair {W : List (Slab RibbonCat.sig)}
    (hW : IsPath [true, false] W [true, false])
    {acc : List (ℤ × (ArcIndex 1 1 ⊕ Fin 0) × (ArcIndex 1 1 ⊕ Fin 0))}
    (hacc : readWord W [.inl (.inr 0), .inl (.inr 0)] [.inl (.inl 0)] =
      some ([.inl (.inl 0), .inl (.inl 0)], [], acc)) :
    ∃ S : FramedTangleB (1 + 1) 0, HasStandardEnds S ∧
      ∃ D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S ∧ D.slabWord = W ∧
        D.top = bulletWord (NonAssocWord.of ()) ∧ D.bottom = bulletWord (NonAssocWord.of ()) ∧
        ∀ u v, D.writhe u v = labelWeight u v acc := by
  obtain ⟨S, hS, D, hD, ⟨hw, hb⟩, hwr⟩ := exists_standardEnds_of_readWord
    (g := 1) (f := 1) (k := 0) (tops := [.inl (.inl 0)]) (bots := [.inl (.inr 0)]) (circs := [])
    rfl rfl rfl hW (List.Perm.refl _) hacc
  have ht : boundarySigns D.top = [true, false] := by
    have h := D.isPath_slabWord
    rw [hw, hb] at h
    exact RibbonCat.isPath_tgt_unique h hW
  exact ⟨S, hS, D, hD, hw, eq_pair_of_boundarySigns ht, eq_pair_of_boundarySigns hb, hwr⟩

/-- **The tangle of a clasp** has the writhes of the linking matrix of the product. -/
theorem exists_hookTangle : ∃ S : FramedTangleB (1 + 1) 0, HasStandardEnds S ∧
    ∃ D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S ∧
      D.slabWord = claspWord false true true ∧
      D.top = bulletWord (NonAssocWord.of ()) ∧ D.bottom = bulletWord (NonAssocWord.of ()) ∧
      ∀ a b, D.writhe (.inl a) (.inl b) =
        (if a = b then 1 else 2) * (fromBlocks 0 1 1 0 : Matrix (ArcIndex 1 1) _ ℤ) a b := by
  obtain ⟨S, hS, D, hD, hw, ht, hb, hwr⟩ :=
    exists_standardEnds_pair (isPath_claspWord false true true) rfl
  refine ⟨S, hS, D, hD, hw, ht, hb, fun a b => ?_⟩
  rw [hwr]
  revert a b
  decide

/-- **The tangle of a kinked clasp** has a bottom arc of framing `-1`. -/
theorem exists_kinkedTangle : ∃ S : FramedTangleB (1 + 1) 0, HasStandardEnds S ∧
    ∃ D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S ∧
      D.slabWord = kinkedWord true true ∧
      D.top = bulletWord (NonAssocWord.of ()) ∧ D.bottom = bulletWord (NonAssocWord.of ()) ∧
      ∀ a b, D.writhe (.inl a) (.inl b) =
        (if a = b then 1 else 2) * (fromBlocks 0 1 1 (-1) : Matrix (ArcIndex 1 1) _ ℤ) a b := by
  obtain ⟨S, hS, D, hD, hw, ht, hb, hwr⟩ :=
    exists_standardEnds_pair (isPath_kinkedWord true true) rfl
  refine ⟨S, hS, D, hD, hw, ht, hb, fun a b => ?_⟩
  rw [hwr]
  revert a b
  decide

end FurtherTheory.CylinderValues

end
