/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Rows of strands and tensor products of families

## Main definitions

* `FurtherTheory.GraphHQFT.rowIso`: the tensor product of a family of objects isomorphic to the
  strands of a row is isomorphic to the object of the row.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The tensor product of a family of objects isomorphic to the strands of a row is isomorphic to
the object of the row. -/
def rowIso {ι : Type} (V : ι → C) : ∀ {m n : ℕ} (h : m = n) {Y : Fin m → C} {l : Fin n → G × ι},
    (∀ i, Y i ≅ (S.action.F (l (i.cast h)).1).obj (V (l (i.cast h)).2)) →
      (tensorObj Y ≅ rowObj S V (List.ofFn l))
  | 0, 0, _, _, _, _ => Iso.refl _
  | _ + 1, _ + 1, h, _, l, f =>
    (f 0 ⊗ᵢ rowIso V (Nat.succ.inj h) (l := fun i => l i.succ) fun i => f i.succ) ≪≫
      eqToIso (congrArg (rowObj S V) (List.ofFn_succ (f := l))).symm

end FurtherTheory.GraphHQFT

end
