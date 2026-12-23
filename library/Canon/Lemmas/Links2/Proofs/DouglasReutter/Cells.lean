import Canon.DouglasReutter.PentagonComposition
import Canon.Lemmas.DouglasReutter.Moves.Cells

/-!
# Cells between words and 2-morphisms

The invariance proof of the state sum of Douglas and Reutter writes 1-morphisms of a semistrict
monoidal 2-category as words and 2-morphisms as cells between words.  This file compares two
constructions with cells with those of the library.

## Main results

* `Published2.Links.DouglasReutter.longSide_lof`: the long side of the pentagon,
  `DouglasReutter.Moves.longPath`, is the long side composition map
  `DouglasReutter.SimplexLabel.longSide` where that is defined.
* `Published2.Links.DouglasReutter.backTrace_eq_cellTrace_smul`: the trace
  `DouglasReutter.Moves.cellTrace` of a cell is its 2-spherical trace
  `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.backTrace` as a scalar.
* `Published2.Links.DouglasReutter.exists_cellTrace`: every 2-spherical trace is the trace of a
  cell.
-/

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Moves
open scoped TensorProduct DirectSum

universe w' w v u

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

open scoped Classical in
/-- The positive long side composition map `DouglasReutter.SimplexLabel.longSide` of a labelled
4-simplex is `DouglasReutter.Moves.longPath` on pure tensors of a summand: for all labellings with
values in a simplicial skeleton `ω`, all labels `l` of the inner edge and triangles from `ω` and all
2-morphisms on the three tetrahedra.  The construction with cells allows any 1-morphisms. -/
theorem longSide_lof {σ : SimplexLabel M 4} {ω : DouglasReutter.Skeleton M} (hσ : σ.IsIn ω)
    (l : σ.LongLabel ω)
    (a₄ : assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3) ⟶ assocRight M l.2.2.1.1 l.2.1.1)
    (a₂ : assocLeft M l.2.1.1 (σ.tri 0 3 4) ⟶ assocRight M l.2.2.2.1 (σ.tri 0 1 4))
    (a₀ : assocLeft M l.2.2.1.1 l.2.2.2.1 ⟶ assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)) :
    HEq (σ.longSide ω h hσ true (DirectSum.lof k _ _ l (a₄ ⊗ₜ (a₂ ⊗ₜ a₀))))
      (longPath (toCell a₄) (toCell a₂) (toCell a₀)) :=
  (heq_of_eq (DirectSum.toModule_lof (M := σ.LongSpace ω k true) k l _)).trans
    (composeLongPos_heq a₄ a₂ a₀)

section Trace

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

/-- The 2-spherical trace of a cell from a word to itself is the identity times the trace
`DouglasReutter.Moves.cellTrace` of the cell, for every word. -/
theorem backTrace_eq_cellTrace_smul {x y : List B} {w : M.Word x y} (α : Word.Cell w w) :
    S.backTrace α = cellTrace h S α • 𝟙 (𝟙 M.tensorUnit) :=
  h.endUnitEquiv.injective
    ((map_smul h.endUnitEquiv (cellTrace h S α) (1 : End (𝟙 M.tensorUnit))).trans
      (by rw [map_one, smul_eq_mul, mul_one, cellTrace])).symm

/-- Every 2-endomorphism of a 1-morphism is a cell of a word with one letter, and its 2-spherical
trace is the identity times the trace of the cell. -/
theorem exists_cellTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    ∃ (w : M.Word [A] [X]) (β : Word.Cell w w), w.eval = f ∧ HEq β α ∧
      S.backTrace α = cellTrace h S β • 𝟙 (𝟙 M.tensorUnit) := by
  let w : M.Word [A] [X] := Word.single [] (a := [A]) (c := [X]) f []
  have hw : w.eval = f := eq_of_heq
    ((heq_of_eq (Word.eval_single _ _ _)).trans (M.tensorBetween_nil_obj (a := [A]) (c := [X]) f))
  have hβ : HEq (eqToHom hw ≫ α ≫ eqToHom hw.symm) α := eqToHom_conj_cell_heq _ _ _
  refine ⟨w, eqToHom hw ≫ α ≫ eqToHom hw.symm, hw, hβ, ?_⟩
  rw [← backTrace_eq_cellTrace_smul]
  exact (backTrace_congr S rfl rfl (heq_of_eq hw) hβ).symm

end Trace

end Published2.Links.DouglasReutter
