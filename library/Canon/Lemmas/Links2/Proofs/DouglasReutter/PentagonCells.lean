import Canon.Lemmas.DouglasReutter.Moves.Cells
import Canon.Lemmas.DouglasReutter.Reorder.Pentagon

/-!
# The pentagonator endomorphisms as composites of cells

The invariance proof of the state sum of Douglas and Reutter writes the pentagonator endomorphism of
a 4-simplex as a composite of cells between words, `DouglasReutter.Reorder.posCells` or
`DouglasReutter.Reorder.negCells`.  The cells of a tetrahedron are its 2-morphisms, and for the same
2-morphisms these composites are the official pentagonator endomorphisms with the interchanger or
its inverse.

## Main results

* `Published2.Links.DouglasReutter.bijective_toCell`, `bijective_toCell'`: cells of a tetrahedron.
* `Published2.Links.DouglasReutter.posCells_heq_pentagonPos`: a positive 4-simplex.
* `Published2.Links.DouglasReutter.negCells_heq_pentagonNeg`: a negative 4-simplex.
-/

open CategoryTheory Bicategory SemistrictMonoidal Word
open DouglasReutter DouglasReutter.Moves DouglasReutter.Reorder

universe w v u

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

section Cells

variable {a b c p p' q : B} {t : M.tensorObj a b ⟶ p} {t' : M.tensorObj p c ⟶ q}
  {s : M.tensorObj b c ⟶ p'} {s' : M.tensorObj a p' ⟶ q}

/-- Every cell from the first association of a tetrahedron to the second is that of exactly one
2-morphism. -/
theorem bijective_toCell :
    Function.Bijective (toCell : (assocLeft M t t' ⟶ assocRight M s s') → _) :=
  ((eqToIso (Moves.eval_leftWord t t').symm).homCongr
    (eqToIso (Moves.eval_rightWord s s').symm)).bijective

/-- Every cell from the second association of a tetrahedron to the first is that of exactly one
2-morphism. -/
theorem bijective_toCell' :
    Function.Bijective (toCell' : (assocRight M s s' ⟶ assocLeft M t t') → _) :=
  ((eqToIso (Moves.eval_rightWord s s').symm).homCongr
    (eqToIso (Moves.eval_leftWord t t').symm)).bijective

end Cells

variable {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₁₂₃ : M.tensorObj b c ⟶ e₁₃)
  (t₂₃₄ : M.tensorObj c d ⟶ e₂₄) (t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃)
  (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃) (t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄)
  (t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄) (t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄)
  (t₀₂₄ : M.tensorObj e₀₂ e₂₄ ⟶ e₀₄) (t₀₃₄ : M.tensorObj e₀₃ d ⟶ e₀₄)

/-- **The pentagonator endomorphism of a positive 4-simplex**: for all ten 1-morphisms and all five
2-morphisms, the composite of their cells is the official one with the interchanger. -/
theorem posCells_heq_pentagonPos
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    HEq (posCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ (toCell a₄) (toCell a₂)
        (toCell a₀) (toCell' b₃) (toCell' b₁))
      (pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁) :=
  (pentagonPos_heq_posCells _ _ _ _ _ _ _ _ _ _ (toCell_heq a₄) (toCell_heq a₂) (toCell_heq a₀)
    (toCell'_heq b₃) (toCell'_heq b₁)).symm

/-- **The pentagonator endomorphism of a negative 4-simplex**: for all ten 1-morphisms and all five
2-morphisms, the composite of their cells is the official one with the inverse interchanger. -/
theorem negCells_heq_pentagonNeg
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    HEq (negCells t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ (toCell a₁) (toCell a₃)
        (toCell' b₀) (toCell' b₂) (toCell' b₄))
      (pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄) :=
  (pentagonNeg_heq_negCells _ _ _ _ _ _ _ _ _ _ (toCell_heq a₁) (toCell_heq a₃) (toCell'_heq b₀)
    (toCell'_heq b₂) (toCell'_heq b₄)).symm

end Published2.Links.DouglasReutter
