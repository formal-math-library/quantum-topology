/-
Adjunctions between 1-morphisms of the Morita 3-category of finitely cocomplete categories, in its
homotopy 2-category.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction
import Canon.Lemmas.CategoryTheory.Bicategory.Anabicategory.Adjointness
import Canon.Lemmas.CategoryTheory.Bicategory.HomotopyAdjoint
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.InducedAdjoint
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Proofs.Anabicategory

/-!
# Adjunctions in the homotopy 2-category of `Alg₁(Cat_k)`

* `HigherFusion.BimodCatC.isAdjointness`: adjointness of 2-morphisms has the expected properties.
* `HigherFusion.BimodCatC.Adjunction.isAdjunction`,
  `HigherFusion.BimodCatC.Adjunction.ofIsAdjunction`: adjunctions of 1-morphisms are those of the
  homotopy 2-category.
-/

open CategoryTheory TensorCat

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff IsLeftAdjointTo isLeftAdjointTo_inv)

universe w

noncomputable section

namespace HigherFusion.BimodCatC

open Composite

variable (k : Type w) [Field k]

/-- Adjointness of isomorphism classes of 2-morphisms is preserved by composition along objects. -/
theorem isAdjointness : (anabicategory k).IsAdjointness fun _ _ _ _ φ ψ => IsLeftAdjointTo φ ψ where
  inv i := isLeftAdjointTo_inv i
  comp h h' := h.comp h'
  map p p' h h' := by
    obtain ⟨F, F', rfl, rfl, ⟨aF⟩⟩ := h
    obtain ⟨G, G', rfl, rfl, ⟨aG⟩⟩ := h'
    obtain ⟨H, hH⟩ := exists_isInduced p p' F G
    obtain ⟨H', hH'⟩ := exists_isInduced p' p F' G'
    exact ⟨H, H', hH.induced_eq.symm, hH'.induced_eq.symm, hH.nonempty_adjunction hH' aF aG⟩
  right_unique h h' := h.right_unique h'
  left_unique h h' := h.left_unique h'

variable {k} {A B : TensorCatC k} {F : BimodCatC k A B} {G : BimodCatC k B A}

/-- An adjunction is one in the homotopy 2-category. -/
theorem Adjunction.isAdjunction (a : Adjunction F G) :
    @Anabicategory.IsAdjunction _ (anabicategory k) A B ⟨F⟩ ⟨G⟩ ⟨a.GF⟩ ⟨a.FG⟩ a.compGF a.compFG
      (homMk a.unit) (homMk a.counit) := by
  obtain ⟨X, Y, cX, cY, h₁, α, α', h₂, hh₁, hα, i, j, hh₂, h⟩ := a.left_zigzag
  obtain ⟨X', Y', cX', cY', h₁', β, h₂', hh₁', hβ, hh₂', h'⟩ := a.right_zigzag
  have hα' : (associator a.compFG cY a.compGF cX).inv = homMk α' :=
    ((Iso.hom_comp_eq_id _).1 ((congrArg (· ≫ _) hα.associator_hom).trans (homMk_eq_iff.2 j))).symm
  refine .mk' (p := cX) (q := cY) (p' := cX') (q' := cY') ?_ ?_
  · exact (congrArg₂ (· ≫ ·) hh₁.induced_eq (congrArg₂ (· ≫ ·) hα' hh₂.induced_eq)).trans
      (homMk_eq_iff.2 h)
  · exact (congrArg₂ (· ≫ ·) hh₁'.induced_eq (congrArg₂ (· ≫ ·) hβ.associator_hom
      hh₂'.induced_eq)).trans (homMk_eq_iff.2 h')

/-- An adjunction in the homotopy 2-category, for given representatives of the unit and of the
counit, is an adjunction. -/
def Adjunction.ofIsAdjunction {GF : BimodCatC k A A} {FG : BimodCatC k B B} {c : Composite F G GF}
    {d : Composite G F FG} {η : regular A ⟶ GF} {ε : FG ⟶ regular B}
    (h : (anabicategory k).IsAdjunction (f := ⟨F⟩) (g := ⟨G⟩) (gf := ⟨GF⟩) (fg := ⟨FG⟩) c d
      (homMk η) (homMk ε)) : Adjunction F G where
  GF := GF
  compGF := c
  FG := FG
  compFG := d
  unit := η
  counit := ε
  left_zigzag := by
    obtain ⟨X, ⟨cX⟩⟩ := exists_composite GF F
    obtain ⟨Y, ⟨cY⟩⟩ := exists_composite F FG
    obtain ⟨h₁, hh₁⟩ := exists_isInduced (rightUnit F) cX η (𝟙 F)
    obtain ⟨h₂, hh₂⟩ := exists_isInduced cY (leftUnit F) (𝟙 F) ε
    obtain ⟨-, α, hα, -⟩ := exists_associator d cY c cX
    obtain ⟨α', e⟩ := Quotient.exists_rep (associator d cY c cX).inv
    refine ⟨X, Y, cX, cY, h₁, α, α', h₂, hh₁, hα, homMk_eq_iff.1 ?_, homMk_eq_iff.1 ?_, hh₂,
      homMk_eq_iff.1 ?_⟩
    · exact (congrArg₂ (· ≫ ·) e hα.associator_hom.symm).trans (Iso.inv_hom_id _)
    · exact (congrArg₂ (· ≫ ·) hα.associator_hom.symm e).trans (Iso.hom_inv_id _)
    · exact (congrArg₂ (· ≫ ·) hh₁.induced_eq (congrArg₂ (· ≫ ·) e.symm hh₂.induced_eq)).symm.trans
        (h.left (x := ⟨X⟩) (y := ⟨Y⟩) cX cY)
  right_zigzag := by
    obtain ⟨X, ⟨cX⟩⟩ := exists_composite G GF
    obtain ⟨Y, ⟨cY⟩⟩ := exists_composite FG G
    obtain ⟨h₁, hh₁⟩ := exists_isInduced (leftUnit G) cX (𝟙 G) η
    obtain ⟨h₂, hh₂⟩ := exists_isInduced cY (rightUnit G) ε (𝟙 G)
    obtain ⟨-, α, hα, -⟩ := exists_associator c cX d cY
    refine ⟨X, Y, cX, cY, h₁, α, h₂, hh₁, hα, hh₂, homMk_eq_iff.1 ?_⟩
    exact (congrArg₂ (· ≫ ·) hh₁.induced_eq (congrArg₂ (· ≫ ·) hα.associator_hom
      hh₂.induced_eq)).symm.trans (h.right (x := ⟨X⟩) (y := ⟨Y⟩) cX cY)

end HigherFusion.BimodCatC

end
