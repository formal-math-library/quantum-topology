import Canon.Lemmas.FurtherTheory.Yoneda.ExtensionUnique
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.TwistedArrow.LeftFibration

/-!
# The arrows of the source of a functor are cofinal in the arrows out of its values

Let `j : C ⟶ D` be a functor of infinity-categories.  Every arrow of `C` gives an arrow of `D` with
source in the image of `j`.  This map is right cofinal.  To see it, factor it as a left anodyne map
followed by a left fibration `p`.  The twisted arrows out of the values of `j` map back to the total
space of `p` over `Cᵒᵖ ⊗ D`, because the map extends along them.  By uniqueness of such extensions
this is an inverse of `p` over the base, so `p` is a trivial fibration.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 5.6.9.
See more: Lurie, Kerodon, Proposition 8.2.4.9, Variant 8.2.4.5 (tags 045P, 045G); Stevenson,
Covariant model structures and simplicial localization, arXiv:1512.04815, Definition 2.8.

## Main result

* `FurtherTheory.TwistedArrowUnique.isRightCofinal_ofArrows`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace FurtherTheory.TwistedArrowUnique

variable {C D : SSet.{u}} (j : C ⟶ D)

/-- The arrows out of the values of `j` form a left fibration over their sources and targets. -/
theorem leftFibrations_base [Quasicategory D] : leftFibrations (base j) := by
  have h : leftFibrations (twistedDiagonal D) := by
    rintro _ _ _ ⟨i, hi⟩
    exact SSet.TwistedArrow.isLeftFibration_twistedDiagonal D _ i hi
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (IsPullback.of_hasPullback (twistedDiagonal D) (opFunctor.map j ▷ D)) h

/-- The map from the twisted arrows of `C` to the arrows of `D` out of the values of `j` is right
cofinal. -/
theorem isRightCofinal_ofArrows [Quasicategory C] [Quasicategory D]
    (h : edgewiseSubdivision.map j ≫ D.twistedDiagonal =
      (C.twistedDiagonal ≫ (C.op ◁ j)) ≫ (opFunctor.map j ▷ D)) :
    InfinityCat.IsRightCofinal (ofArrows j h) := by
  obtain ⟨Z, i, p, _, hi, hp, hip⟩ := exists_leftAnodyne_comp_leftFibration (ofArrows j h)
  have hb := leftFibrations_base j
  have hq : leftFibrations (p ≫ base j) := leftHornInclusions.rlp.comp_mem _ _ hp hb
  have hgb : ofArrows j h ≫ base j = twistedDiagonal C ≫ (C.op ◁ j) := pullback.lift_snd _ _ _
  have hbase : i ≫ p ≫ base j = twistedDiagonal C ≫ (C.op ◁ j) := by rw [reassoc_of% hip, hgb]
  -- the left anodyne map extends to the arrows out of the values of `j`
  obtain ⟨φ, hφ, H, H₀, H₁, hH⟩ := SSet.TwistedArrow.exists_extension_along hq i
    hbase (arrow j) (source j) (arrow_comp_fst j) (ofArrows j h) (pullback.lift_fst _ _ _)
    (by rw [source, reassoc_of% hgb, whiskerLeft_fst])
  replace hφ : φ ≫ p ≫ base j = base j := hφ.trans (lift_source_eq_base j)
  -- the extension is a section of `p` up to equivalence, since both agree on the arrows of `C`
  have h₁ : InfinityCat.AreNaturallyEquivalentOver (base j) (φ ≫ p) (𝟙 _) := by
    refine areNaturallyEquivalentOver_of_ofArrows (h := h) hb (by rw [Category.assoc, hφ])
      (Category.id_comp _) ?_
    refine areNaturallyEquivalentOver_of_homotopy hb (H ≫ p) (by rw [reassoc_of% H₀])
      (by rw [reassoc_of% H₁, hip, Category.comp_id]) ?_
    rw [Category.assoc, hH, Category.assoc, Category.assoc, hφ, hbase, hgb]
  -- it is also a retraction of `p`, since a left anodyne map is an equivalence over the base
  have h₂ : InfinityCat.AreNaturallyEquivalentOver (p ≫ base j) (𝟙 Z) (p ≫ φ) := by
    have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
    have : Quasicategory (C.op ⊗ D) := InfinityCat.quasicategory_tensorObj _ _
    have hcc := hq.isCoCartesianFibration
    obtain ⟨L, hL, hLi, hL₁⟩ := hq.exists_homotopy_lift_one_of_const i (p ≫ base j) H (𝟙 Z)
      hH (Category.id_comp _) (by rw [Category.comp_id, H₁])
    obtain ⟨K, hK₀, hK₁, hK, -⟩ := hq.exists_homotopy_of_leftAnodyne i hi (p ≫ φ) (ι₀ ≫ L)
      (by rw [reassoc_of% hip, ← ι₀_comp_assoc, hLi, H₀])
      (by rw [Category.assoc, Category.assoc, hφ, hL, ι₀_fst_assoc])
    refine InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hcc
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hcc
        (areNaturallyEquivalentOver_of_homotopy hq K hK₀ hK₁ hK)
        (areNaturallyEquivalentOver_of_homotopy hq L rfl hL₁ ?_))
    rw [hL, Category.assoc, hL, ι₀_fst_assoc]
  have htriv := InfinityCat.pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver hp hb
    ⟨rfl, φ, hφ, h₂, h₁⟩
  rw [← hip]
  exact FoundationalLemmas.Cofinal.isRightCofinal_comp
    (FoundationalLemmas.Cofinal.isRightCofinal_of_leftAnodyne hi)
    (FoundationalLemmas.Cofinal.isRightCofinal_of_rlp_monomorphisms htriv)

end FurtherTheory.TwistedArrowUnique
