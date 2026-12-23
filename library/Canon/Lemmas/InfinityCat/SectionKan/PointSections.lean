import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Sections over a point

Evaluation at a vertex `b` identifies the sections over `K` with the fibre over the image of
`b` when `K` is the point `b`, and is natural for restriction.

## Main definitions and results

* `InfinityCat.SectionKan.evalSection`: evaluation of sections at a vertex.
* `InfinityCat.SectionKan.isIso_evalSection`
* `InfinityCat.SectionKan.pre_evalVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.SectionKan

variable {D : Type u} [Category.{0} D] {X K K' : SSet.{u}}

/-- Evaluation of restricted maps. -/
theorem pre_evalVertex (a : K ⟶ K') (b : K _⦋0⦌) :
    (MonoidalClosed.pre a).app X ≫ evalVertex X b = evalVertex X (a.app _ b) := by
  rw [evalVertex, evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp ((MonoidalClosed.pre a).app X), ← lift_whiskerLeft_assoc]
  refine Eq.trans (congrArg (lift (SSet.const b) (𝟙 ((ihom K').obj X)) ≫ ·)
    (MonoidalClosed.id_tensor_pre_app_comp_ev a X)) ?_
  rw [lift_whiskerRight_assoc, const_comp]

/-- Evaluation at the only vertex of a point is an isomorphism. -/
theorem isIso_evalVertex {b : K _⦋0⦌} (hK : 𝟙 K = SSet.const b) :
    IsIso (evalVertex X b) := by
  refine ⟨MonoidalClosed.curry (snd K X), MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
      MonoidalClosed.uncurry_id_eq_ev]
    conv_rhs => rw [← Category.id_comp ((ihom.ev K).app X)]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      refine Eq.trans ?_ (Category.id_comp _).symm
      rw [← Category.comp_id (fst K ((ihom K).obj X)), hK, comp_const]
    · rw [lift_snd]
      exact (Category.id_comp _).symm
  · rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
      ← Category.id_comp (MonoidalClosed.curry (snd K X)), ← lift_whiskerLeft_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]

variable (p : X ⟶ nerve D) (u : K ⟶ nerve D) (P : Set (((ihom K).obj X) _⦋0⦌))

/-- Evaluation of sections at a vertex. -/
def evalSection (b : K _⦋0⦌) :
    (fullSections p u P : SSet.{u}) ⟶ (fibre p (u.app _ b) : SSet.{u}) :=
  Subcomplex.lift ((fullSections p u P).ι ≫ evalVertex X b)
    (range_evalVertex_le p u b inf_le_left)

theorem evalSection_ι (b : K _⦋0⦌) :
    evalSection p u P b ≫ (fibre p (u.app _ b)).ι = (fullSections p u P).ι ≫ evalVertex X b :=
  Subcomplex.lift_ι _ _

/-- **The sections over a point are the fibre.** -/
theorem isIso_evalSection {b : K _⦋0⦌} (hK : 𝟙 K = SSet.const b) :
    IsIso (evalSection p u Set.univ b) := by
  have := isIso_evalVertex (X := X) hK
  have := isIso_evalVertex (X := nerve D) hK
  let g : (fibre p (u.app _ b) : SSet.{u}) ⟶ (ihom K).obj X :=
    (fibre p (u.app _ b)).ι ≫ inv (evalVertex X b)
  have hg : g ≫ (ihom K).map p = SSet.const (homVertexEquiv K (nerve D) u) := by
    rw [← cancel_mono (evalVertex (nerve D) b), Category.assoc, map_evalVertex, Category.assoc,
      IsIso.inv_hom_id_assoc, fibre_ι_comp, const_comp, evalVertex_homVertexEquiv]
  refine ⟨Subcomplex.lift g (le_inf (range_le_fibre _ _ _ hg)
    (range_le_fullSubcomplex _ fun y ↦ trivial)), ?_, ?_⟩
  · rw [← cancel_mono (fullSections p u Set.univ).ι, Category.assoc, Subcomplex.lift_ι,
      reassoc_of% evalSection_ι, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (fibre p (u.app _ b)).ι, Category.assoc, evalSection_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end InfinityCat.SectionKan
