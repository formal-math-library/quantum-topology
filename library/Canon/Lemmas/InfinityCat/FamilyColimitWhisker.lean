import Canon.InfinityCat.FamilyColimit
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# The universal property of a colimit of a family, in the homotopy 2-category

Let `j : R ⟶ C` be a colimit in `Pr^L` of a family of presentable infinity-categories.  A cocone
of the family into a presentable infinity-category extends along `j`, and transformations between
colimit-preserving functors out of `C` are those between their restrictions along `j`.

## Main results

* `InfinityCat.IsFamilyColimit.exists_extension`: cocones extend.
* `InfinityCat.IsFamilyColimit.bijective_whiskerLeft`: transformations extend uniquely.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

namespace IsFamilyColimit

/-- A cocone into a presentable infinity-category extends along a colimit of the family. -/
theorem exists_extension {S R : SSet.{u}} {C E : SSet.QCat.{u}} {p : R ⟶ S} {j : R ⟶ C.obj}
    (hj : IsFamilyColimit.{w} p j) [Quasicategory E.obj] (hE : IsPresentable.{w} E.obj)
    {F : R ⟶ E.obj} (hF : IsFamilyCocone.{w} p F) :
    ∃ L : C ⟶ E, SSet.PreservesSmallColimits.{w} L.hom ∧
      AreNaturallyEquivalent (j ≫ L.hom) F := by
  obtain ⟨Φ, hΦ, -, -, Ψ, -, hΨ⟩ := hj.2.2.2.2.2 E.obj hE
  let v : (familyCocones.{w} p E.obj : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv R E.obj F, (vertex_mem_fullSubcomplex_iff _).2
      (show IsFamilyCocone.{w} p _ by rwa [Equiv.symm_apply_apply])⟩
  refine ⟨ObjectProperty.homMk ((homVertexEquiv C.obj E.obj).symm (Ψ.app _ v).1),
    (vertex_mem_fullSubcomplex_iff (Ψ.app _ v).1).1 (Ψ.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso]
  have : Quasicategory (familyCocones.{w} p E.obj : SSet.{u}) := quasicategory_fullSubcomplex _
  have h := nonempty_hoIso_map (familyCocones.{w} p E.obj).ι
    (vertexIso_app_of_areNaturallyEquivalent hΨ v)
  have e : (familyCocones.{w} p E.obj).ι.app _ (Φ.app _ (Ψ.app _ v)) =
      homVertexEquiv R E.obj (j ≫ (homVertexEquiv C.obj E.obj).symm (Ψ.app _ v).1) := by
    rw [← NatTrans.comp_app_apply, hΦ, NatTrans.comp_app_apply]
    exact congrArg (((MonoidalClosed.pre j).app E.obj).app _)
      ((homVertexEquiv C.obj E.obj).apply_symm_apply (Ψ.app _ v).1).symm
  exact e ▸ h

/-- Transformations between colimit-preserving functors out of a colimit of a family are those
between their restrictions. -/
theorem bijective_whiskerLeft {S : SSet.{u}} {R C E : SSet.QCat.{u}} {p : R.obj ⟶ S} {j : R ⟶ C}
    (hj : IsFamilyColimit.{w} p j.hom) [Quasicategory E.obj] (hE : IsPresentable.{w} E.obj)
    {f g : C ⟶ E} (hf : SSet.PreservesSmallColimits.{w} f.hom)
    (hg : SSet.PreservesSmallColimits.{w} g.hom) :
    Function.Bijective fun m : f ⟶ g => j ◁ m := by
  obtain ⟨Φ, hΦ, hΦe⟩ := hj.2.2.2.2.2 E.obj hE
  refine TwoCells.bijective_whiskerLeft_of_isEquivalence j Φ hΦ hΦe ?_ ?_
  · change SSet.PreservesSmallColimits.{w} _
    rwa [show TwoCells.vertex f = homVertexEquiv C.obj E.obj f.hom from rfl, Equiv.symm_apply_apply]
  · change SSet.PreservesSmallColimits.{w} _
    rwa [show TwoCells.vertex g = homVertexEquiv C.obj E.obj g.hom from rfl, Equiv.symm_apply_apply]

end IsFamilyColimit

end InfinityCat
