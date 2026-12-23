/-
Changes of the colours of framings, in the proofs and officially.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Elbow
import Canon.Lemmas.Links2.Proofs.HigherBordism.FieldDiagrams

/-!
# Changes of the colours of framings

A framing coloured by a space `X` is a structure given by the trivial bundle over `X`.  A map of
spaces gives a bundle map of the trivial bundles, which is the identity on the fibres.  The
official change of the tangential structure along this bundle map is the change of colours of the
proofs.

## Main definitions and results

* `Published2.Links.HigherBordism.trivialBundleMap`: the bundle map given by a map of spaces.
* `Published2.Links.HigherBordism.map_comp_recolour`: the changes of colours.
-/

open CategoryTheory Bundle Canon.Bordism HigherBord CobordismLow
open Published2.StructuredBordism (IsBundleMap)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- The bundle map of the trivial bundles of rank `n` given by a map of spaces. -/
def trivialBundleMap
    (p : TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial Y (EuclideanSpace ℝ (Fin n))) :=
  ⟨f p.proj, p.snd⟩

/-- This is a bundle map, and the identity on the fibres. -/
theorem isBundleMap_trivialBundleMap : IsBundleMap (trivialBundleMap (n := n) f) := by
  have h := (Bundle.Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin n))).continuous
  exact ⟨(Bundle.Trivial.isInducing_toProd Y _).continuous_iff.2
    ((f.continuous.comp (continuous_fst.comp h)).prodMk (continuous_snd.comp h)),
    fun x => ⟨f x, .refl ℝ _, fun _ => rfl⟩⟩

/-- The effect of the bundle map on the vectors at the standard basis and the colour of a class. -/
theorem colourOfClass_classFun (c : TrivialClass n X) :
    colourOfClass n Y (classFun (isBundleMap_trivialBundleMap f) c) =
      ((colourOfClass n X c).1, f (colourOfClass n X c).2) := by
  induction c using Quotient.inductionOn with | _ z =>
  rw [classFun_mk (isBundleMap_trivialBundleMap f) z (y := f z.1.proj) (e := .refl ℝ _)
    (fun _ => rfl) z.1.basis]
  have h : (fun j => frameHom z ((LinearEquiv.refl ℝ _).symm (z.1.basis j))) = z.2 :=
    funext (frameHom_basis z)
  rw [h]
  rfl

/-- **Changes of the colours of framings.**  Let `f` be a map from the space `X` to the space `Y`.
The natural maps from the official curves with a structure in a trivial line bundle to the curves
with coloured framings carry the official change of the tangential structure along the bundle map
of `f` to the change of colours along `f`. -/
theorem map_comp_recolour :
    Functor.uncurry.map (StructuredBordism.map (isBundleMap_trivialBundleMap f) 1 1) ≫
        colouredComparison 1 Y =
      colouredComparison 1 X ≫ Slices.recolour f := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colouredMap 1 Y)
    (map_comp_strToFieldBord (isBundleMap_trivialBundleMap f))).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (strToFieldBord _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun σ => ?_)
  exact StructuredFamily.eq_of_value_eq rfl fun p hp _ => colourOfClass_classFun f
    (Opens.value (σ : StructuredFamily (fieldStructure (structureClassType 1
      (OrthonormalFrameB 1 (Bundle.Trivial X (EuclideanSpace ℝ (Fin 1)))))) _ _ _) ⟨p, hp⟩)

end Published2.Links.HigherBordism

end
