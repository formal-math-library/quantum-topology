import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor

/-!
# The transform of families with a kernel

Two spaces over the operations and the base have as middle space their points over one operation
and one base point.  A kernel on it, a section of its family over the operators, takes a family of
sections on the first space to one on the middle space: pull back and tensor with the kernel.
Following this with a map of families back to the second space, the relative right adjoint of
pullback, is the transform.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main definitions

* `LanglandsTheory.FamilyTransform.middle`, with `middleOperation` and `middleBase`.
* `LanglandsTheory.FamilyTransform.fromFirst`, `fromSecond`: pullbacks to the middle family.
* `LanglandsTheory.FamilyTransform.kernelTransform`: the transform.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (ω' : W' ⟶ nerve (Operation π)) (β' : W' ⟶ B)

/-- The points of two spaces over one operation and one base point. -/
abbrev middle : SSet.{w} :=
  Limits.pullback (CartesianMonoidalCategory.lift ω β) (CartesianMonoidalCategory.lift ω' β')

/-- The operation of such a pair. -/
abbrev middleOperation : middle ω β ω' β' ⟶ nerve (Operation π) :=
  pullback.fst _ _ ≫ ω

/-- The base point of such a pair. -/
abbrev middleBase : middle ω β ω' β' ⟶ B :=
  pullback.fst _ _ ≫ β

/-- The second member has the same operation. -/
theorem snd_operation :
    pullback.snd _ _ ≫ ω' = middleOperation ω β ω' β' := by
  simpa using ((pullback.condition (f := CartesianMonoidalCategory.lift ω β)
    (g := CartesianMonoidalCategory.lift ω' β')) =≫ fst (nerve (Operation π)) B).symm

/-- The second member has the same base point. -/
theorem snd_base : pullback.snd _ _ ≫ β' = middleBase ω β ω' β' := by
  simpa using ((pullback.condition (f := CartesianMonoidalCategory.lift ω β)
    (g := CartesianMonoidalCategory.lift ω' β')) =≫ snd (nerve (Operation π)) B).symm

variable (p : E ⟶ B ⊗ NFin.{w})

/-- Pullback to the middle space from the first. -/
def fromFirst : correspondenceFamily ω β p ⟶
    correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p :=
  correspondenceFamily.pullback p (pullback.fst _ _) rfl rfl

/-- Pullback to the middle space from the second. -/
def fromSecond : correspondenceFamily ω' β' p ⟶
    correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p :=
  correspondenceFamily.pullback p (pullback.snd _ _) (snd_operation ω β ω' β')
    (snd_base ω β ω' β')

/-- Pullback from the first lies over the operators. -/
@[reassoc]
theorem fromFirst_proj : fromFirst ω β ω' β' p ≫ correspondenceFamily.proj _ _ p =
    correspondenceFamily.proj ω β p :=
  correspondenceFamily.pullback_proj _ _ _ _

/-- Pullback from the second lies over the operators. -/
@[reassoc]
theorem fromSecond_proj : fromSecond ω β ω' β' p ≫ correspondenceFamily.proj _ _ p =
    correspondenceFamily.proj ω' β' p :=
  correspondenceFamily.pullback_proj _ _ _ _

variable [SSet.Quasicategory B] {p} (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)
  (K : nerve O ⟶ correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p)
  (hK : K ≫ correspondenceFamily.proj _ _ p = 𝟙 (nerve O))
  (R : correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p ⟶
    correspondenceFamily ω' β' p)

/-- **The kernel transform**: pull back, tensor with the kernel, go back along `R`. -/
def kernelTransform : correspondenceFamily ω β p ⟶ correspondenceFamily ω' β' p :=
  fromFirst ω β ω' β' p ≫
    tensorSection (middleOperation ω β ω' β') (middleBase ω β ω' β') τ hp K hK ≫ R

/-- It lies over the operators when `R` does. -/
theorem kernelTransform_proj
    (hR : R ≫ correspondenceFamily.proj ω' β' p = correspondenceFamily.proj _ _ p) :
    kernelTransform ω β ω' β' τ hp K hK R ≫ correspondenceFamily.proj ω' β' p =
      correspondenceFamily.proj ω β p := by
  rw [kernelTransform, Category.assoc, Category.assoc, hR, tensorSection_proj, fromFirst_proj]

end LanglandsTheory.FamilyTransform
