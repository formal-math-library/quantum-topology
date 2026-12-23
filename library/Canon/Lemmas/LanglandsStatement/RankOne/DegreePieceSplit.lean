import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.LanglandsStatement.RankOne.PicardCoproduct

/-!
# The parts of the Picard stack of one degree on algebras

If `W` represents the degree `d` part of the rigidified Picard functor, then D-modules on the
part of degree `d` of the Picard stack are those on `W × B𝔾ₘ`.  For a curve all parts are
represented by the Jacobian.

## Main definitions

* `LanglandsStatement.RankOne.schemeTimesGm W`, the prestack `W × B𝔾ₘ`.
* `LanglandsStatement.RankOne.degreePieceSplit`.

## Main results

* `LanglandsStatement.RankOne.isEquivalence_dmodPullback_degreePieceSplit`,
  `LanglandsStatement.RankOne.exists_isEquivalence_dmodPullback_jacobian`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace LanglandsStatement.RankOne

section

variable {k : CommRingCat.{u}}

/-- The groupoids of pairs of an `R`-point of `W` and a line bundle on `Spec R`. -/
def schemeTimesGmPoints (W : Over (Spec k)) :
    LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  (algSpec k).rightOp.toPseudofunctor.comp
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm (Spec k)))

/-- The values are groupoids. -/
theorem isGroupoid_schemeTimesGmPoints (W : Over (Spec k))
    (R : LocallyDiscrete (CommAlgCat.{u} k)) : IsGroupoid ((schemeTimesGmPoints W).obj R) :=
  inferInstanceAs (IsGroupoid (Discrete _ × Core _))

/-- The product of a scheme and the classifying stack of `𝔾ₘ`, as a prestack on algebras. -/
def schemeTimesGm (W : Over (Spec k)) : ClassicalPrestack k :=
  ClassicalPrestack.ofPseudofunctor (schemeTimesGmPoints W) (isGroupoid_schemeTimesGmPoints W)

variable {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X)
  (hS : ∀ (S : Over (Spec k)) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))
  {d : ℤ} {W : Over (Spec k)} (r : (picardDegreeFunctor x d).RepresentableBy W)

/-- The splitting of the part of degree `d`. -/
def degreePieceSplit :
    (degreePiece X d).toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap
    (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
      (degreeSplitTrans x hS r))

/-- **D-modules on the part of degree `d` are those on `W × B𝔾ₘ`.** -/
theorem isEquivalence_dmodPullback_degreePieceSplit [Algebra ℚ k] :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (degreePieceSplit x hS r)) :=
  ClassicalPrestack.isEquivalence_dmodPullback_ofPseudofunctorMap _ fun _ _ =>
    isEquivalence_degreeSplitTrans_app x hS r _

end

/-- On a curve D-modules on every part of fixed degree are those on `J × B𝔾ₘ`, for a scheme `J`
representing the degree zero part of the rigidified Picard functor. -/
theorem exists_isEquivalence_dmodPullback_jacobian (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {J : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x 0).RepresentableBy J) (d : ℤ) :
    ∃ G : (degreePiece X d).toBasedCategory ⥤ᵇ (schemeTimesGm J).toBasedCategory,
      InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback G) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨e⟩ := C.nonempty_picardDegreeFunctor_iso x 0 d
  exact ⟨_, isEquivalence_dmodPullback_degreePieceSplit x (surjective_app_snd_left x)
    (r.ofIso e)⟩

end LanglandsStatement.RankOne

end
