import Canon.Lemmas.ClassicalLanglands.Curve.FieldChange
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Equivalence
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.UnderScheme
import Canon.Lemmas.ClassicalLanglands.Picard.GroupScheme.Proper
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ScalarPairs
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.PicardCoordinates
import Canon.Lemmas.LanglandsStatement.StackLine.LinesFieldChange

/-!
# The Picard stack of a curve over the closure of its field

Let `X` be a curve over `k` and `K` an algebraically closed field over `k`.  A line bundle on `X`
over a `k`-algebra with scalars in `K` is a point of the Picard scheme of `X_K` and a line.  So the
product of the Picard stack of `X` with the spectrum of `K` is that of a scheme that is smooth over
`K` with the prestack of lines, over `k`.

## Main results

* `LanglandsStatement.exists_scalarCoordinates`: the equivalence of prestacks.
* `LanglandsStatement.exists_fieldCoordinates`: the derived stacks.
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace SatakeTheory.IsPointEquivalence

open ClassicalPrestack LanglandsTheory.BunPicard

variable {k : Type u} [CommRing k] {W X Y X' Y' : ClassicalPrestack k}
  {F₁ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {F₂ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {L₁ : X.toBasedCategory ⥤ᵇ X'.toBasedCategory} {L₂ : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}

/-- An equivalence is full and faithful. -/
theorem full_and_faithful (h : IsPointEquivalence F₁) :
    F₁.toFunctor.Full ∧ F₁.toFunctor.Faithful :=
  ⟨⟨(h.1 _ _).2⟩, ⟨fun {_ _} _ _ e => (h.1 _ _).1 e⟩⟩

/-- The components of an equivalence to a product may be followed by equivalences. -/
theorem prodLift_comp (h : IsPointEquivalence (prodLift F₁ F₂)) (h₁ : IsPointEquivalence L₁)
    (h₂ : IsPointEquivalence L₂) : IsPointEquivalence (prodLift (F₁.comp L₁) (F₂.comp L₂)) := by
  obtain ⟨_, _⟩ := h.full_and_faithful
  obtain ⟨_, _⟩ := h₁.full_and_faithful
  obtain ⟨_, _⟩ := h₂.full_and_faithful
  have := prodLift_comp_full F₁ F₂ L₁ L₂
  have := prodLift_comp_faithful F₁ F₂ L₁ L₂
  exact .of_full_faithful (h.2.prodLift_comp h₁.2 h₂.2)

variable (X) in
/-- The identity is an equivalence. -/
private theorem id : IsPointEquivalence (BasedFunctor.id X.toBasedCategory) :=
  ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩

/-- The same for a morphism followed by a pair. -/
theorem comp_prodLift_comp {V : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (h : IsPointEquivalence (A.comp (prodLift F₁ F₂))) (h₁ : IsPointEquivalence L₁)
    (h₂ : IsPointEquivalence L₂) :
    IsPointEquivalence (prodLift ((A.comp F₁).comp L₁) ((A.comp F₂).comp L₂)) :=
  prodLift_comp (F₁ := A.comp F₁) (F₂ := A.comp F₂) h h₁ h₂

end SatakeTheory.IsPointEquivalence

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack SatakeTheory.Tori LanglandsSpectral.RK1
open LanglandsStatement.RankOne
open SatakeTheory (IsPointEquivalence)

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **Line bundles on a curve** over an algebraically closed field are the pairs of a point of a
smooth group scheme and a line. -/
theorem exists_isPointEquivalence_lines (X : Over (Spec (CommRingCat.of K)))
    [IsSmoothProjectiveCurve X.hom] :
    ∃ (W : Over (Spec (CommRingCat.of K))) (_ : GrpObj W) (_ : AlgebraicGeometry.Smooth W.hom)
      (F₁ : (picardPrestack X).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory)
      (F₂ : (picardPrestack X).toBasedCategory ⥤ᵇ (linePrestack K).toBasedCategory),
      IsPointEquivalence (prodLift F₁ F₂) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨x⟩ := ComplementaryLemmas.Picard.nonempty_unit_hom (X := X)
  obtain ⟨W, hW, hs, ⟨ρ⟩⟩ := C.exists_smooth_groupScheme x
  obtain ⟨α, hα⟩ := picardStack_isEquivalentTo_discreteProd x (surjective_app_snd_left x) ρ
  let A := ofPseudofunctorMap (hF := isGroupoid_picardPoints X)
    (hG := isGroupoid_schemeTimesGmPoints W)
    (Pseudofunctor.StrongTrans.compLeft (algSpec (CommRingCat.of K)).rightOp.toPseudofunctor α)
  obtain ⟨_, _, hD⟩ := fullyFaithful_comp_timesGmPair (hF := isGroupoid_picardPoints X)
    (Pseudofunctor.StrongTrans.compLeft (algSpec (CommRingCat.of K)).rightOp.toPseudofunctor α)
      fun R => hα _
  have h : IsPointEquivalence (A.comp (timesGmPair W)) := .of_full_faithful hD
  exact ⟨W, hW, hs, _, _, IsPointEquivalence.comp_prodLift_comp (F₁ := timesGmProj W)
    (F₂ := timesGmLine W) h (.id _) (.of_full_faithful (reachesPoints_toLines_gmLine K))⟩

variable {k : Type u} [Field k] [Algebra k K] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

instance : IsSmoothProjectiveCurve (fieldChange K X).hom :=
  inferInstanceAs (IsSmoothProjectiveCurve ((Over.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj X).hom)

/-- **Line bundles on a curve over algebras with scalars in an algebraically closed field** `K` are
the pairs of a point of a scheme that is smooth over `K` and a line. -/
theorem exists_scalarCoordinates :
    ∃ (W : Over (Spec (CommRingCat.of k))) (ψ : W ⟶ Picard.specOver k K)
      (_ : AlgebraicGeometry.IsSeparated W.hom) (_ : AlgebraicGeometry.Smooth ψ.left)
      (Φ : ((picardPrestack X).prod (schemePrestack (Picard.specOver k K))).toBasedCategory ⥤ᵇ
        ((schemePrestack W).prod (linePrestack k)).toBasedCategory), IsPointEquivalence Φ := by
  obtain ⟨V, _, hs, F₁, F₂, hF⟩ := exists_isPointEquivalence_lines (fieldChange K X)
  have h := (isPointEquivalence_underFieldMap (k := k)
    (isPointEquivalence_picardFieldChange (K := K) X)).comp (isPointEquivalence_scalarPairs K _)
  have hF' := isPointEquivalence_underFieldMap (k := k) (hF.prodLift_comp (.id _)
    (isPointEquivalence_linesRestrictField (k := k) (K := K)))
  have hS := IsPointEquivalence.comp_prodLift_comp
    (hF'.comp (isPointEquivalence_underFieldProd _ _)) (isPointEquivalence_underSchemePoints k V)
      (.id _)
  obtain ⟨Φ, hΦ, -⟩ := h.exists_extension hS
  have := isSeparated_of_grpObj V
  exact ⟨underScheme k V, Over.homMk V.hom rfl,
    inferInstanceAs (IsSeparated (V.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))), hs, Φ,
      hΦ⟩

attribute [local instance] DivisionRing.toRatAlgebra

variable [CharZero k] {Z : Prestack k} {j : (linePrestack k).toPrestack ⟶ Z}

/-- **The derived stack of line bundles with scalars in an algebraically closed field** `K` is the
product of the derived stacks of a scheme that is smooth over `K` and of the prestack of lines. -/
theorem exists_fieldCoordinates (hj : IsUniversalMapTo IsDerivedStack j.hom) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (ψ : W ⟶ Picard.specOver k K)
      (_ : AlgebraicGeometry.IsSeparated W.hom) (_ : AlgebraicGeometry.Smooth ψ.left)
      (F : Prestack k) (η : (schemeOrdinaryPoints k).obj W ⟶ F.obj)
      (κ : ((picardPrestack X).prod (schemePrestack (Picard.specOver k K))).toPrestack ⟶
        Prestack.prod F Z),
      IsUniversalMapTo IsDerivedStack η ∧ IsUniversalMapTo IsDerivedStack κ.hom ∧
        KeepsPoints κ := by
  obtain ⟨W, ψ, hW, hψ, Φ, hΦ⟩ := exists_scalarCoordinates (K := K) X
  obtain ⟨F, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (schemePrestack W).toPrestack.obj
  let β : (schemePrestack W).toPrestack ⟶ (⟨F, hη.1⟩ : Prestack k) := ObjectProperty.homMk η
  obtain ⟨_, _⟩ := hΦ.full_and_faithful
  exact ⟨W, ψ, hW, hψ, _, (schemePrestack W).toPrestackUnit ≫ β.hom, _,
    isUniversalMapTo_toPrestackUnit_comp_iff.2 hη,
    isUniversalMapTo_toPrestackMap_comp Φ hΦ.2 (isUniversalMapTo_prodLift (β := β) hη hj),
    KeepsPoints.toPrestackMap_comp ((keepsPoints_schemePrestack (β := β) hη).prodLift
      (isEquivalence_toClassicalPoints_lines hj)) Φ hΦ.2⟩

end LanglandsStatement

end
