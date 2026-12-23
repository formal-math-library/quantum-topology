import Canon.Lemmas.ComplementaryLemmas.Picard.ConnectedBase
import Canon.Lemmas.ClassicalLanglands.NaturalFunctions
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.EtaleAtlas
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.PairFunctors
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.SchemePairs
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.PicardChart

/-!
# Functions on pairs of line bundles are constant

Line bundles of a given degree on a curve over an algebraically closed field are points of a proper,
smooth and connected scheme together with a line bundle on the base.  So functions on pairs of line
bundles of given degrees are constants.

## Main results

* `ClassicalLanglands.exists_connected_representableBy`: the scheme of line bundles of degree `d`.
* `ClassicalLanglands.hasConstantFunctions_degreePieces`: functions on pairs.

See more: Kleiman, *The Picard scheme*, Section 9.5.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

open LanglandsSpectral.RankOne (UnitPoint)

variable {k : Type u} [CommRing k] {A A' B V J J' Y : ClassicalPrestack k}

/-- Functions on `Y × B` are constants if they are so on `Y` and a point reaches `B` étale
locally. -/
theorem HasConstantFunctions.prod_of_unitPoint
    {G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hY : Y.HasConstantFunctions) (e : UnitPoint G₀) : (Y.prod B).HasConstantFunctions :=
  hY.of_reach (LanglandsSpectral.RK1.prodAtlas Y G₀) fun x => by
    obtain ⟨x', m, φ, -, hm⟩ := e.exists_reach_prodAtlas x
    exact ⟨x', m, _, φ, hm.injective⟩

/-- A fully faithful morphism that reaches every point has an inverse. -/
theorem exists_comp_hom_id {F : A.toBasedCategory ⥤ᵇ A'.toBasedCategory}
    (hF : F.toFunctor.Full ∧ F.toFunctor.Faithful ∧ LanglandsTheory.BunPicard.ReachesPoints F) :
    ∃ q : A'.toBasedCategory ⥤ᵇ A.toBasedCategory, Nonempty (F.comp q ⟶ BasedFunctor.id _) := by
  obtain ⟨q, hq⟩ := SatakeTheory.Tori.exists_chart hF (BasedFunctor.id _)
  exact ⟨q, hq (BasedFunctor.id _) (BasedFunctor.id _) rfl⟩

/-- A change of the first factor. -/
theorem HasConstantFunctions.prod_left {q : A.toBasedCategory ⥤ᵇ A'.toBasedCategory}
    {g : A'.toBasedCategory ⥤ᵇ A.toBasedCategory} (h : (A.prod B).HasConstantFunctions)
    (hg : Nonempty (g.comp q ⟶ BasedFunctor.id _)) : (A'.prod B).HasConstantFunctions := by
  let p := fiberProductFst A'.toFinal B.toFinal
  have i : Nonempty (p.comp (g.comp q) ⟶ p) := hg.map fun t => BasedCategory.whiskerLeft p t
  exact h.of_comp (F := prodLift ((fiberProductFst _ _).comp q) (fiberProductSnd _ _))
    (G := prodLift (p.comp g) (fiberProductSnd _ _)) (nonempty_hom_prod i ⟨𝟙 _⟩)

/-- A change of both factors, by charts. -/
theorem HasConstantFunctions.of_charts {q₁ : V.toBasedCategory ⥤ᵇ J.toBasedCategory}
    {q₂ : V.toBasedCategory ⥤ᵇ J'.toBasedCategory}
    {ρ : (J.prod J').toBasedCategory ⥤ᵇ V.toBasedCategory}
    {q : (J.prod B).toBasedCategory ⥤ᵇ A.toBasedCategory}
    {g : A.toBasedCategory ⥤ᵇ (J.prod B).toBasedCategory}
    {q' : (J'.prod B).toBasedCategory ⥤ᵇ A'.toBasedCategory}
    {g' : A'.toBasedCategory ⥤ᵇ (J'.prod B).toBasedCategory}
    (h : ((V.prod B).prod B).HasConstantFunctions)
    (h₁ : Nonempty (ρ.comp q₁ ⟶ fiberProductFst J.toFinal J'.toFinal))
    (h₂ : Nonempty (ρ.comp q₂ ⟶ fiberProductSnd J.toFinal J'.toFinal))
    (hg : Nonempty (g.comp q ⟶ BasedFunctor.id _))
    (hg' : Nonempty (g'.comp q' ⟶ BasedFunctor.id _)) : (A.prod A').HasConstantFunctions := by
  obtain ⟨F, ⟨α⟩⟩ := exists_lift_chartPairs h₁ h₂ hg'
  obtain ⟨β⟩ : Nonempty (SatakeTheory.MainEquivalence.prodSecondMap (J.prod B) (BasedFunctor.id _) ⟶
    BasedFunctor.id ((J.prod B).prod A').toBasedCategory) := nonempty_hom_prod ⟨𝟙 _⟩ ⟨𝟙 _⟩
  exact (h.of_comp ⟨α ≫ β⟩).prod_left hg

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

open LanglandsSpectral.RankOne LanglandsStatement.RankOne SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A smooth, proper and connected scheme represents the line bundles of degree `d`. -/
theorem exists_connected_representableBy (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (d : ℤ) :
    ∃ J : Over (Spec (CommRingCat.of k)), Nonempty ((picardDegreeFunctor x d).RepresentableBy J) ∧
      IsProper J.hom ∧ Smooth J.hom ∧ ConnectedSpace J.left := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨J, r, j, -, -, -, hsm⟩ := C.exists_picardScheme x (d := 0)
  let := jacobianGrpObj C x r
  obtain ⟨f, hf⟩ := C.exists_pointMap x r
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (Picard.TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  have h := C.isProper_and_connectedSpace x f r
    (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf
  exact ⟨J, ⟨r.ofIso (C.nonempty_picardDegreeFunctor_iso x 0 d).some⟩, h.1, this, h.2⟩

variable (X) in
/-- **Functions on pairs of line bundles of given degrees are constants.** -/
theorem hasConstantFunctions_degreePieces (d e : ℤ) :
    ((degreePiece X d).prod (degreePiece X e)).HasConstantFunctions := by
  obtain ⟨x⟩ := ComplementaryLemmas.Picard.nonempty_unit_hom (X := X)
  obtain ⟨J, ⟨r⟩, _, _, _⟩ := exists_connected_representableBy x d
  obtain ⟨J', ⟨r'⟩, _, _, _⟩ := exists_connected_representableBy x e
  obtain ⟨q, hq⟩ := exists_comp_hom_id
    (fullyFaithful_degreeCoordinates x (surjective_app_snd_left x) r)
  obtain ⟨q', hq'⟩ := exists_comp_hom_id
    (fullyFaithful_degreeCoordinates x (surjective_app_snd_left x) r')
  exact ((hasConstantFunctions_schemePrestack_tensor.prod_of_unitPoint
    (unitPointGm (CommRingCat.of k))).prod_of_unitPoint (unitPointGm (CommRingCat.of k))).of_charts
      (nonempty_schemePair_fst J J') (nonempty_schemePair_snd J J') hq hq'

end ClassicalLanglands

end
