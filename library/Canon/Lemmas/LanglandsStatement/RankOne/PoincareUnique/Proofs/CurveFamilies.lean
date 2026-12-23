import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.UniversalExtension
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.CurveOperations

/-!
# Natural homomorphisms on families of line bundles on a curve

A homomorphism from the line classes of `X × V` to those of `V × S`, natural in `V` and trivial on
the diagonal of the curve `X`, is trivial on all families that have a degree and are trivial at a
rational point, as they are inverse images of the universal bundle of the Jacobian up to that point.

See more: Milne, *Jacobian varieties*, Section 6.

## Main results

* `LanglandsSpectral.RankOne.apply_eq_one_of_isDegreeClass`: families trivial at a point.
* `LanglandsSpectral.RankOne.apply_along_snd_eq_one`: the point as a family of constant bundles.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands DerivedGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Autoduality (graphIdealClass along_graphIdealClass pointIdealClass
  IsDegreeClass degreeShift)
open AlgebraicGeometry.Scheme.LineClass (along along_along along_one along_mul)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsReduced S.left] [LocallyOfFiniteType S.hom]
  {w : ∀ V : (qcsSchemes k).FullSubcategory,
    (X ⊗ V.obj).left.LineClass →* (V.obj ⊗ S).left.LineClass}
  (hw : ∀ (V V' : (qcsSchemes k).FullSubcategory) (f : V' ⟶ V)
    (a : (X ⊗ V.obj).left.LineClass), w V' (along (X ◁ f.hom) a) = along (f.hom ▷ S) (w V a))
  {hX : qcsSchemes k X} (hΔ : w ⟨X, hX⟩ (graphIdealClass (𝟙 X)) = 1)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

include hw hΔ

/-- The point as a family of constant bundles has trivial image. -/
theorem apply_along_snd_eq_one : w ⟨X, hX⟩ (along (snd X X) (pointIdealClass x)) = 1 := by
  obtain ⟨C, J, r, hJ, -, -, D, _, -, Pd, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨hQ, -, -, -, -, -, -, -, -, φ, U, -, hU, hφ⟩, -⟩ :=
      LanglandsSpectral.exists_universalExtension_curve X x
  exact apply_snd_pointIdealClass_eq_one hw hΔ C r hQ φ hU hφ ⟨inferInstance, inferInstance⟩

/-- **Families with a degree that are trivial at the point have trivial image.** -/
theorem apply_eq_one_of_isDegreeClass (V : (qcsSchemes k).FullSubcategory)
    {a : (X ⊗ V.obj).left.LineClass} {d : ℤ} (ha : IsDegreeClass a d)
    (hx : along (sectionAlong x V.obj) a = 1) : w V a = 1 := by
  obtain ⟨C, J, r, hJ, -, -, D, _, -, Pd, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨hQ, -, -, -, -, -, -, -, -, φ, U, -, hU, hφ⟩, -⟩ :=
      LanglandsSpectral.exists_universalExtension_curve X x
  have hJ' : qcsSchemes k J := ⟨inferInstance, inferInstance⟩
  have hu := apply_universal_eq_one hw hΔ C r hQ φ hU hφ hJ'
  have hs : along (sectionAlong x V.obj) (graphIdealClass (toUnit V.obj ≫ x)) = 1 := by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have e : graphIdealClass (toUnit V.obj ≫ x) = along (X ◁ toUnit V.obj) (graphIdealClass x) :=
      (along_graphIdealClass _ _).symm
    have e' : sectionAlong x V.obj ≫ X ◁ toUnit V.obj = toUnit V.obj ≫ sectionAlong x _ :=
      Over.OverMorphism.ext (sectionAlong_naturality x _)
    rw [e, along_along, e', ← along_along, Scheme.LineClass.eq_one_of_subsingleton
      (along (sectionAlong x _) _), along_one]
  have hs' : along (sectionAlong x V.obj) (graphIdealClass (toUnit V.obj ≫ x) ^ d) = 1 :=
    (map_zpow (LineClass.pullback _) _ d).trans ((congrArg (· ^ d) hs).trans (one_zpow d))
  obtain ⟨L, hL, e⟩ := Scheme.LineClass.mk_surjective (degreeShift x d a)
  obtain ⟨h, hh, -⟩ := UniversalClass.existsUnique_along_eq r hU (surjective_app_snd_left x) hL
    (by rw [e, along_mul, hx, _root_.one_mul, hs'])
    ((ha.degreeShift x).hasFibreDegree e)
  have h₁ : w V (degreeShift x d a) = 1 := by
    rw [← e, ← hh]
    have := hw ⟨J, hJ'⟩ V (ObjectProperty.homMk h) (LineClass.mk U.bundle.1 U.bundle.2)
    rwa [hu, along_one] at this
  rwa [degreeShift, map_mul, map_zpow, apply_graphIdealClass_eq_one hw hΔ V, one_zpow,
    _root_.mul_one] at h₁

end LanglandsSpectral.RankOne

end
