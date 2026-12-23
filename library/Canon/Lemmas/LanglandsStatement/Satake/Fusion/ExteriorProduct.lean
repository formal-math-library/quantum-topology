import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.StableSheaves.Sheaves
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.InfinityCat.HeartSimple
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SeparatedPoints

/-!
# Exterior products of D-modules on the Grassmannian of a torus

An object `A` of the Satake category of a torus `T` spreads over a curve `X` to a D-module on the
Grassmannian `Gr_{T,X}`.  Over the pairs of different points of the curve factorisation identifies
`Gr_{T,X²}` with the product of two copies of `Gr_{T,X}`, so that two D-modules on `Gr_{T,X}` have
an exterior product there.

## Main definitions

* `LanglandsStatement.curvePrestack`: the Grassmannian `Gr_{T,X}`.
* `LanglandsStatement.IsSpreadOverCurve`: the D-module on `Gr_{T,X}` of an object.
* `LanglandsStatement.IsExteriorProduct`: the exterior product over the pairs of different points.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry SSet Limits DerivedGeometry InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh qcohProj structureSheaf)
open DerivedGeometry.StableSheaves (isStableCategory_qcoh)
open LanglandsSatake.Torus (stalks)

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

variable (M X) in
/-- The `i`-th of two copies of the Grassmannian `Gr_{T,X}` of the torus over the curve `X`, as a
prestack: a point of `X` and a torsor trivialised away from it. -/
abbrev curvePrestack (i : ULift.{u} Bool) : ClassicalPrestack k :=
  setPrestack (grassmannian X (torusScheme k M) {j : ULift.{u} Bool // id j = i})

variable (M X) in
/-- The part of `Gr_{T,X²}` over the pairs of different points of the curve, as a prestack. -/
abbrev differentPrestack : ClassicalPrestack k :=
  setPrestack (separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → ULift.{u} Bool))

/-- An isomorphism of the part of `Gr_{T,X²}` over the pairs of different points of the curve with a
product, followed by the projection to a factor. -/
def separatedPart (c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) (id : ULift.{u} Bool → _)) (i : ULift.{u} Bool) :
    (differentPrestack M X).toBasedCategory ⥤ᵇ (curvePrestack M X i).toBasedCategory :=
  setPrestackMap (c.hom ≫ { app _ := ↾fun b => b.1 i, naturality _ _ _ := rfl })

variable [CharZero k]

/-- The crystal `F` on `Gr_{T,X}` is the perverse D-module `A_X` of an object `A` of the Satake
category of the torus: it is constant along the curve, with the stalks of `A`.  So its pullback
along the section of `Gr_{T,X}` that has the point `a` of `Gr_T` at every point of the curve is the
sum of `dim A_a` copies of `O[-1]`.  Over a connected curve every object has such a crystal
(`LanglandsStatement.exists_isSpreadOverCurve`), and it is unique up to isomorphism
(`LanglandsStatement.nonempty_iso_of_isSpreadOverCurve`).

See more: zhu-intro-affine-grassmannians p.73, beilinson-drinfeld-hitchin p.207 -/
def IsSpreadOverCurve {i : ULift.{u} Bool} (A : TorusSatakeCat k M)
    (F : (QCoh (curvePrestack M X i).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ (a : TorusGrassmannianPoints k M) (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X {j : ULift.{u} Bool // id j = i}))))),
    (∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j : ULift.{u} Bool // id j = i},
      ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧ HasLoopClassAt r (coord z ⟨i, rfl⟩) a) →
    Nonempty (stableObj (isStableCategory_qcoh _) ((dmodPullback (powerSection s)).app _ F) ≅
      ⨁ fun _ : Fin (Module.finrank k ((stalks k M).obj A a)) =>
        (stableObj (isStableCategory_qcoh _) (structureSheaf _))⟦(-1 : ℤ)⟧)

/-- Over the pairs of different points of the curve the crystal `N` on `Gr_{T,X²}` is the
**exterior product** `F ⊠ G` of the crystals `F` and `G` on `Gr_{T,X}`: factorisation sends a point
of `Gr_{T,X²}` over two different points of the curve to two points of `Gr_{T,X}`, and `N` is there
the tensor product of the pullbacks of `F` and `G` along the two maps.

See more: zhu-intro-affine-grassmannians p.72, zhu-intro-affine-grassmannians p.74, beilinson-drinfeld-hitchin p.208 -/
def IsExteriorProduct (F : (QCoh (curvePrestack M X ⟨false⟩).deRham : SSet.{u + 1}) _⦋0⦌)
    (G : (QCoh (curvePrestack M X ⟨true⟩).deRham : SSet.{u + 1}) _⦋0⦌)
    (N : (QCoh (pairPrestack M X).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) (id : ULift.{u} Bool → _),
    IsFactorisation c ∧ IsTensorOf (qcohProj _)
      ![((dmodPullback (separatedPart c ⟨false⟩)).app _ F).1,
        ((dmodPullback (separatedPart c ⟨true⟩)).app _ G).1]
      ((dmodPullback (setPrestackMap (separatedι X (torusScheme k M) _))).app _ N).1

end LanglandsStatement

end
