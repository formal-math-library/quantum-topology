import Canon.Lemmas.LanglandsSatake.Torus.TwistedSquare
import Canon.Lemmas.LanglandsStatement.SatakeTorus.ReducedPoints
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# The affine Grassmannian of a torus is discrete

The rational points of `LT/L⁺T` are the cosets of loops, hence the cocharacters, and at reduced
algebras the points are, naturally in the algebra, the locally constant maps to the cocharacters.
The rational points of the twisted product are the pairs of rational points, multiplication being
addition.

## Main definitions

* `LanglandsSatake.rationalPointsEquiv`: the cosets as the rational points of `LT/L⁺T`.
* `LanglandsSatake.cocharacterRationalEquiv`: the cocharacters as those points.
* `LanglandsSatake.reducedPointsIso`: the natural bijection at reduced algebras.
* `LanglandsSatake.twistedRationalEquiv`: the rational points of the twisted product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open LanglandsStatement

namespace LanglandsSatake

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The cosets `T(k((t)))/T(k⟦t⟧)` are the rational points of the sheaf `LT/L⁺T`. -/
def rationalPointsEquiv :
    TorusGrassmannianPoints k M ≃ TorusGrassmannianAt k M (CommAlgCat.of k k) :=
  Additive.toMul.trans (Equiv.ofBijective _ (bijective_torusCosetPoint k M (CommAlgCat.of k k)))

variable {k M}

/-- The coset of a loop is its class. -/
theorem rationalPointsEquiv_ofLoop (g : LoopGroup k (AddMonoidAlgebra k M) k) :
    rationalPointsEquiv k M (Additive.ofMul (AffineGrassmannian.ofLoop k _ k g)) =
      loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g :=
  rfl

/-- The point `t^λ` is the class of the loop `t^λ`. -/
theorem rationalPointsEquiv_cocharacterPoint (lam : M →+ ℤ) :
    rationalPointsEquiv k M (cocharacterPoint k lam) =
      loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
        (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra.mapDomainBialgHom k lam)) :=
  rfl

variable (k M) in
/-- The rational points of the twisted product are the pairs of rational points of `Gr_T`. -/
def twistedRationalEquiv :
    (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k) ≃
      TorusGrassmannianPoints k M × TorusGrassmannianPoints k M :=
  (twistedSquareEquiv k M (CommAlgCat.of k k)).trans
    (Additive.ofMul.prodCongr Additive.ofMul)

/-- The pair of `[g, x L⁺T]` is that of the cosets of `g` and `x`. -/
theorem twistedRationalEquiv_point (g x : LoopGroup k (AddMonoidAlgebra k M) k) :
    twistedRationalEquiv k M
        (twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x) =
      (Additive.ofMul (AffineGrassmannian.ofLoop k _ k g),
        Additive.ofMul (AffineGrassmannian.ofLoop k _ k x)) :=
  congrArg (Equiv.prodCongr Additive.ofMul Additive.ofMul)
    (twistedSquareEquiv_point k M (CommAlgCat.of k k) g x)

/-- **On rational points the convolution map is addition.** -/
theorem convolutionMul_twistedRationalEquiv
    (z : (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k)) :
    (convolutionMul k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) z =
      rationalPointsEquiv k M
        ((twistedRationalEquiv k M z).1 + (twistedRationalEquiv k M z).2) :=
  convolutionMul_twistedSquareEquiv k M (CommAlgCat.of k k) z

/-- The projection is the first rational point. -/
theorem twistedFst_twistedRationalEquiv
    (z : (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k)) :
    (twistedFst k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) z =
      rationalPointsEquiv k M (twistedRationalEquiv k M z).1 :=
  twistedFst_twistedSquareEquiv k M (CommAlgCat.of k k) z

variable [Module.Free ℤ M] [Module.Finite ℤ M]

variable (k M) in
/-- The cocharacters are the rational points of the sheaf `LT/L⁺T`, by `λ ↦ t^λ`. -/
def cocharacterRationalEquiv : (M →+ ℤ) ≃ TorusGrassmannianAt k M (CommAlgCat.of k k) :=
  (cocharacterEquiv k M).toEquiv.trans (rationalPointsEquiv k M)

/-- The rational point of a cocharacter. -/
theorem cocharacterRationalEquiv_apply (lam : M →+ ℤ) :
    cocharacterRationalEquiv k M lam =
      loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
        (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra.mapDomainBialgHom k lam)) :=
  rfl

/-- Being given by a map is compatible with maps of reduced algebras. -/
theorem isCocharacterValued_map {R S : CommAlgCat.{u} k} [_root_.IsReduced R] [_root_.IsReduced S]
    (φ : R ⟶ S) {y : TorusGrassmannianAt k M R}
    {l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)} (h : IsCocharacterValued y l) :
    IsCocharacterValued
      ((loopQuotient k (AddMonoidAlgebra k M)).map φ y : TorusGrassmannianAt k M S)
      (l.comap ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩) := by
  refine (isCocharacterValued_iff _ _).2 ((torusQuotientEquiv_map k M φ y).trans ?_)
  rw [(isCocharacterValued_iff y l).1 h]

/-- Reduced algebras over the field. -/
abbrev reducedAlgebras (k : Type u) [Field k] : ObjectProperty (CommAlgCat.{u} k) :=
  fun R => _root_.IsReduced R

variable (k M) in
/-- The points of the discrete set of cocharacters: the locally constant maps to it, functorial in
the algebra. -/
def cocharacterFunctions : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := ULift.{u + 1} (LocallyConstant (PrimeSpectrum R) (M →+ ℤ))
  map φ := TypeCat.ofHom fun l => ULift.up
    (l.down.comap ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩)

variable (k M) in
/-- **The reduced affine Grassmannian of a torus is the discrete set of cocharacters**: at
reduced algebras the points are naturally the locally constant maps to the cocharacters. -/
def reducedPointsIso :
    (reducedAlgebras k).ι ⋙ loopQuotient k (AddMonoidAlgebra k M) ≅
      (reducedAlgebras k).ι ⋙ cocharacterFunctions k M :=
  NatIso.ofComponents
    (fun R => haveI : _root_.IsReduced R.obj := R.property
      ((torusQuotientEquiv k M R.obj).trans Equiv.ulift.{u + 1}.symm).toIso)
    fun {R S} φ => by
      have : _root_.IsReduced R.obj := R.property
      have : _root_.IsReduced S.obj := S.property
      ext y
      exact congrArg ULift.up (torusQuotientEquiv_map k M φ.hom y)

/-- A point at a reduced algebra is given exactly by its value under `reducedPointsIso`. -/
theorem isCocharacterValued_iff_reducedPointsIso (R : (reducedAlgebras k).FullSubcategory)
    (y : TorusGrassmannianAt k M R.obj) (l : LocallyConstant (PrimeSpectrum R.obj) (M →+ ℤ)) :
    IsCocharacterValued y l ↔ (reducedPointsIso k M).hom.app R y = ULift.up l := by
  have : _root_.IsReduced R.obj := R.property
  refine (isCocharacterValued_iff y l).trans ⟨fun h => congrArg ULift.up h, fun h => ?_⟩
  exact congrArg ULift.down h

end LanglandsSatake
