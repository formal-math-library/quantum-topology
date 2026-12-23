import Canon.LanglandsSatake.Torus.TwistedPoints
import Canon.Lemmas.LanglandsSatake.Torus.DiscretePoints

/-!
# The reduced convolution Grassmannian of a torus is discrete

At reduced algebras the points of the convolution Grassmannian `LT ×^{L⁺T} Gr_T` of a split torus
are, naturally in the algebra, the locally constant maps to the set of its rational points.

## Main definitions and results

* `LanglandsSatake.discretePointsFunctor`: the points of a discrete set.
* `LanglandsSatake.exists_reducedTwistedPointsIso`: the natural bijection at reduced algebras.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake.Torus

namespace LanglandsSatake

/-- The points of a discrete set: the locally constant maps to it, functorial in the algebra. -/
def discretePointsFunctor (k : Type u) [Field k] (S : Type u) :
    CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := ULift.{u + 1} (LocallyConstant (PrimeSpectrum R) S)
  map φ := TypeCat.ofHom fun l => ULift.up
    (l.down.comap ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩)

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The rational points of the twisted product are the pairs of rational points of `Gr_T`. -/
def twistedPointsEquiv :
    TwistedPoints k M ≃ TorusGrassmannianPoints k M × TorusGrassmannianPoints k M where
  toFun q := (q.basePoint, q.fibrePoint)
  invFun p := TwistedPoints.ofPair p.1 p.2
  left_inv _ := TwistedPoints.ext (TwistedPoints.basePoint_ofPair _ _)
    (TwistedPoints.fibrePoint_ofPair _ _)
  right_inv _ := Prod.ext (TwistedPoints.basePoint_ofPair _ _) (TwistedPoints.fibrePoint_ofPair _ _)

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The degrees of a coset of loops are natural in the algebra. -/
theorem torusCosetEquiv_map {R S : CommAlgCat.{u} k} [_root_.IsReduced R] [_root_.IsReduced S]
    (φ : R ⟶ S) (c : AffineGrassmannian k (AddMonoidAlgebra k M) R) :
    torusCosetEquiv k M S ((loopCosetFunctor k (AddMonoidAlgebra k M)).map φ c) =
      (torusCosetEquiv k M R c).comap
        ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩ := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    refine LocallyConstant.ext fun q => AddMonoidHom.ext fun x => ?_
    exact torusLoopDegree_map k M φ.hom g x q

/-- Cosets of loops over a reduced algebra as locally constant maps to the rational points. -/
def cosetFunctionEquiv (R : CommAlgCat.{u} k) [_root_.IsReduced R] :
    AffineGrassmannian k (AddMonoidAlgebra k M) R ≃
      LocallyConstant (PrimeSpectrum R) (TorusGrassmannianPoints k M) :=
  (torusCosetEquiv k M R).trans (LocallyConstant.congrRight (cocharacterEquiv k M).toEquiv)

/-- Their values are the rational points of the cocharacters. -/
theorem cosetFunctionEquiv_apply (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) R) :
    cosetFunctionEquiv k M R c = (torusCosetEquiv k M R c).map (cocharacterEquiv k M) :=
  rfl

/-- These maps are natural in the algebra. -/
theorem cosetFunctionEquiv_map {R S : CommAlgCat.{u} k} [_root_.IsReduced R] [_root_.IsReduced S]
    (φ : R ⟶ S) (c : AffineGrassmannian k (AddMonoidAlgebra k M) R) :
    cosetFunctionEquiv k M S ((loopCosetFunctor k (AddMonoidAlgebra k M)).map φ c) =
      (cosetFunctionEquiv k M R c).comap
        ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩ := by
  refine (cosetFunctionEquiv_apply k M S _).trans ?_
  rw [cosetFunctionEquiv_apply]
  refine (congrArg _ (torusCosetEquiv_map k M φ c)).trans ?_
  rfl

/-- The map of a rational coset is constant, with value the coset. -/
theorem cosetFunctionEquiv_field (g : Loop k M) :
    cosetFunctionEquiv k M (CommAlgCat.of k k) (AffineGrassmannian.ofLoop k _ k g) =
      LocallyConstant.const _ (loopClass g) := by
  obtain ⟨l, hl⟩ := (cocharacterEquiv k M).surjective (loopClass g)
  refine LocallyConstant.ext fun p => ?_
  have h := torusCosetEquiv_cocharacterPoint k l p
  rw [← cocharacterEquiv_apply, hl] at h
  exact (congrArg (cocharacterEquiv k M) h).trans hl

/-- The points of the twisted product at a reduced algebra as locally constant maps to its rational
points. -/
def twistedFunctionEquiv (R : CommAlgCat.{u} k) [_root_.IsReduced R] :
    (twistedSquare k (AddMonoidAlgebra k M)).obj R ≃
      LocallyConstant (PrimeSpectrum R) (TwistedPoints k M) :=
  (twistedSquareEquiv k M R).trans <|
    ((cosetFunctionEquiv k M R).prodCongr (cosetFunctionEquiv k M R)).trans
      { toFun l := ⟨fun p => (twistedPointsEquiv k M).symm (l.1 p, l.2 p),
          (l.1.isLocallyConstant.prodMk l.2.isLocallyConstant).comp _⟩
        invFun l := (l.map TwistedPoints.basePoint, l.map TwistedPoints.fibrePoint)
        left_inv l := by
          refine Prod.ext (LocallyConstant.ext fun p => ?_) (LocallyConstant.ext fun p => ?_)
          · exact TwistedPoints.basePoint_ofPair _ _
          · exact TwistedPoints.fibrePoint_ofPair _ _
        right_inv l := LocallyConstant.ext fun p => (twistedPointsEquiv k M).symm_apply_apply _ }

/-- The value at a prime ideal is the pair of the values of the two cosets. -/
theorem twistedFunctionEquiv_apply (R : CommAlgCat.{u} k) [_root_.IsReduced R]
    (z : (twistedSquare k (AddMonoidAlgebra k M)).obj R) (p : PrimeSpectrum R) :
    twistedFunctionEquiv k M R z p = TwistedPoints.ofPair
      (cosetFunctionEquiv k M R (twistedSquareEquiv k M R z).1 p)
      (cosetFunctionEquiv k M R (twistedSquareEquiv k M R z).2 p) :=
  rfl

/-- These maps are natural in the algebra. -/
theorem twistedFunctionEquiv_map {R S : CommAlgCat.{u} k} [_root_.IsReduced R]
    [_root_.IsReduced S] (φ : R ⟶ S) (z : (twistedSquare k (AddMonoidAlgebra k M)).obj R) :
    twistedFunctionEquiv k M S ((twistedSquare k (AddMonoidAlgebra k M)).map φ z) =
      (twistedFunctionEquiv k M R z).comap
        ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩ := by
  refine LocallyConstant.ext fun p => (twistedFunctionEquiv_apply k M S _ p).trans ?_
  rw [twistedSquareEquiv_map k M φ z]
  exact congrArg₂ TwistedPoints.ofPair
    (LocallyConstant.congr_fun (cosetFunctionEquiv_map k M φ (twistedSquareEquiv k M R z).1) p)
    (LocallyConstant.congr_fun (cosetFunctionEquiv_map k M φ (twistedSquareEquiv k M R z).2) p)

/-- **The reduced convolution Grassmannian of a torus is discrete**: at reduced algebras its points
are naturally the locally constant maps to its rational points, and the class of two loops over the
field gives the constant map. -/
theorem exists_reducedTwistedPointsIso :
    ∃ i : (reducedAlgebras k).ι ⋙ twistedSquare k (AddMonoidAlgebra k M) ≅
        (reducedAlgebras k).ι ⋙ discretePointsFunctor k (TwistedPoints k M),
      ∀ (R : (reducedAlgebras k).FullSubcategory) (g x : Loop k M),
        i.hom.app R ((twistedSquare k (AddMonoidAlgebra k M)).map
            (CommAlgCat.ofHom (Algebra.ofId k R.obj))
            (twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x)) =
          ULift.up (LocallyConstant.const _ (TwistedPoints.mk g (loopClass x))) := by
  refine ⟨NatIso.ofComponents
    (fun R => haveI : _root_.IsReduced R.obj := R.property
      ((twistedFunctionEquiv k M R.obj).trans Equiv.ulift.{u + 1}.symm).toIso)
    fun {R S} φ => ?_, fun R g x => ?_⟩
  · have : _root_.IsReduced R.obj := R.property
    have : _root_.IsReduced S.obj := S.property
    ext y
    exact congrArg ULift.up (twistedFunctionEquiv_map k M φ.hom y)
  · have : _root_.IsReduced R.obj := R.property
    refine congrArg ULift.up ((twistedFunctionEquiv_map k M _ _).trans ?_)
    refine LocallyConstant.ext fun p =>
      (twistedFunctionEquiv_apply k M (CommAlgCat.of k k) _ _).trans ?_
    rw [twistedSquareEquiv_point, cosetFunctionEquiv_field, cosetFunctionEquiv_field]
    rfl

end LanglandsSatake

end
