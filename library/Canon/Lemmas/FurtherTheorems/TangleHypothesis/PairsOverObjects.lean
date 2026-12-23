import Canon.HigherCat.Pointed
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.FurtherTheorems.TangleHypothesis.Pairs

/-!
# Pairs over the objects of the target

In the space of pairs `(1, η)` the object `1` of the target `C` is a coherent map out of the
families of intervals.  When `C` has Kan levels this space is equivalent to the one in which `1` is
an object of `C` itself.

## Main definitions

* `FurtherTheorems.TangleHypothesis.constants A C`: the constant coherent maps, for the objects of `C`.
* `FurtherTheorems.TangleHypothesis.objectPairs m k C`: the pairs with an object of `C`.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_toPairSpace`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherTangle

universe u

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-- The map to the diagram that the object shape corepresents, a point. -/
def toPoint (A : NUpleSimplicialSpace.{u} n) :
    A ⟶ corepresented.{u} (op (zeroIndex n)) ⋙ discrete where
  app K := SSet.const (ULift.up (toZero K.unop).op)
  naturality K K' f := by
    ext L x
    exact congrArg (fun t => ULift.up (Quiver.Hom.op t)) (funext fun i => Subsingleton.elim _ _)

/-- The constant coherent maps from `A` to `C`, for the objects of `C`. -/
def constants (A C : NUpleSimplicialSpace.{u} n) : C.core ⟶ coherentNat A C :=
  (cobar.unit C).app (op (zeroIndex n)) ≫ coherentNat.precomp (toPoint A) C

/-- At an object `x` it is the constant map at `x`. -/
theorem constants_app_obj (A : NUpleSimplicialSpace.{u} n) {C : NUpleSimplicialSpace.{u} n}
    (x : C.Obj) : (constants A C).app (op ⦋0⦌) x = coherentNat.ofNatTrans (A.constAt x) := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun ⟨a, t, κ⟩ => ?_)
  have e : (toZero σ.left.unop).op ≫ σ.hom = (toZero σ.right.unop).op :=
    Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
  change (C.map ((toZero σ.left.unop).op ≫ σ.hom)).app L ((SSet.yonedaEquiv.symm x).app L κ) = _
  rw [e, SSet.yonedaEquiv_symm_zero]
  exact congrArg (fun f => f.app L κ)
    (SSet.const_comp (X := Δ[0]) x (C.map (toZero σ.right.unop).op))

/-- Constant maps restrict to constant maps. -/
theorem constants_precomp {A A' : NUpleSimplicialSpace.{u} n} (f : A' ⟶ A)
    (C : NUpleSimplicialSpace.{u} n) : constants A C ≫ coherentNat.precomp f C = constants A' C :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (coherentNat.precomp_comp _ _ _).symm)

/-- For Kan levels the constant maps out of a diagram with contractible levels are all coherent
maps, up to a weak homotopy equivalence. -/
theorem isWeakEquivalence_constants {A C : NUpleSimplicialSpace.{u} n}
    (hA : ∀ K, IsWeakEquivalence (toUnit (A.obj K))) (hC : ∀ K, SSet.KanComplex (C.obj K)) :
    IsWeakEquivalence (constants A C) := by
  refine (cobar.isWeakEquivalence_unit_app C _).comp
    (HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun K => ?_) hC)
  let P : SSet.{u} := (corepresented.{u} (op (zeroIndex n)) ⋙ discrete).obj K
  have : IsIso (toUnit P) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun q => (isIso_iff_bijective _).2 ⟨?_, fun x =>
      ⟨ULift.up (toZero K.unop).op, rfl⟩⟩
    rintro ⟨f⟩ ⟨g⟩ -
    exact congrArg ULift.up (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  exact (isWeakEquivalence_of_isIso (toUnit P)).of_comp_right
    ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr (hA K))

variable (m k : ℕ)

/-- The pairs of an object `x` of `C`, an `m`-morphism `η` and a path from the boundary of `η` to
the constant boundary at `x`. -/
noncomputable abbrev objectPairs (C : NUpleSimplicialSpace.{0} (m + k)) : SSet.{0} :=
  hoPullback (coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C)
    (constants (representableBoundary (cellIndex (m + k) m)) C)

/-- Such a pair, with the object as a constant map from the families of intervals. -/
noncomputable def objectPairs.toPairSpace (C : NUpleSimplicialSpace.{0} (m + k)) :
    objectPairs m k C ⟶ pairSpace m k C :=
  hoPullback.map (𝟙 _) (constants (IntN (m + k)) C) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (constants_precomp (boundaryIntervals m k) C).symm)

/-- For Kan levels these are all pairs, up to a weak homotopy equivalence. -/
theorem isWeakEquivalence_toPairSpace {C : NUpleSimplicialSpace.{0} (m + k)}
    (hC : ∀ K, SSet.KanComplex (C.obj K)) : IsWeakEquivalence (objectPairs.toPairSpace m k C) := by
  have hN (A : NUpleSimplicialSpace.{0} (m + k)) : SSet.KanComplex (coherentNat A C) :=
    coherentNat.kanComplex_of_kanComplex hC
  have : SSet.KanComplex C.core := hC _
  have := hN (representable (cellIndex (m + k) m))
  have := hN (representableBoundary (cellIndex (m + k) m))
  have := hN (IntN (m + k))
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_constants (IntN.isWeakEquivalence_toUnit _) hC) (isWeakEquivalence_id _) _ _

end FurtherTheorems.TangleHypothesis
