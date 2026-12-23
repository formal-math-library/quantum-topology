import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.CoCartesianSectionsDescent
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FirstVertexLocality
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets

/-!
# The product with the Ran space as homotopy colimit of the products with the powers

For any prestack `S`, the dg points of the `S × (X^I)_dR` map to those of `S × Ran X` with
unique lifts from the first vertex, and those over a point form a category with the finite
subset indexed by itself as initial object.  So left fibrations are local along the mapping
simplex of this diagram.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2.

## Main definitions and results

* `LanglandsSpectral.dgTupleDiagram`, `LanglandsSpectral.tuplesToRan`: the diagram and its cocone.
* `LanglandsSpectral.isHomotopyEquivalence_restrict_tuplesToRan`: restriction of sections along
  the mapping simplex.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (S : Prestack k)

/-- The change of tuples on the product with a prestack. -/
abbrev prodTuplesDiagonal {ι κ : Type u} (φ : ι → κ) :
    Prestack.prod S (tuplesDeRham X κ) ⟶ Prestack.prod S (tuplesDeRham X ι) :=
  Prestack.prod.lift (Prestack.prod.fst _ _) (Prestack.prod.snd _ _ ≫ tuplesDiagonal X φ)

/-- The set of entries of a tuple, on the product with a prestack. -/
abbrev prodTupleRange (ι : Type u) [Finite ι] [Nonempty ι] :
    Prestack.prod S (tuplesDeRham X ι) ⟶ Prestack.prod S (Prestack.ranSpace X) :=
  Prestack.prod.lift (Prestack.prod.fst _ _) (Prestack.prod.snd _ _ ≫ tupleRange X ι)

/-- The dg points of the products with the powers, as a diagram on the opposite of surjections. -/
def dgTupleDiagram : SurjectionIndex.{u}ᵒᵖ ⥤ SSet.{u + 1} where
  obj I := (Prestack.dgPoints (Prestack.prod S (tuplesDeRham X (ULift.down I.unop).carrier)) :
    SSet.{u + 1})
  map f := Prestack.dgPointsMap (prodTuplesDiagonal X S (ULift.down f.unop).toFun)
  map_id I := by
    rw [show (ULift.down (𝟙 I).unop).toFun = id from rfl, ← Prestack.dgPointsMap_id]
    exact congrArg Prestack.dgPointsMap (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((pullback.lift_snd _ _ _).trans ((congrArg (_ ≫ ·)
          (congrArg Prestack.Hom.points (tuplesDiagonal_id X))).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  map_comp f g := by
    rw [show (ULift.down (f ≫ g).unop).toFun =
        (ULift.down f.unop).toFun ∘ (ULift.down g.unop).toFun from rfl,
      ← Prestack.dgPointsMap_comp]
    refine congrArg Prestack.dgPointsMap
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)))
    · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).symm
      exact (congrArg (_ ≫ ·) (congrArg Prestack.Hom.points (tuplesDiagonal_comp X _ _))).trans
        (Category.assoc _ _ _).symm

/-- The maps of dg points to those of the product with the Ran space, as a cocone. -/
def tuplesToRan : dgTupleDiagram X S ⟶ (Functor.const _).obj
    (Prestack.dgPoints (Prestack.prod S (Prestack.ranSpace X)) : SSet.{u + 1}) where
  app I := Prestack.dgPointsMap (prodTupleRange X S (ULift.down I.unop).carrier)
  naturality I J f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (Prestack.dgPointsMap_comp _ _).symm.trans (congrArg Prestack.dgPointsMap
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (tuplesDiagonal_tupleRange X (ULift.down f.unop).surjective))).trans
          (pullback.lift_snd _ _ _).symm)

/-- The tuple of a dg point with a tuple. -/
abbrev dgPointTuple (ι : Type u) :
    (Prestack.dgPoints (Prestack.prod S (tuplesDeRham X ι)) : SSet.{u + 1}) ⟶
      (tuplesDeRham X ι).points :=
  ((Prestack.dgPoints (Prestack.prod S (tuplesDeRham X ι))).ι ≫ fst _ _) ≫
    pullback.snd S.proj (tuplesDeRham X ι).proj

/-- The finite subset of a dg point over the Ran space. -/
abbrev dgPointSubset :
    (Prestack.dgPoints (Prestack.prod S (Prestack.ranSpace X)) : SSet.{u + 1}) ⟶
      (Prestack.ranSpace X).points :=
  ((Prestack.dgPoints (Prestack.prod S (Prestack.ranSpace X))).ι ≫ fst _ _) ≫
    pullback.snd S.proj (Prestack.ranSpace X).proj

section

variable (ι : Type u) [Finite ι] [Nonempty ι]

/-- The points with a tuple are the base change of the tuples along the projection to the Ran
space. -/
theorem isPullback_prodTupleRange :
    IsPullback (Prestack.Hom.points (prodTupleRange X S ι))
      (pullback.snd S.proj (tuplesDeRham X ι).proj)
      (pullback.snd S.proj (Prestack.ranSpace X).proj)
      (Prestack.Hom.points (tupleRange X ι)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [show Prestack.Hom.points (prodTupleRange X S ι) ≫
      pullback.fst S.proj (Prestack.ranSpace X).proj =
        pullback.fst S.proj (tuplesDeRham X ι).proj from pullback.lift_fst _ _ _,
    Prestack.Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-- The dg points with a tuple are the tuples with the finite subset of a dg point as set of
entries. -/
theorem isPullback_dgPointTuple :
    IsPullback (dgPointTuple X S ι) (Prestack.dgPointsMap (prodTupleRange X S ι))
      (Prestack.Hom.points (tupleRange X ι)) (dgPointSubset X S) :=
  (Prestack.isPullback_dgPointsMap (prodTupleRange X S ι)).paste_horiz
    (isPullback_prodTupleRange X S ι).flip

end

/-- A change of tuples takes the diagonal of the tuple. -/
theorem dgPointsMap_prodTuplesDiagonal_dgPointTuple {ι κ : Type u} (φ : ι → κ) :
    Prestack.dgPointsMap (prodTuplesDiagonal X S φ) ≫ dgPointTuple X S ι =
      dgPointTuple X S κ ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Prestack.isPullback_dgPointsMap (prodTuplesDiagonal X S φ)).w.symm).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The legs of the cocone have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_tuplesToRan (I : SurjectionIndex.{u}ᵒᵖ) :
    IsDiscreteLeftFibration ((tuplesToRan X S).app I) :=
  (isDiscreteLeftFibration_tupleRange X (ULift.down I.unop).carrier).of_isPullback
    (isPullback_dgPointTuple X S _)

/-- Over each dg point the universal tuple is initial. -/
theorem exists_isInitial_fibrePoints_tuplesToRan
    (y : (Prestack.dgPoints (Prestack.prod S (Prestack.ranSpace X)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ i : (fibrePoints (tuplesToRan X S) y).Elements, Nonempty (IsInitial i) := by
  obtain ⟨T, s, hs, huniq⟩ := exists_universal_tuple X ((dgPointSubset X S).app _ y)
  have h : ∀ I : SurjectionIndex.{u}, _ := fun I => (Types.isPullback_iff _ _ _ _).1
    ((isPullback_dgPointTuple X S (ULift.down I).carrier).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
  obtain ⟨x₀, hx₀, hx₀'⟩ := (h T).2.2 s y hs
  let i : (fibrePoints (tuplesToRan X S) y).Elements := ⟨op T, ⟨x₀, hx₀'⟩⟩
  have key : ∀ j : (fibrePoints (tuplesToRan X S) y).Elements,
      ∃! f : op T ⟶ j.1, (fibrePoints (tuplesToRan X S) y).map f i.2 = j.2 := by
    rintro ⟨⟨I⟩, x, hx⟩
    obtain ⟨f, hf, hfu⟩ := huniq I ((dgPointTuple X S _).app _ x)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (isPullback_dgPointTuple X S (ULift.down I).carrier).w (op ⦋0⦌)) x).trans
          (congrArg ((dgPointSubset X S).app (op ⦋0⦌)) hx :))
    have tuple : ∀ g : I ⟶ T, (dgPointTuple X S _).app (op ⦋0⦌)
        ((Prestack.dgPointsMap (prodTuplesDiagonal X S (ULift.down g).toFun)).app _ x₀) =
          (Prestack.Hom.points (tuplesDiagonal X (ULift.down g).toFun)).app _ s := fun g =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (dgPointsMap_prodTuplesDiagonal_dgPointTuple X S (ULift.down g).toFun) _) x₀).trans
        (congrArg ((Prestack.Hom.points (tuplesDiagonal X (ULift.down g).toFun)).app (op ⦋0⦌))
          hx₀ :)
    refine ⟨f.op, Subtype.ext ((h I).2.1 _ _ ⟨(tuple f).trans hf, ?_⟩), fun g hg => ?_⟩
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
        ((tuplesToRan X S).naturality f.op) _) x₀).trans hx₀').trans hx.symm
    · refine Quiver.Hom.unop_inj (hfu g.unop ((tuple g.unop).symm.trans ?_))
      exact congrArg ((dgPointTuple X S _).app _) (congrArg Subtype.val hg)
  refine ⟨i, ⟨IsInitial.ofUniqueHom (fun j => ⟨(key j).exists.choose, (key j).exists.choose_spec⟩)
    fun j m => CategoryOfElements.ext _ _ _ ?_⟩⟩
  exact (key j).unique m.2 (key j).exists.choose_spec

variable [Algebra ℚ k]

/-- **Restriction to the mapping simplex of the powers** is a homotopy equivalence on the
sections of every left fibration over the dg points of the product with the Ran space. -/
theorem isHomotopyEquivalence_restrict_tuplesToRan {Z : SSet.{u + 1}}
    (p : Z ⟶ Prestack.dgPoints (Prestack.prod S (Prestack.ranSpace X)))
    (hp : SSet.leftFibrations p) :
    IsHomotopyEquivalence (mapOver.restrict (totalDesc (tuplesToRan X S)) p) := by
  have := Prestack.quasicategory_dgPoints
    (Prestack.prod S (Prestack.ranSpace X))
  exact isHomotopyEquivalence_restrict_of_isLocalAlong hp
    (isLocalAlong_totalDesc (tuplesToRan X S) (isDiscreteLeftFibration_tuplesToRan X S)
      (exists_isInitial_fibrePoints_tuplesToRan X S) (𝟙 _) (W := Over.mk p) hp)

end LanglandsSpectral

end
