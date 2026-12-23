import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.LanglandsTheory.RepresentationObject.RationalTuples

/-!
# Constant maps at a rational point

Let `x` be a rational point of `X`.  Over each algebra it gives the tuple that has this point at
every label, and each point of a prestack `W` gives a constant map from the neighbourhood of this
tuple to `W`.  Its value at every marked point is the given point of `W`.

## Main results

* `LanglandsTheory.RepresentationObject.exists_constantPoints`: the family of constant maps.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.RepresentationObject

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (n : ℕ)

/-- The identity operation of the colour with one cluster of `n + 1` labels. -/
abbrev wholeOperation : FactorisationOperation.{u + 1} :=
  (SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n)

/-- The tuples that have the point `x` at every label. -/
def tuplesAt : CommAlgCat.{u} k ⥤ (operationTupleFunctor X).Elements where
  obj R := ⟨(wholeOperation n, R),
    ⟨⟨fun _ => Over.mkIdTerminal.from (testScheme R) ≫ x, fun _ _ h => absurd trivial h⟩⟩⟩
  map f := ⟨(𝟙 _, f), congrArg ULift.up (Subtype.ext (funext fun _ =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (Over.mkIdTerminal.hom_ext _ _))))⟩
  map_id _ := rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- They form a map from the animated algebras to the tuples. -/
def tupleMapAt : animatedAlgebras k ⟶ (operationTuples X).left :=
  pullback.lift (lift (SSet.const (nerveEquiv.symm (wholeOperation n))) (𝟙 _))
    (animatedAlgebras.reducedPiZero k ≫ nerveMap (tuplesAt x n)) (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun A => ?_)
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- Their operation is constant. -/
theorem tupleMapAt_hom : tupleMapAt x n ≫ (operationTuples X).hom =
    lift (SSet.const (nerveEquiv.symm (wholeOperation n))) (𝟙 _) :=
  pullback.lift_fst _ _ _

/-- A map to the mapping object whose map of pairs is the first projection consists of constant
maps: wherever they are evaluated, the value is the point that they come from. -/
theorem lift_eval_of_uncurry {S K : SSet.{u + 1}} {N T : Over S} {c : T ⟶ mappingFibration N T}
    (hc : mappingFibration.uncurry c = Over.homMk (pullback.fst T.hom N.hom) pullback.condition)
    (a : K ⟶ T.left) (z : K ⟶ N.left) (h : (a ≫ c.left) ≫ (mappingFibration N T).hom = z ≫ N.hom) :
    pullback.lift (a ≫ c.left) z h ≫ (mappingFibration.eval N T).left = a := by
  have h' : a ≫ T.hom = z ≫ N.hom := (congrArg (a ≫ ·) (Over.w c).symm).trans
    ((Category.assoc _ _ _).symm.trans h)
  let l := pullback.lift (f := (mappingFibration N T).hom) (g := N.hom)
    (pullback.fst T.hom N.hom ≫ c.left) (pullback.snd T.hom N.hom)
    (by rw [Category.assoc, Over.w c, pullback.condition])
  have hl : pullback.lift a z h' ≫ l = pullback.lift (a ≫ c.left) z h := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have he : l ≫ (mappingFibration.eval N T).left = pullback.fst T.hom N.hom :=
    congrArg (fun f => f.left) hc
  rw [← hl, Category.assoc, he, pullback.lift_fst]

include x in
/-- **Constant maps**: each point of `W` gives a map to `W` on the neighbourhood of the tuple of the
rational point, whose value at every marked point is this point of `W`. -/
theorem exists_constantPoints (W : Prestack k) :
    ∃ s : (Prestack.dgPoints W : SSet.{u + 1}) ⟶ wholePartPoints X W n,
      s ≫ wholePartPoints.algebra X W n = Prestack.dgPoints.algebra W ∧
        ∀ i, s ≫ markedValue X W n i = Prestack.dgPoints.point W := by
  let N := operationIncidence X
  let T := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj
  have : SSet.leftFibrations.{u + 1}.IsStableUnderBaseChange :=
    MorphismProperty.rlp_isStableUnderBaseChange _
  have hT : SSet.leftFibrations T.hom := MorphismProperty.pullback_snd _ _ W.property
  obtain ⟨c, hc⟩ := mappingFibration.exists_uncurry_eq (N := N) (W := T) hT
    (Over.homMk (pullback.fst T.hom N.hom) pullback.condition)
  have ht : tupleMapAt x n ≫ operationTuples.toAlgebras X = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (tupleMapAt_hom x n)).trans
      (lift_snd _ _))
  let w : W.points ⟶ T.left := pullback.lift (𝟙 _) (W.proj ≫ tupleMapAt x n) (by
    rw [Category.assoc, ht]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have hw : w ≫ T.hom = W.proj ≫ tupleMapAt x n := pullback.lift_snd _ _ _
  let b : (Prestack.dgPoints W : SSet.{u + 1}) ⟶ (representationPoints X W).left :=
    (Prestack.dgPoints.point W ≫ w) ≫ c.left
  have hb : b ≫ (representationPoints X W).hom =
      (Prestack.dgPoints.point W ≫ W.proj) ≫ tupleMapAt x n := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w c)).trans ?_)
    simp only [Category.assoc, hw]
  have hp : Prestack.dgPoints.point W ≫ W.proj = Prestack.dgPoints.algebra W ≫ toAnimated k := by
    ext d y
    exact y.2
  have ho : b ≫ representationPoints.toOperation X W =
      SSet.const (nerveEquiv.symm (wholeOperation n)) := by
    rw [representationPoints.toOperation, ← Category.assoc, hb, Category.assoc, ← Category.assoc
      (tupleMapAt x n), tupleMapAt_hom, lift_fst]
    exact SSet.comp_const _ _
  let s : (Prestack.dgPoints W : SSet.{u + 1}) ⟶ wholePartPoints X W n :=
    pullback.lift (SSet.const (nerveEquiv.symm (wholePart n)))
      (pullback.lift b (Prestack.dgPoints.algebra W) (by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
        rw [Category.assoc, ht, Category.comp_id, hp])) (by
        exact Eq.trans rfl ((pullback.lift_fst_assoc _ _ _ _).trans ho).symm)
  refine ⟨s, ?_, fun i => ?_⟩
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  · have hs : s ≫ wholePartPoints.point X W n = b :=
      (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    have hz : b ≫ (representationPoints X W).hom =
        (s ≫ pointMark X W n i) ≫ (operationIncidence X).hom := by
      rw [Category.assoc, pointMark_hom, ← Category.assoc, hs]
    have hl : s ≫ pullback.lift (wholePartPoints.point X W n) (pointMark X W n i)
        (pointMark_hom X W n i).symm = pullback.lift b (s ≫ pointMark X W n i) hz := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hs]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have he := lift_eval_of_uncurry hc (Prestack.dgPoints.point W ≫ w) _ hz
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) he).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.comp_id _))

end LanglandsTheory.RepresentationObject

end
