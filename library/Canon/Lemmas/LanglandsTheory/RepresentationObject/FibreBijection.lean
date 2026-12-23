import Canon.Lemmas.LanglandsTheory.RepresentationObject.MarkedDetermined
import Canon.Lemmas.LanglandsTheory.RepresentationObject.RationalTuples

/-!
# The fibre over distinct points is the product

For the de Rham prestack `W` of the line and a tuple of distinct rational points of the line the
bundles at the marked points identify the fibre of the spaces over the tuple with the product of
one copy of `W(k)` for each label.

## Main results

* `LanglandsTheory.RepresentationObject.fibre_ext`: points over a rational tuple with the same
  bundles at the marked points are equal.
* `LanglandsTheory.RepresentationObject.bijective_markedValue`: over distinct points the bundles at
  the marked points give a bijection with the product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open RepresentationPointsFixtures (line)
open LanglandsTheory.IncidenceEdges LanglandsTheory.FieldValues

noncomputable section

namespace LanglandsTheory.RepresentationObject

variable {k : Type u} [Field k]

/-- Incidences over the same tuple with the same point of the curve are equal. -/
theorem incidence_ext_point {X : Over (Spec (CommRingCat.of k))}
    {z z' : (operationIncidence X).left _⦋0⦌}
    (h : (operationIncidence X).hom.app _ z = (operationIncidence X).hom.app _ z')
    (h' : (operationIncidencePoint X).app _ z = (operationIncidencePoint X).app _ z') : z = z' := by
  refine incidence_ext h ?_
  have h₁ := (tupleElement_hom z).symm.trans ((congrArg tupleElement h).trans (tupleElement_hom z'))
  have h₂ : (operationIncidencePointFunctor X).obj (incidenceElement z) =
      (operationIncidencePointFunctor X).obj (incidenceElement z') :=
    congrArg (fun w : (schemeDeRham X).points _⦋0⦌ => (w.1.1 : ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements 0).obj 0) h'
  generalize incidenceElement z = q at h₁ h₂
  generalize incidenceElement z' = q' at h₁ h₂
  obtain ⟨⟨p, ⟨x, y⟩⟩, hq⟩ := q
  obtain ⟨⟨p', ⟨x', y'⟩⟩, hq'⟩ := q'
  obtain rfl : p = p' := congrArg (fun e => e.1) h₁
  obtain rfl : x = x' := congrArg ULift.down (eq_of_heq (Sigma.mk.inj h₁).2)
  obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj h₂).2
  rfl

/-- The element of the vertex of a rational tuple. -/
theorem tupleElement_rationalTupleVertex {n : ℕ} (a : Fin (n + 1) → k) :
    tupleElement (SSet.yonedaEquiv (rationalTupleVertex a)) =
      ⟨((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n), groundResidue k),
        ⟨rationalTuple a⟩⟩ := by
  refine (congrArg (fun c : ComposableArrows (operationTupleFunctor (line k)).Elements 0 =>
    c.obj 0) ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans
        (Equiv.apply_symm_apply _ _)))).trans ?_
  rfl

/-- The algebra of the vertex of a rational tuple. -/
theorem toAlgebras_rationalTupleVertex {n : ℕ} (a : Fin (n + 1) → k) :
    (operationTuples.toAlgebras (line k)).app _ (SSet.yonedaEquiv (rationalTupleVertex a)) =
      groundAlgebraVertex k := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (fun w => w ≫ snd _ _) (pullback.lift_fst _ _ _)))).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  erw [Equiv.apply_symm_apply]
  rfl

variable {n : ℕ}

/-- The point of an incidence over a rational tuple at one of its labels is that rational
point. -/
theorem exists_incidencePoint_eq (a : Fin (n + 1) → k) (z : (operationIncidence (line k)).left _⦋0⦌)
    (hz : (operationIncidence (line k)).hom.app _ z = SSet.yonedaEquiv (rationalTupleVertex a))
    (hl : ∃ i, (incidenceElement z).obj.2.down.2 = (incidenceElement z).obj.2.down.1.1 i) :
    ∃ i : Fin (n + 1), (operationIncidencePoint (line k)).app _ z = deRhamPoint (a i) := by
  have he := (tupleElement_hom z).symm.trans
    ((congrArg tupleElement hz).trans (tupleElement_rationalTupleVertex a))
  have key : ∀ q : (operationIncidenceProperty (line k)).FullSubcategory,
      (incidenceTuple (line k)).obj q =
        ⟨((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n), groundResidue k),
          ⟨rationalTuple a⟩⟩ →
      (∃ i, q.obj.2.down.2 = q.obj.2.down.1.1 i) →
      ∃ i : Fin (n + 1), (operationIncidencePointFunctor (line k)).obj q =
        ⟨groundResidue k, rationalPoint (groundResidue k) (a i)⟩ := by
    rintro ⟨⟨p, ⟨x, y⟩⟩, hq⟩ h ⟨i, hi⟩
    obtain rfl : p = ((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n),
        groundResidue k) := congrArg (fun e => e.1) h
    obtain rfl : x = rationalTuple a := congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)
    exact ⟨i, congrArg (Sigma.mk (groundResidue k)) hi⟩
  obtain ⟨i, hi⟩ := key _ he hl
  refine ⟨i, Subtype.ext (Prod.ext (ComposableArrows.ext₀ hi) ?_)⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (operationIncidencePoint_proj (line k)) (op ⦋0⦌)) z).trans ?_
  exact (congrArg ((operationTuples.toAlgebras (line k)).app _) hz).trans
    (toAlgebras_rationalTupleVertex a)

/-- The values at marked points are those of evaluation at incidences. -/
theorem markedValue_eq_evalSimplex (W : Prestack k) (a : Fin (n + 1) → k)
    (p : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) W n)
    (hpart : p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (htuple : p ≫ wholePartPoints.point (line k) W n ≫ (representationPoints (line k) W).hom =
      rationalTupleVertex a)
    (i : Fin (n + 1)) (x : MappingSimplex (operationIncidence (line k))
      ((Over.pullback (operationTuples.toAlgebras (line k))).obj W.obj) (op ⦋0⦌))
    (hx : SSet.yonedaEquiv (p ≫ wholePartPoints.point (line k) W n) = x)
    (z : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationIncidence (line k)).left)
    (hz : z ≫ (operationIncidence (line k)).hom = x.base)
    (hi : (operationIncidencePoint (line k)).app _ (SSet.yonedaEquiv z) = deRhamPoint (a i)) :
    (markedValue (line k) W n i).app _ (SSet.yonedaEquiv p) =
      (pullback.fst W.proj (operationTuples.toAlgebras (line k))).app _
        (mappingFibration.evalSimplex x z hz) := by
  let P := SSet.yonedaEquiv (p ≫ pullback.lift (wholePartPoints.point (line k) W n)
    (pointMark (line k) W n i) (pointMark_hom (line k) W n i).symm)
  have hl : mappingFibration.pairLeft P = x := by
    refine Eq.trans ((SSet.yonedaEquiv_comp _ _).symm.trans ?_) hx
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (p ≫ ·) (pullback.lift_fst _ _ _)))
  have hr : mappingFibration.pairRight P = p ≫ pointMark (line k) W n i := by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (p ≫ ·) (pullback.lift_snd _ _ _)))
  have hbase : x.base = rationalTupleVertex a := by
    rw [← htuple, ← Category.assoc]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, hx]
    rfl
  have hzi : SSet.yonedaEquiv z = SSet.yonedaEquiv (p ≫ pointMark (line k) W n i) := by
    refine incidence_ext_point ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hz, hbase, Category.assoc,
        pointMark_hom]
      exact congrArg SSet.yonedaEquiv htuple.symm
    · rw [hi, ← SSet.yonedaEquiv_comp, Category.assoc]
      exact (markedPoint_eq a p hpart htuple i).symm
  refine Eq.trans ?_ (congrArg (fun w => (pullback.fst W.proj
    (operationTuples.toAlgebras (line k))).app _ w) (mappingFibration.evalSimplex_congr
      (h := mappingFibration.pairRight_hom P) (h' := hz) hl
      (hr.trans (SSet.yonedaEquiv.injective hzi).symm)))
  refine Eq.trans ?_ (congrArg (fun q => (pullback.fst W.proj
    (operationTuples.toAlgebras (line k))).app (op ⦋0⦌)
      ((mappingFibration.evalMap (operationIncidence (line k))
        ((Over.pullback (operationTuples.toAlgebras (line k))).obj W.obj)).app (op ⦋0⦌) q))
          (SSet.yonedaEquiv_comp p _).symm)
  rfl

/-- **Points over a rational tuple with the same bundles at the marked points are equal.** -/
theorem fibre_ext (a : Fin (n + 1) → k)
    (p p' : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n)
    (hpart : p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (hpart' : p' ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (halg : p ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n =
      p' ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n)
    (htuple : p ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a)
    (htuple' : p' ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a)
    (h : ∀ i, (markedValue (line k) (schemeDeRham (line k)) n i).app _ (SSet.yonedaEquiv p) =
      (markedValue (line k) (schemeDeRham (line k)) n i).app _ (SSet.yonedaEquiv p')) :
    p = p' := by
  have hx : ∀ q : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n,
      q ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
        (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a →
      ∃ f, SSet.yonedaEquiv (q ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n) =
        MappingSimplex.mk (n := op ⦋0⦌) (rationalTupleVertex a) f := by
    intro q hq
    obtain ⟨b, f, hbf⟩ : ∃ b f, SSet.yonedaEquiv (q ≫ wholePartPoints.point (line k)
        (schemeDeRham (line k)) n) = MappingSimplex.mk (n := op ⦋0⦌) b f := ⟨_, _, rfl⟩
    obtain rfl : b = rationalTupleVertex a := by
      rw [← hq, ← Category.assoc]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, hbf]
      rfl
    exact ⟨f, hbf⟩
  obtain ⟨f, hf⟩ := hx p htuple
  obtain ⟨f', hf'⟩ := hx p' htuple'
  have hff : f = f' := by
    refine MarkedDetermined.eq_of_markedValues (CommAlgCat.of k (Polynomial k))
      (rationalTupleVertex a) f f' fun z hz hl => ?_
    obtain ⟨i, hi⟩ := exists_incidencePoint_eq a (SSet.yonedaEquiv z)
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hz)) hl
    have he := (markedValue_eq_evalSimplex _ a p hpart htuple i _ hf z hz hi).symm.trans
      ((h i).trans (markedValue_eq_evalSimplex _ a p' hpart' htuple' i _ hf' z hz hi))
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_))
    · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact he
    · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact (mappingFibration.evalSimplex_hom (MappingSimplex.mk (n := op ⦋0⦌) _ f) z hz).trans
        (mappingFibration.evalSimplex_hom (MappingSimplex.mk (n := op ⦋0⦌) _ f') z hz).symm
  refine pullback.hom_ext (hpart.trans hpart'.symm) (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans (Eq.trans (SSet.yonedaEquiv.injective ?_)
      (Category.assoc _ _ _).symm)
    exact (hf.trans (congrArg _ hff)).trans hf'.symm
  · exact (Category.assoc _ _ _).trans (halg.trans (Category.assoc _ _ _).symm)

variable [CharZero k]

/-- Every point of `W` over `k` is rational. -/
theorem exists_deRhamPoint_eq (P : (schemeDeRham (line k)).points _⦋0⦌)
    (hP : (schemeDeRham (line k)).proj.app _ P = groundAlgebraVertex k) :
    ∃ b, deRhamPoint b = P := by
  obtain ⟨y, rfl⟩ := exists_deRhamVertex_eq P hP
  have hFF := algSpec.fullyFaithful (R := CommRingCat.of k)
  have := hFF.full
  obtain ⟨φ, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective y
  have hs : Function.Surjective (algebraMap k (groundResidue k)) := by
    change Function.Surjective (Ideal.Quotient.mk _ ∘ algebraMap k _)
    exact Function.Surjective.comp Ideal.Quotient.mk_surjective
      (GroundSpectrum.bijective_algebraMap_piZero k).2
  obtain ⟨b, hb⟩ := hs (φ.unop.hom (Polynomial.X : Polynomial k))
  refine ⟨b, congrArg (fun f => deRhamVertex (groundAlgebraVertex k)
    ((algSpec (CommRingCat.of k)).map f)) (Quiver.Hom.unop_inj
      (CommAlgCat.hom_ext (Polynomial.algHom_ext ((Polynomial.aeval_X _).trans hb))))⟩

/-- **Over distinct rational points the fibre is the product**: the bundles at the marked points
give a bijection from the points over the tuple `(a₀, …, aₙ)` with algebra `k` to the families,
one for each label, of points of `W` over `k`. -/
theorem bijective_markedValue (a : Fin (n + 1) → k) (ha : Function.Injective a) :
    Function.Bijective fun (p : {p : SSet.stdSimplex.obj ⦋0⦌ ⟶
        wholePartPoints (line k) (schemeDeRham (line k)) n //
        p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)) ∧
        p ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n =
          SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)) ∧
        p ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
          (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex a})
      (i : Fin (n + 1)) =>
      (⟨(markedValue (line k) (schemeDeRham (line k)) n i).app _ (SSet.yonedaEquiv p.1), by
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, markedValue_proj,
          ← Category.assoc, p.2.2.1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]⟩ :
        {P : (schemeDeRham (line k)).points _⦋0⦌ //
          (schemeDeRham (line k)).proj.app _ P = groundAlgebraVertex k}) := by
  refine ⟨fun p p' h => Subtype.ext ?_, fun P => ?_⟩
  · exact fibre_ext a p.1 p'.1 p.2.1 p'.2.1 (p.2.2.1.trans p'.2.2.1.symm) p.2.2.2 p'.2.2.2
      fun i => congrArg Subtype.val (congrFun h i)
  · choose b hb using fun i => exists_deRhamPoint_eq (P i).1 (P i).2
    obtain ⟨g, hg⟩ := exists_markedValue_eq a b ha
    refine ⟨⟨rationalVertex g a, pullback.lift_fst _ _ _, ?_, rationalVertex_hom g a⟩,
      funext fun i => Subtype.ext ((hg i).trans (hb i))⟩
    exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

end LanglandsTheory.RepresentationObject

end
