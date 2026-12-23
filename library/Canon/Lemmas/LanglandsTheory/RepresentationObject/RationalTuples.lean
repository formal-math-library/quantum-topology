import Canon.Lemmas.LanglandsTheory.RepresentationObject.MarkedValues
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Mathlib.LinearAlgebra.Lagrange

/-!
# Values at the marked points over rational tuples of the line

Over a tuple `(a₀, …, aₙ)` of rational points of the line, the identity of the de Rham prestack of
the line gives the bundle `aᵢ` at the marked point with the label `i`.  Over distinct points every
family `(b₀, …, bₙ)` is the family of values of some map on the neighbourhood: interpolate.

## Main definitions and results

* `LanglandsTheory.RepresentationObject.rationalVertex`: the restriction of a map to the
  neighbourhood of a rational tuple, as a point over the one-colour tuple.
* `LanglandsTheory.RepresentationObject.markedValue_rationalVertex`: its values.
* `LanglandsTheory.RepresentationObject.markedValue_ne`: distinct labels see distinct points.
* `LanglandsTheory.RepresentationObject.exists_markedValue_eq`: over distinct points the values are
  any family.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open RepresentationPointsFixtures (line)

noncomputable section

namespace LanglandsTheory.RepresentationObject

variable {k : Type u} [Field k]

/-- A rational point of the line over an algebra. -/
def rationalPoint (R : CommAlgCat.{u} k) (a : k) : testScheme R ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval (algebraMap k R a))).op

/-- Over a nonzero algebra different values give different points. -/
theorem rationalPoint_injective (R : CommAlgCat.{u} k) [Nontrivial R] :
    Function.Injective (rationalPoint R) := fun a b h => by
  have e := Spec.map_injective (congrArg (fun f => f.left) h)
  exact (algebraMap k R).injective ((Polynomial.aeval_X (algebraMap k R a)).symm.trans
    ((congrArg (fun φ => φ.hom (Polynomial.X : Polynomial k)) e).trans
      (Polynomial.aeval_X (algebraMap k R b))))

variable (k) in
/-- The trivial part of the one-colour tuple. -/
abbrev wholePart (n : ℕ) : SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n) :=
  ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

variable (k) in
/-- The animated algebra `k`. -/
abbrev groundAlgebraVertex : (animatedAlgebras k).obj (op ⦋0⦌) :=
  (toAnimated k).app _ (algebraVertex (groundSemifree k))

variable (k) in
/-- Its reduced ring of components. -/
abbrev groundResidue : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ (groundAlgebraVertex k)).obj 0

/-- The reduced ring of components of `k` is not zero. -/
instance nontrivial_groundResidue [CharZero k] : Nontrivial (groundResidue k) := by
  have h := GroundSpectrum.bijective_algebraMap_piZero k
  have := h.1.nontrivial
  exact Ideal.Quotient.nontrivial_iff.2 fun e =>
    not_isNilpotent_one (mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 e))

variable {n : ℕ}

/-- The rational tuple `(a₀, …, aₙ)` over `k`, over the identity operation. -/
def rationalTuple (a : Fin (n + 1) → k) : OperationTuple (line k)
    ((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n), groundResidue k) :=
  ⟨fun i => rationalPoint (groundResidue k) (a i), fun _ _ h => absurd trivial h⟩

/-- It as a vertex of the tuples. -/
def rationalTupleVertex (a : Fin (n + 1) → k) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples (line k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm ((ComposableArrows.mk₀
      ((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n)), groundAlgebraVertex k)))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (⟨((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n), groundResidue k),
        ⟨rationalTuple a⟩⟩ : (operationTupleFunctor (line k)).Elements)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

variable {W : Prestack k}

/-- The restriction of `g` to the neighbourhood of a rational tuple, with the algebra `k`. -/
def rationalVertex (g : schemeDeRham (line k) ⟶ W) (a : Fin (n + 1) → k) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) W n :=
  pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (pullback.lift (rationalTupleVertex a ≫ neighbourhoodRestriction g)
      (SSet.yonedaEquiv.symm (algebraVertex (groundSemifree k)))
      (by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (rationalTupleVertex a ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (neighbourhoodRestriction_hom g)).trans
            (Category.id_comp _)))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans ?_
        refine (SSet.yonedaEquiv_symm_comp _ _).trans
          (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
        exact congrArg SSet.yonedaEquiv.symm rfl))
    (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ representationPoints.toOperation (line k) W)
          (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans
            (congrArg (rationalTupleVertex a ≫ ·) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (neighbourhoodRestriction_hom g)).trans
                (Category.id_comp _))))))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ fst _ _) (pullback.lift_fst _ _ _))).symm
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- Its point of the spaces. -/
theorem rationalVertex_point (g : schemeDeRham (line k) ⟶ W) (a : Fin (n + 1) → k) :
    rationalVertex g a ≫ wholePartPoints.point (line k) W n =
      rationalTupleVertex a ≫ neighbourhoodRestriction g :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- Its tuple. -/
theorem rationalVertex_hom (g : schemeDeRham (line k) ⟶ W) (a : Fin (n + 1) → k) :
    rationalVertex g a ≫ wholePartPoints.point (line k) W n ≫
      (representationPoints (line k) W).hom = rationalTupleVertex a := by
  rw [← Category.assoc, rationalVertex_point, Category.assoc, neighbourhoodRestriction_hom]
  exact Category.comp_id _

/-- The rational point as a point of the de Rham prestack over `k`. -/
def deRhamPoint (b : k) : (schemeDeRham (line k)).points.obj (op ⦋0⦌) :=
  ⟨(ComposableArrows.mk₀ (⟨groundResidue k, rationalPoint (groundResidue k) b⟩ :
      ((Scheme.schemePoints (CommRingCat.of k)).obj (line k)).Elements), groundAlgebraVertex k),
    ComposableArrows.ext₀ rfl⟩

/-- Different values give different points of the de Rham prestack. -/
theorem deRhamPoint_injective [CharZero k] : Function.Injective (deRhamPoint (k := k)) :=
  fun b c h => by
  have e := congrArg (fun z : (schemeDeRham (line k)).points.obj (op ⦋0⦌) =>
    (z.1.1 : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj (line k)).Elements
      0).obj 0) h
  exact rationalPoint_injective _ (eq_of_heq (Sigma.mk.inj e).2)

/-- The marked point with the label `i` of a point over a rational tuple is its `i`-th point. -/
theorem markedPoint_eq (a : Fin (n + 1) → k)
    (p : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) W n)
    (hpart : p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (htuple : p ≫ wholePartPoints.point (line k) W n ≫ (representationPoints (line k) W).hom =
      rationalTupleVertex a)
    (i : Fin (n + 1)) :
    SSet.yonedaEquiv (p ≫ pointMark (line k) W n i ≫
      operationIncidencePoint (line k)) = deRhamPoint (a i) := by
  let t := p ≫ wholePartTuple (line k) W n
  have ht₁ : t ≫ pullback.fst _ _ = p ≫ wholePartPoints.base (line k) W n :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (wholePartTuple_fst (line k) W n))
  have hb : SSet.yonedaEquiv (p ≫ wholePartPoints.base (line k) W n) =
      (ComposableArrows.mk₀ (wholePart n), groundAlgebraVertex k) := by
    refine Prod.ext ?_ ?_
    · change SSet.yonedaEquiv (p ≫ pullback.fst _ _) = _
      rw [hpart]
      exact Equiv.apply_symm_apply _ _
    · change SSet.yonedaEquiv ((p ≫ wholePartPoints.point (line k) W n ≫
        (representationPoints (line k) W).hom) ≫ operationTuples.toAlgebras (line k)) = _
      rw [htuple, ← Category.assoc]
      erw [pullback.lift_fst, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
  let e : (wholePartOperation k n ⋙ operationTupleFunctor (line k)).Elements :=
    (SSet.yonedaEquiv (t ≫ pullback.snd _ _) :
      ComposableArrows (wholePartOperation k n ⋙ operationTupleFunctor (line k)).Elements 0).obj 0
  have he₁ : e.1 = (wholePart n, groundResidue k) := by
    have h := congrArg (fun z : ComposableArrows (WholePartWithAlgebra k n) 0 => z.obj 0)
      ((SSet.yonedaEquiv_comp (t ≫ pullback.snd _ _) (nerveMap (CategoryOfElements.π
        (wholePartOperation k n ⋙ operationTupleFunctor (line k))))).symm.trans
          (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
            ((congrArg (t ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm))))
    refine h.trans ?_
    rw [ht₁, SSet.yonedaEquiv_comp, hb]
    rfl
  have he₂ : (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor (line k))).obj e =
      ⟨((SubOperation.toOperation (wholeVertex.{u} n)).obj (wholePart n), groundResidue k),
        ⟨rationalTuple a⟩⟩ := by
    have h := congrArg (fun z : ComposableArrows (operationTupleFunctor (line k)).Elements 0 =>
        z.obj 0)
      ((SSet.yonedaEquiv_comp (t ≫ pullback.snd _ _) (nerveMap (elementsPrecomp
        (wholePartOperation k n) (operationTupleFunctor (line k))))).symm.trans
          (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
            (congrArg (p ≫ ·) (wholePartTuple_snd (line k) W n))))))
    refine h.trans ?_
    have e₂ : p ≫ wholePartPoints.point (line k) W n ≫
        (representationPoints (line k) W).hom ≫ pullback.snd _ _ =
          rationalTupleVertex a ≫ pullback.snd _ _ :=
      (congrArg (p ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun y => y ≫ pullback.snd _ _)
          htuple))
    rw [e₂]
    erw [pullback.lift_snd, Equiv.apply_symm_apply]
    rfl
  have hm : (p ≫ pointMark (line k) W n i) ≫ pullback.snd _ _ =
      (t ≫ pullback.snd _ _) ≫ nerveMap (markedIncidenceFunctor (line k) n i) := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (p ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (wholePartTuple (line k) W n ≫ ·) (pullback.lift_snd _ _ _)))) ?_
    simp only [t]
    rfl
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change SSet.yonedaEquiv (((p ≫ pointMark (line k) W n i) ≫
      pullback.snd _ _) ≫ nerveMap (operationIncidencePointFunctor (line k))) = _
    rw [hm]
    refine ComposableArrows.ext₀ ?_
    erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (⟨e.1.2, e.2.down.1 i⟩ :
      ((Scheme.schemePoints (CommRingCat.of k)).obj (line k)).Elements) = _
    generalize e = f at he₁ he₂
    obtain ⟨⟨q, R⟩, x⟩ := f
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he₁
    obtain rfl : x = ⟨rationalTuple a⟩ := eq_of_heq (Sigma.mk.inj he₂).2
    rfl
  · change SSet.yonedaEquiv (p ≫ pointMark (line k) W n i ≫
      operationIncidencePoint (line k) ≫ (schemeDeRham (line k)).proj) = _
    rw [operationIncidencePoint_proj, ← Category.assoc (pointMark _ _ _ _),
      pointMark_hom]
    exact congrArg Prod.snd hb

/-- The marked point with the label `i` of a rational tuple is its `i`-th point. -/
theorem markedPoint_rationalVertex (g : schemeDeRham (line k) ⟶ W) (a : Fin (n + 1) → k)
    (i : Fin (n + 1)) :
    SSet.yonedaEquiv (rationalVertex g a ≫ pointMark (line k) W n i ≫
      operationIncidencePoint (line k)) = deRhamPoint (a i) :=
  markedPoint_eq a _ (pullback.lift_fst _ _ _) (rationalVertex_hom g a) i

/-- **The values of the restriction of `g` at the marked points of `(a₀, …, aₙ)` are the values
of `g` at `aᵢ`**, label by label. -/
theorem markedValue_rationalVertex (g : schemeDeRham (line k) ⟶ W) (a : Fin (n + 1) → k)
    (i : Fin (n + 1)) :
    (markedValue (line k) W n i).app _ (SSet.yonedaEquiv (rationalVertex g a)) =
      (Prestack.Hom.points g).app _ (deRhamPoint (a i)) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [markedValue_neighbourhoodRestriction g _ _ (rationalVertex_point g a) i,
    ← markedPoint_rationalVertex g a i, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv (by simp only [Category.assoc])

/-- The identity has at the label `i` the point `aᵢ`. -/
theorem markedValue_rationalVertex_id (a : Fin (n + 1) → k) (i : Fin (n + 1)) :
    (markedValue (line k) (schemeDeRham (line k)) n i).app _
      (SSet.yonedaEquiv (rationalVertex (𝟙 _) a)) = deRhamPoint (a i) :=
  markedValue_rationalVertex (𝟙 _) a i

/-- Labels of different points have different bundles: on `(0, 1)` the two factors are `0` and
`1`, so labels cannot be exchanged. -/
theorem markedValue_ne [CharZero k] (a : Fin (n + 1) → k) {i j : Fin (n + 1)} (h : a i ≠ a j) :
    (markedValue (line k) (schemeDeRham (line k)) n i).app _
        (SSet.yonedaEquiv (rationalVertex (𝟙 _) a)) ≠
      (markedValue (line k) (schemeDeRham (line k)) n j).app _
        (SSet.yonedaEquiv (rationalVertex (𝟙 _) a)) := by
  rw [markedValue_rationalVertex_id, markedValue_rationalVertex_id]
  exact fun e => h (deRhamPoint_injective e)

/-- The endomorphism of the line given by a polynomial. -/
def polynomialEnd (P : Polynomial k) : line k ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval P)).op

/-- It sends the point `a` to the point `P a`. -/
theorem rationalPoint_polynomialEnd (R : CommAlgCat.{u} k) (P : Polynomial k) (a : k) :
    rationalPoint R a ≫ polynomialEnd P = rationalPoint R (P.eval a) := by
  rw [rationalPoint, polynomialEnd]
  erw [← Functor.map_comp, ← op_comp]
  refine congrArg (fun φ => (algSpec (CommRingCat.of k)).map φ) (congrArg Quiver.Hom.op ?_)
  refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
  simp [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- The map of de Rham prestacks of a polynomial. -/
def polynomialDeRham (P : Polynomial k) : schemeDeRham (line k) ⟶ schemeDeRham (line k) :=
  ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
    ((Scheme.schemePoints (CommRingCat.of k)).map (polynomialEnd P)))

/-- It sends the point `a` to the point `P a`. -/
theorem polynomialDeRham_deRhamPoint (P : Polynomial k) (a : k) :
    (Prestack.Hom.points (polynomialDeRham P)).app _ (deRhamPoint a) = deRhamPoint (P.eval a) :=
  Subtype.ext (Prod.ext (ComposableArrows.ext₀ (congrArg
    (fun y => (⟨groundResidue k, y⟩ :
      ((Scheme.schemePoints (CommRingCat.of k)).obj (line k)).Elements))
    (rationalPoint_polynomialEnd (groundResidue k) P a))) rfl)

/-- **Over distinct rational points the bundles at the marked points are any family**: every
`(b₀, …, bₙ)` is the family of values of a map on the neighbourhood, which is restricted from the
whole line. -/
theorem exists_markedValue_eq (a b : Fin (n + 1) → k) (ha : Function.Injective a) :
    ∃ g : schemeDeRham (line k) ⟶ schemeDeRham (line k), ∀ i,
      (markedValue (line k) (schemeDeRham (line k)) n i).app _
        (SSet.yonedaEquiv (rationalVertex g a)) = deRhamPoint (b i) := by
  classical
  refine ⟨polynomialDeRham (Lagrange.interpolate Finset.univ a b), fun i => ?_⟩
  rw [markedValue_rationalVertex, polynomialDeRham_deRhamPoint,
    Lagrange.eval_interpolate_at_node b ha.injOn (Finset.mem_univ i)]

end LanglandsTheory.RepresentationObject

end
