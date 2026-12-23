import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.LanglandsTheory.RepresentationObject.MarkedValues
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistAutomorphism

/-!
# A local system of a group with a nontrivial automorphism

An element `g` of the group at the algebras that are not quotients of the ground field, and `1` at
the others, gives trivialisations of the trivial bundle, so a local system on `Spec k` whose value
along an edge of algebras is the quotient of the two elements.  From the ground field to the line
this value is `g`.

## Main definitions and results

* `LanglandsTheory.CentralWitness.gaugedSystem g`: the local system.
* `LanglandsTheory.CentralWitness.exists_edge_automorphism`: its automorphism along an edge of
  points over the one-label colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures
open LanglandsTheory.TwistAutomorphism

noncomputable section

namespace LanglandsTheory.CentralWitness

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (g : HopfAlgebra.Points k H k)

open scoped Classical in
/-- `g` over the algebras that are no quotients of the ground field, `1` over the others. -/
def gaugeElement (R : CommAlgCat.{u} k) : (affineGroupFunctor k H).obj R :=
  if Function.Surjective (algebraMap k R) then 1 else pointAt g R

/-- The trivial torsors, trivialised anew by these elements. -/
def gaugedFunctor : CommAlgCat.{u} k ⥤
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj R := ⟨R, PUnit.unit⟩
  map {R S} φ :=
    ⟨φ, (gaugeElement g S)⁻¹ * (affineGroupFunctor k H).map φ (gaugeElement g R), rfl⟩
  map_id R := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    rw [CategoryTheory.Functor.map_id]
    exact inv_mul_cancel _)
  map_comp {R S T} φ ψ := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    change (gaugeElement g T)⁻¹ * (affineGroupFunctor k H).map (φ ≫ ψ) (gaugeElement g R) =
      ((gaugeElement g T)⁻¹ * (affineGroupFunctor k H).map ψ (gaugeElement g S)) *
        (affineGroupFunctor k H).map ψ
          ((gaugeElement g S)⁻¹ * (affineGroupFunctor k H).map φ (gaugeElement g R))
    rw [map_mul, map_inv, CategoryTheory.Functor.map_comp_apply, mul_assoc, mul_inv_cancel_left])

/-- The section of the classifying prestack that they give. -/
def gaugedSection : animatedAlgebras k ⟶ (reducedClassifying k H).points :=
  SSet.Subcomplex.lift
    (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (gaugedFunctor g)) (𝟙 _))
    (by
      rintro d _ ⟨σ, rfl⟩
      rfl)

/-- It lies over its algebra. -/
theorem gaugedSection_proj : gaugedSection g ≫ (reducedClassifying k H).proj = 𝟙 _ :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The local system on `Spec k`. -/
def gaugedSystem : schemeDeRham (spectrum k) ⟶ reducedClassifying k H :=
  ObjectProperty.homMk (Over.homMk ((schemeDeRham (spectrum k)).proj ≫ gaugedSection g)
    (by rw [Category.assoc, gaugedSection_proj, Category.comp_id]))

/-- The local system is the section at the algebra of a point. -/
theorem points_gaugedSystem :
    Prestack.Hom.points (gaugedSystem g) = (schemeDeRham (spectrum k)).proj ≫ gaugedSection g :=
  rfl

/-- Its automorphism along an edge of algebras. -/
theorem edgeElement_gaugedSection (A : (animatedAlgebras k) _⦋1⦌) :
    edgeElement (SSet.yonedaEquiv.symm A ≫ gaugedSection g) = chainElement
      ((nerveMap (gaugedFunctor g)).app (op ⦋1⦌)
        ((animatedAlgebras.reducedPiZero k).app _ A)) := by
  refine congrArg chainElement ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
    ((SSet.yonedaEquiv_comp _ _).trans ?_))
  rw [Equiv.apply_symm_apply]
  rfl

/-- From a quotient of the ground field to another algebra it is `g⁻¹`. -/
theorem chainElement_gaugedFunctor (c : ComposableArrows (CommAlgCat.{u} k) 1)
    (h₀ : Function.Surjective (algebraMap k (c.obj 0)))
    (h₁ : ¬ Function.Surjective (algebraMap k (c.obj 1))) :
    chainElement ((nerveMap (gaugedFunctor g)).app (op ⦋1⦌) c) =
      ⟨c.obj 1, (pointAt g (c.obj 1))⁻¹⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (gaugeElement g (c.obj 1))⁻¹ * (affineGroupFunctor k H).map
    (show c.obj 0 ⟶ c.obj 1 from c.map' 0 1) (gaugeElement g (c.obj 0)) = _
  rw [gaugeElement, if_neg h₁, gaugeElement, if_pos h₀, map_one, mul_one]

/-- The variable is no constant. -/
theorem variable_sub_const_ne_zero (c : k) :
    (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 1) k) ≠ 0 := fun h => by
  have h' := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1)) h
  simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, eq_comm (a := (0 : Fin 1 →₀ ℕ))] at h'

variable [CharZero k]

variable (k) in
/-- The unit of the line, as an edge of dg algebras. -/
def lineEdge : (DGAlgebra k) _⦋1⦌ :=
  (algebraEdge (R := groundSemifree k) (S := polynomialDGAlgebra k 1)
    (unitMap (polynomialDGAlgebra k 1).1)).edge

variable (k) in
/-- The reduced algebras along it. -/
def lineChain : ComposableArrows (CommAlgCat.{u} k) 1 :=
  (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ (lineEdge k))

/-- The reduced algebra at its start is a quotient of the ground field. -/
theorem surjective_lineChain_zero :
    Function.Surjective (algebraMap k ((lineChain k).obj 0)) := by
  have h : (lineChain k).obj 0 = (CommAlgCat.nilradicalReduction k).obj
      (piZeroObj ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := by
    have e := (algebraEdge (R := groundSemifree k) (S := polynomialDGAlgebra k 1)
      (unitMap (polynomialDGAlgebra k 1).1)).src_eq
    rw [← e]
    rfl
  rw [h]
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := (bijective_algebraMap_piZeroObj_ground k).2 y
  exact ⟨c, rfl⟩

/-- Degree zero cycles of the line that vanish on the reduced components are nilpotent. -/
theorem isNilpotent_of_class_mem_nilradical
    (a : CommDGAlgCat.zeroCycles (simplexAlgebra (algebraVertex (polynomialDGAlgebra k 1))
      (0 : Fin 1)).1)
    (h : piZeroClass (algebraVertex (polynomialDGAlgebra k 1)) (0 : Fin 1) a ∈ nilradical _) :
    IsNilpotent (show MvPolynomial (Fin 1) k from a.1) := by
  obtain ⟨n, hn⟩ := mem_nilradical.1 h
  rw [← map_pow] at hn
  obtain ⟨b, hb, e⟩ := (piZeroClass_eq_zero_iff _ _ _).1 hn
  refine ⟨n, ?_⟩
  have h0 : b = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg one_ne_zero hb
  rw [h0, map_zero] at e
  exact e.symm

/-- The reduced algebra at its end is no quotient of the ground field. -/
theorem not_surjective_lineChain_one :
    ¬ Function.Surjective (algebraMap k ((lineChain k).obj 1)) := by
  have h : (lineChain k).obj 1 = (CommAlgCat.nilradicalReduction k).obj
      (piZeroObj ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) := by
    have e := (algebraEdge (R := groundSemifree k) (S := polynomialDGAlgebra k 1)
      (unitMap (polynomialDGAlgebra k 1).1)).tgt_eq
    rw [← e]
    rfl
  rw [h]
  intro hs
  let a : CommDGAlgCat.zeroCycles (simplexAlgebra (algebraVertex (polynomialDGAlgebra k 1))
      (0 : Fin 1)).1 :=
    ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 1) k), CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩
  obtain ⟨c, hc⟩ := hs (Ideal.Quotient.mk _ (piZeroClass _ _ a))
  have hm : piZeroClass (algebraVertex (polynomialDGAlgebra k 1)) (0 : Fin 1)
      (a - algebraMap k _ c) ∈ nilradical _ := by
    rw [map_sub, AlgHom.commutes]
    exact Ideal.Quotient.eq.1 hc.symm
  have hz := (isNilpotent_of_class_mem_nilradical _ hm).eq_zero
  exact variable_sub_const_ne_zero c hz

/-- It is not zero. -/
theorem nontrivial_lineChain_one : Nontrivial ((lineChain k).obj 1) := by
  refine not_subsingleton_iff_nontrivial.1 fun h => not_surjective_lineChain_one (k := k)
    fun x => ⟨0, Subsingleton.elim _ _⟩

omit [CharZero k] in
/-- Maps to `Spec k` over it are all equal. -/
theorem spectrum_hom_ext {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ spectrum k) : a = b :=
  Over.OverMorphism.ext (((Category.comp_id a.left).symm.trans (Over.w a)).trans
    ((Over.w b).symm.trans (Category.comp_id b.left)))

variable (k) in
/-- The tuple of the one point of `Spec k` over an algebra. -/
def onlyTuple (R : CommAlgCat.{u} k) : OperationTuple (spectrum k)
    ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart, R) :=
  ⟨fun _ => Over.homMk (testScheme R).hom (Category.comp_id _), fun _ _ h => absurd trivial h⟩

variable (k) in
/-- Its element. -/
abbrev onlyElement (R : CommAlgCat.{u} k) : (operationTupleFunctor (spectrum k)).Elements :=
  ⟨((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart, R), ⟨onlyTuple k R⟩⟩

omit [CharZero k] in
/-- A map of algebras keeps the only tuple. -/
theorem map_onlyTuple {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    (operationTupleFunctor (spectrum k)).map
      ((𝟙 _, φ) : ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart, R) ⟶ (_, S))
        ⟨onlyTuple k R⟩ = ⟨onlyTuple k S⟩ :=
  congrArg ULift.up (Subtype.ext (funext fun _ => spectrum_hom_ext _ _))

variable (k) in
/-- The point of `Spec k` over the algebras of a chain, as a chain of tuples. -/
def onlyTuples (c : ComposableArrows (CommAlgCat.{u} k) 1) :
    ComposableArrows (operationTupleFunctor (spectrum k)).Elements 1 :=
  ComposableArrows.mk₁ (X₀ := onlyElement k (c.obj 0))
    (X₁ := onlyElement k (c.obj 1)) ⟨_, map_onlyTuple (c.map' 0 1)⟩

omit [CharZero k] in
/-- They lie over the whole part and their algebras. -/
theorem onlyTuples_π (c : ComposableArrows (CommAlgCat.{u} k) 1) :
    ((nerve FactorisationOperation.{u + 1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (ComposableArrows.mk₀ ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart)) :
        ComposableArrows FactorisationOperation.{u + 1} 1).prod' c =
      (nerveMap (CategoryOfElements.π (operationTupleFunctor (spectrum k)))).app (op ⦋1⦌)
        (onlyTuples k c) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Prod.ext ((ComposableArrows.mk₀
    ((SubOperation.toOperation (π := FactorisationOperad.toFinPtd) (wholeVertex.{u} 0)).obj
      wholePart)).map_id (0 : Fin 1)) rfl

omit [CharZero k] in
/-- They lie over the reduced chains of an edge of animated algebras. -/
theorem onlyTuples_reduced (A : (animatedAlgebras k) _⦋1⦌) :
    (reducedChains (k := k)).app (op ⦋1⦌)
      (((nerve FactorisationOperation.{u + 1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart))),
          A) =
      (nerveMap (CategoryOfElements.π (operationTupleFunctor (spectrum k)))).app (op ⦋1⦌)
        (onlyTuples k ((animatedAlgebras.reducedPiZero k).app _ A)) :=
  onlyTuples_π _

variable (k) in
/-- These tuples over the edge. -/
def lineTupleEdge : (Δ[1] : SSet.{u + 1}) ⟶ (operationTuples (spectrum k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm (((nerve FactorisationOperation.{u + 1}).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (ComposableArrows.mk₀ ((SubOperation.toOperation (wholeVertex.{u} 0)).obj wholePart))),
      (toAnimated k).app _ (lineEdge k)))
    (SSet.yonedaEquiv.symm (onlyTuples k (lineChain k)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (onlyTuples_reduced ((toAnimated k).app _ (lineEdge k))))

/-- The edge of bundles over the part. -/
def linePart : (Δ[1] : SSet.{u + 1}) ⟶
    wholePartPoints (spectrum k) (reducedClassifying k H) 0 :=
  pullback.lift
    (SSet.yonedaEquiv.symm ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (ComposableArrows.mk₀ (wholePart : SubOperation FactorisationOperad.toFinPtd.{u + 1}
        (wholeVertex.{u} 0)))))
    (pullback.lift (lineTupleEdge k ≫ RepresentationObject.neighbourhoodRestriction
        (gaugedSystem g))
      (SSet.yonedaEquiv.symm (lineEdge k))
      (by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (lineTupleEdge k ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (RepresentationObject.neighbourhoodRestriction_hom _)).trans
            (Category.id_comp _)))).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans ?_
        exact (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ representationPoints.toOperation _ _)
          (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans
            (congrArg (lineTupleEdge k ≫ ·) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (RepresentationObject.neighbourhoodRestriction_hom _)).trans
                (Category.id_comp _))))))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ fst _ _) (pullback.lift_fst _ _ _))).symm
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      refine congrArg SSet.yonedaEquiv.symm ?_
      refine (NatTrans.naturality_apply (nerveMap (SubOperation.toOperation
        (π := FactorisationOperad.toFinPtd) (wholeVertex.{u} 0)))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _).trans ?_
      exact congrArg ((nerve FactorisationOperation.{u + 1}).map _) (ComposableArrows.ext₀ rfl))

omit [CharZero k] in
/-- The algebras of the marked point are those of the edge. -/
theorem linePart_algebra :
    linePart g ≫ pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
        operationIncidencePoint (spectrum k) ≫ (schemeDeRham (spectrum k)).proj =
      SSet.yonedaEquiv.symm ((toAnimated k).app _ (lineEdge k)) := by
  rw [operationIncidencePoint_proj]
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ (toAnimated k))
  refine (congrArg (linePart g ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ operationTuples.toAlgebras (spectrum k))
      (pointMark_hom (spectrum k) (reducedClassifying k H) 0 0)).trans
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.snd _ _ ≫ ·) pullback.condition)))))).trans ?_
  unfold linePart
  rw [pullback.lift_snd_assoc, pullback.lift_snd_assoc]

/-- **Along the edge the local system has the automorphism `g⁻¹`.** -/
theorem exists_edge_automorphism :
    edgeElement (linePart g ≫ pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
        operationIncidencePoint (spectrum k) ≫ Prestack.Hom.points (gaugedSystem g)) =
      ⟨(lineChain k).obj 1, (pointAt g ((lineChain k).obj 1))⁻¹⟩ := by
  have e : linePart g ≫ pointMark (spectrum k) (reducedClassifying k H) 0 0 ≫
      operationIncidencePoint (spectrum k) ≫ Prestack.Hom.points (gaugedSystem g) =
        SSet.yonedaEquiv.symm ((toAnimated k).app _ (lineEdge k)) ≫ gaugedSection g := by
    rw [points_gaugedSystem, ← linePart_algebra g]
    simp only [Category.assoc]
  refine (congrArg edgeElement e).trans ((edgeElement_gaugedSection g _).trans ?_)
  exact chainElement_gaugedFunctor g (lineChain k) surjective_lineChain_zero
    not_surjective_lineChain_one

/-- The multiplicative group over `ℚ` has a point that is `1` over no nonzero algebra, the
number two. -/
theorem exists_point_ne_one : ∃ g : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ,
    ∀ (R : CommAlgCat.{0} ℚ), Nontrivial R → pointAt g R ≠ 1 := by
  let φ : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
  refine ⟨HopfAlgebra.Points.ofAlgHom ℚ _ φ, fun R _ h => ?_⟩
  have h3 := congrArg (fun a : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R =>
    a.1.ofConv (AddMonoidAlgebra.single 1 1)) h
  change algebraMap ℚ R (φ (AddMonoidAlgebra.single 1 1)) =
    (1 : WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] R)).ofConv (AddMonoidAlgebra.single 1 1) at h3
  have hT : φ (AddMonoidAlgebra.single 1 1) = 2 :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)
  rw [hT] at h3
  simp [AlgHom.convOne_def] at h3

end LanglandsTheory.CentralWitness

end
