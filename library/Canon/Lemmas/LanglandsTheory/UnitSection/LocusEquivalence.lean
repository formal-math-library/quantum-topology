import Canon.Lemmas.LanglandsTheory.UnitSection.GerbeEquivalence
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial

/-!
# The sub-prestack of the unit locus is the gerbe of roots of the trivial line

The map from roots of the trivial line on tuples into the sub-prestack of the unit locus is an
equivalence of points over reduced algebras, and the unit section is its composite with the
section of the trivialisation.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.UnitSection.gerbeToLocus`: the map into the unit locus.

## Main results

* `LanglandsTheory.UnitSection.isEquivalence_inducedFunctor_gerbeToLocus`: it is an equivalence over
  reduced algebras.
* `LanglandsTheory.UnitSection.sqrtSection_comp_gerbeToGrassmannian`: through it the unit section is
  the section of the trivialisation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- The sub-prestack of the unit locus. -/
abbrev locusPrestack (k H : Type u) [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (n : ℕ) :
    ClassicalPrestack k :=
  restrictPoints (grassmannianGerbe k H X n)
    (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n)) Kashiwara.locusPoints_of_hom

/-- **Roots of the trivial line on tuples, into the unit locus.** -/
abbrev gerbeToLocus :
    (tupleRootsGerbe X n).toBasedCategory ⥤ᵇ (locusPrestack k H X n).toBasedCategory :=
  (UnitLocus.cutOut_unitLocus k H X n).toLocusPoints (gerbeToGrassmannian hH)
    fun P _ => gerbeToGrassmannian_mem_unitLocus hH P

/-- **Over reduced algebras it is an equivalence.** -/
theorem isEquivalence_inducedFunctor_gerbeToLocus (R : CommAlgCat.{u} k) [IsReduced R] :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (gerbeToLocus (X := X) (n := n) hH) R)).IsEquivalence :=
  (UnitLocus.cutOut_unitLocus k H X n).isEquivalence_inducedFunctor_toLocusPoints
    (gerbeToGrassmannian hH) (fun P _ => gerbeToGrassmannian_mem_unitLocus hH P)
    (fun P Q _ => bijective_map_gerbeToGrassmannian hH P Q)
    (fun b hb _ =>
      let ⟨P, ⟨f⟩⟩ := exists_gerbePoint_hom hH b.obj hb
      ⟨P, ⟨ObjectProperty.homMk f⟩⟩) R

/-- The trivialisation of the trivial line by itself. -/
abbrev selfTrivialisation (Z : ClassicalPrestack k) :
    StackLine.Iso (StackLine.trivial Z) (StackLine.trivial Z) where
  app _ := LinearEquiv.refl _ _
  naturality _ _ := rfl

/-- Lined points with equal pairings have equal morphisms. -/
theorem heq_linedPointMap {R S : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))
    {M : ModuleCat.{u} R} {q p : M ⊗[R] M →ₗ[R] R} (hqp : q = p) (hq : Function.Bijective q)
    (hp : Function.Bijective p) (hM : Module.Invertible R M) (g : R ⟶ S)
    (y : Fin (n + 1) → (testScheme S ⟶ X)) (hy : ∀ i, y i = testHom g ≫ x i)
    {N : ModuleCat.{u} S} {q' p' : N ⊗[S] N →ₗ[S] S} (hqp' : q' = p')
    (hq' : Function.Bijective q') (hp' : Function.Bijective p') (hN : Module.Invertible S N)
    (r : M →ₛₗ[g.hom.toRingHom] N) (hr₀ : Submodule.span S (Set.range r) = ⊤)
    (hr : ∀ a b, q' (r a ⊗ₜ r b) = g.hom (q (a ⊗ₜ b)))
    (hr' : ∀ a b, p' (r a ⊗ₜ r b) = g.hom (p (a ⊗ₜ b))) :
    HEq (linedPointMap hH x M q hq hM g y hy N q' hq' hN r hr₀ hr)
      (linedPointMap hH x M p hp hM g y hy N p' hp' hN r hr₀ hr') := by
  subst hqp hqp'
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- Multiplication, read through the identity, as a map on the tensor square. -/
theorem lift_mul_refl (R : CommAlgCat.{u} k) :
    TensorProduct.lift ((LinearMap.mul R R).compr₂ (LinearEquiv.refl R R).toLinearMap) =
      (TensorProduct.lid R R).toLinearMap :=
  TensorProduct.ext' fun c d => (TensorProduct.lift.tmul _ _).trans
    (TensorProduct.lid_tmul d c).symm

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsSmoothProjectiveCurve X.hom] in
/-- The line of a chain with multiplication as pairing gives its free roots. -/
theorem linedRooted_lid {Y : Over (Spec (CommRingCat.of k))} [IsProper Y.hom]
    (A : ChainPoint.{u, u + 1} Y (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (hq : Function.Bijective (TensorProduct.lid A.algebra A.algebra).toLinearMap)
    (hM : Module.Invertible A.algebra (ModuleCat.of A.algebra A.algebra))
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    linedRooted A s hs (M := ModuleCat.of A.algebra A.algebra)
        (TensorProduct.lid A.algebra A.algebra).toLinearMap hq hM hns =
      freeRooted A s hs hns :=
  rfl

omit [IsAlgClosed k] [CharZero k] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)] in
/-- Points with one chain with roots and one frame are equal. -/
theorem grassmannianPoint_ext {A B : RootedGrassmannianPoint k H X n} (h : A.point = B.point)
    (hf : HEq A.frame B.frame) : A = B := by
  obtain ⟨P, o, f, hp⟩ := A
  obtain ⟨P', o', f', hp'⟩ := B
  obtain rfl : P = P' := h
  obtain rfl : f = f' := eq_of_heq hf
  rfl

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsSmoothProjectiveCurve X.hom] in
/-- The map of lines of a map of chains, with multiplication as pairing, is that of free roots. -/
theorem linedRootedMap_lid {Y : Over (Spec (CommRingCat.of k))} [IsProper Y.hom]
    (A : ChainPoint.{u, u + 1} Y (hopfGroup k H))
    (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
    (hs : ∀ D, Function.Bijective (s D))
    (B : ChainPoint.{u, u + 1} Y (hopfGroup k H))
    (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
    (hs' : ∀ D, Function.Bijective (s' D))
    (hq : Function.Bijective (TensorProduct.lid A.algebra A.algebra).toLinearMap)
    (hq' : Function.Bijective (TensorProduct.lid B.algebra B.algebra).toLinearMap)
    (hM : Module.Invertible A.algebra (ModuleCat.of A.algebra A.algebra))
    (hN : Module.Invertible B.algebra (ModuleCat.of B.algebra B.algebra))
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hns' : ∀ D₁ D₂ D₃ : RootSet B.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω))
    (r : ModuleCat.of A.algebra A.algebra →ₛₗ[f.map.hom.toRingHom]
      ModuleCat.of B.algebra B.algebra) (hr : ∀ a, r a = f.map.hom a)
    (hr₀ : Submodule.span B.algebra (Set.range r) = ⊤)
    (hr' : ∀ a b, (TensorProduct.lid B.algebra B.algebra).toLinearMap (r a ⊗ₜ r b) =
      f.map.hom ((TensorProduct.lid A.algebra A.algebra).toLinearMap (a ⊗ₜ b))) :
    HEq (linedRootedMap A s hs (TensorProduct.lid A.algebra A.algebra).toLinearMap hq B s' hs'
        (TensorProduct.lid B.algebra B.algebra).toLinearMap hq' hM hns hN hns' f hpush hscalar r
        hr₀ hr')
      (freeRootedMap A s hs hns B s' hs' hns' f hpush hscalar) := by
  obtain rfl : r = { toFun := fun a => f.map.hom a
                     map_add' := map_add f.map.hom
                     map_smul' := map_mul f.map.hom } := LinearMap.ext hr
  rfl

omit [IsAlgClosed k] [CharZero k] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)] in
/-- Morphisms of equal points with one map of chains with roots are equal. -/
theorem heq_grassmannianHom {A A' B B' : RootedGrassmannianPoint k H X n} (hA : A = A')
    (hB : B = B')
    {φ : A ⟶ B} {ψ : A' ⟶ B'} (h : HEq φ.hom ψ.hom) : HEq φ ψ := by
  subst hA hB
  exact heq_of_eq (RootedGrassmannianPoint.Hom.ext (eq_of_heq h))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- Morphisms of the prestack with one map of points are equal. -/
theorem heq_homMk {A A' B B' : (grassmannianGerbe k H X n).obj} (hA : A = A') (hB : B = B')
    {φ : A ⟶ B} {ψ : A' ⟶ B'} (h : HEq φ.hom ψ.hom) : HEq φ ψ := by
  subst hA hB
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

/-- The point of a tuple with multiplication as pairing is the unit point. -/
theorem linedPoint_eq_unitPoint {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))
    (q : ModuleCat.of R R ⊗[R] ModuleCat.of R R →ₗ[R] R) (hq : Function.Bijective q)
    (hM : Module.Invertible R (ModuleCat.of R R))
    (h : q = (TensorProduct.lid R R).toLinearMap) :
    linedPoint hH x (ModuleCat.of R R) q hq hM = unitPoint hH x := by
  subst h
  refine grassmannianPoint_ext ?_ ?_
  · exact (linedRooted_lid (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x))
          (fun D => runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D)
          (fun D => runScalar_bijective hH (wholeIdentity.{u} n) x (disjoint_tuple x) D) hq hM
          (fun _ _ _ => not_isSplit))
  · exact HEq.refl _

/-- The morphism of lines, with multiplication as pairing, is the base change of unit points. -/
theorem linedPointMap_lid {R S : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))
    (hq : Function.Bijective (TensorProduct.lid R R).toLinearMap)
    (hM : Module.Invertible R (ModuleCat.of R R)) (g : R ⟶ S)
    (y : Fin (n + 1) → (testScheme S ⟶ X)) (hy : ∀ i, y i = testHom g ≫ x i)
    (hq' : Function.Bijective (TensorProduct.lid S S).toLinearMap)
    (hN : Module.Invertible S (ModuleCat.of S S))
    (r : ModuleCat.of R R →ₛₗ[g.hom.toRingHom] ModuleCat.of S S) (hr : ∀ a, r a = g.hom a)
    (hr₀ : Submodule.span S (Set.range r) = ⊤)
    (hr' : ∀ a b, (TensorProduct.lid S S).toLinearMap (r a ⊗ₜ r b) =
      g.hom ((TensorProduct.lid R R).toLinearMap (a ⊗ₜ b))) :
    HEq (linedPointMap hH x (ModuleCat.of R R) (TensorProduct.lid R R).toLinearMap hq hM g y hy
        (ModuleCat.of S S) (TensorProduct.lid S S).toLinearMap hq' hN r hr₀ hr')
      (unitPointMap hH x g y hy) := by
  refine heq_grassmannianHom (linedPoint_eq_unitPoint hH x _ hq hM rfl)
    (linedPoint_eq_unitPoint hH y _ hq' hN rfl) ?_
  exact linedRootedMap_lid (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x))
    (fun D => runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D)
    (fun D => runScalar_bijective hH (wholeIdentity.{u} n) x (disjoint_tuple x) D)
    (trivialChain H (wholeIdentity.{u} n) y (disjoint_tuple y))
    (fun D => runScalar H (wholeIdentity.{u} n) y (disjoint_tuple y) D)
    (fun D => runScalar_bijective hH (wholeIdentity.{u} n) y (disjoint_tuple y) D) hq hq' hM hN
    (fun _ _ _ => not_isSplit) (fun _ _ _ => not_isSplit) (unitChainMap x g y hy)
    (fun h a => let ⟨p, _, hp⟩ := exists_runPushMap hH _ h; ⟨p a, (hp a _).2 rfl⟩)
    (fun h _ _ hω => runScalar_of_isRunPushed hH (wholeIdentity.{u} n) x (disjoint_tuple x)
      (wholeIdentity.{u} n) y (disjoint_tuple y) (unitChainMap x g y hy) h hω) r hr hr₀ hr'

/-- With multiplication as pairings, a morphism of lines is the base change of unit points. -/
theorem heq_linedPointMap_unitPointMap {R S : CommAlgCat.{u} k}
    (x : Fin (n + 1) → (testScheme R ⟶ X)) {q : ModuleCat.of R R ⊗[R] ModuleCat.of R R →ₗ[R] R}
    (hqp : q = (TensorProduct.lid R R).toLinearMap) (hq : Function.Bijective q)
    (hM : Module.Invertible R (ModuleCat.of R R)) (g : R ⟶ S)
    (y : Fin (n + 1) → (testScheme S ⟶ X)) (hy : ∀ i, y i = testHom g ≫ x i)
    {q' : ModuleCat.of S S ⊗[S] ModuleCat.of S S →ₗ[S] S}
    (hqp' : q' = (TensorProduct.lid S S).toLinearMap) (hq' : Function.Bijective q')
    (hN : Module.Invertible S (ModuleCat.of S S))
    (r : ModuleCat.of R R →ₛₗ[g.hom.toRingHom] ModuleCat.of S S) (hr : ∀ a, r a = g.hom a)
    (hr₀ : Submodule.span S (Set.range r) = ⊤)
    (hr' : ∀ a b, q' (r a ⊗ₜ r b) = g.hom (q (a ⊗ₜ b))) :
    HEq (linedPointMap hH x (ModuleCat.of R R) q hq hM g y hy
        (ModuleCat.of S S) q' hq' hN r hr₀ hr')
      (unitPointMap hH x g y hy) := by
  subst hqp hqp'
  exact linedPointMap_lid hH x hq hM g y hy hq' hN r hr hr₀ hr'

/-- **The unit section is the section of the trivialisation, into the Grassmannian.** -/
theorem sqrtSection_comp_gerbeToGrassmannian :
    ((sqrtSection (selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1)))))).comp
        (gerbeToGrassmannian hH)).toFunctor = (unitSection (X := X) (n := n) hH).toFunctor := by
  have hobj : ∀ a, gerbePoint hH (sqrtSectionPoint (selfTrivialisation _) a) =
      unitPoint hH (fun i => a.2 ⟨i⟩) := fun a =>
    linedPoint_eq_unitPoint hH (R := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj a)
      (fun i => a.2 ⟨i⟩) _ _ _ (lift_mul_refl _)
  refine CategoryTheory.Functor.hext (fun a => ObjectProperty.FullSubcategory.ext (hobj a))
    fun a b f => heq_homMk (ObjectProperty.FullSubcategory.ext (hobj a))
      (ObjectProperty.FullSubcategory.ext (hobj b)) ?_
  exact heq_linedPointMap_unitPointMap hH (R := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj a)
    (S := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj b) _ (lift_mul_refl _) _ _ _ _ _
    (lift_mul_refl _) _ _ _ (fun _ => rfl) _ _

end LanglandsTheory.UnitSection

end
