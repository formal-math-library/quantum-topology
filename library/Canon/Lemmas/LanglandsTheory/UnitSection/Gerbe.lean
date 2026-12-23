import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.UnitSection.Lined
import Canon.Lemmas.LanglandsTheory.UnitSection.Point
import Canon.LanglandsStatement.SquareRootGerbe

/-!
# Roots of the trivial line over tuples as points of the Grassmannian

A square root of the trivial line at a tuple of points is a root of the chain of trivial bundles
over it.  So the gerbe of square roots of the trivial line on tuples maps to the Grassmannian with
roots, extending the unit section.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.UnitSection.tupleRootsGerbe`: roots of the trivial line on tuples.
* `LanglandsTheory.UnitSection.gerbeToGrassmannian`: the map to the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat HopfAlgebra DerivedGeometry
open scoped MonObj TensorProduct

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation

/-- The gerbe of square roots of the trivial line on tuples of `n + 1` points. -/
abbrev tupleRootsGerbe {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    ClassicalPrestack k :=
  squareRootGerbe (StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1)))))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

variable {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) (M : ModuleCat.{u} R)
  (q : M ⊗[R] M →ₗ[R] R) (hq : Function.Bijective q) (hM : Module.Invertible R M)

/-- The trivial chain over a tuple with a line whose square is the algebra. -/
abbrev linedUnitRooted : RootedChainPoint.{u, u + 1} k H X :=
  trivialLined hH (wholeIdentity.{u} n) x (disjoint_tuple x) q hq hM fun _ _ _ => not_isSplit

/-- The point of the Grassmannian of a line whose square is the algebra. -/
def linedPoint : RootedGrassmannianPoint k H X n where
  point := linedUnitRooted hH x M q hq hM
  operation_eq := rfl
  frame := lift (𝟙 _) 1
  frame_proj := lift_fst _ _

variable {S : CommAlgCat.{u} k} (g : R ⟶ S) (y : Fin (n + 1) → (testScheme S ⟶ X))
  (hy : ∀ i, y i = testHom g ≫ x i) (N : ModuleCat.{u} S) (q' : N ⊗[S] N →ₗ[S] S)
  (hq' : Function.Bijective q') (hN : Module.Invertible S N) (r : M →ₛₗ[g.hom.toRingHom] N)
  (hr₀ : Submodule.span S (Set.range r) = ⊤) (hr : ∀ a b, q' (r a ⊗ₜ r b) = g.hom (q (a ⊗ₜ b)))

/-- The morphism of points of a map of lines keeping the pairings. -/
def linedPointMap : linedPoint hH x M q hq hM ⟶ linedPoint hH y N q' hq' hN where
  hom := trivialLinedMap hH (wholeIdentity.{u} n) x (disjoint_tuple x) q hq
    (wholeIdentity.{u} n) y (disjoint_tuple y) q' hq' (unitChainMap x g y hy)
    (fun h a => let ⟨p, _, hp⟩ := exists_runPushMap hH _ h; ⟨p a, (hp a _).2 rfl⟩) r hr₀ hr
  operation_eq := rfl
  frame_eq := (unitPointMap hH x g y hy).frame_eq

/-- A morphism of lined points keeps the pairings. -/
theorem pairing_linedPoint {φ : linedPoint hH x M q hq hM ⟶ linedPoint hH y N q' hq' hN}
    {D D' : RootSet (wholeIdentity.{u} n)} (h : RootSet.IsComap φ.hom.chain.operation D D')
    (a b : M) :
    q' (φ.hom.root h a ⊗ₜ φ.hom.root h b) = φ.hom.chain.map.hom (q (a ⊗ₜ b)) :=
  pairing_of_hom hH (wholeIdentity.{u} n) x (disjoint_tuple x) q hq
    (wholeIdentity.{u} n) y (disjoint_tuple y) q' hq' φ.hom h a b

/-- A map of trivial bundles over the identity operation, with maps of a line to the roots keeping
the squares, gives a morphism from the point of that line. -/
theorem nonempty_linedPoint_hom {A : RootedGrassmannianPoint k H X n}
    (f : ChainPoint.Hom (unitPoint hH x).point.chain A.point.chain)
    (σ : R →+* A.point.chain.algebra) (hσ : σ = f.map.hom.toRingHom)
    (ho : f.operation = eqToHom ((unitPoint hH x).operation_eq.trans A.operation_eq.symm))
    (hf : A.frame ≫ (ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
        (n := ChainPoint.startNode (unitPoint hH x).isHecke) (n' := ChainPoint.startNode A.isHecke)
        (start_le_lift (unitPoint hH x).isHecke A.isHecke (unitPoint hH x).not_precedes
          f.operation)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom f (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ (unitPoint hH x).frame)
    (t : ∀ {D : RootSet (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)).operation}
      {E : RootSet A.point.chain.operation}, RootSet.IsComap f.operation D E →
        (M →ₛₗ[σ] A.point.root E))
    (ht₀ : ∀ {D E} (h : RootSet.IsComap f.operation D E),
      Submodule.span A.point.chain.algebra (Set.range (t h)) = ⊤)
    (ht : ∀ {D E} (h : RootSet.IsComap f.operation D E) (a b : M)
      (ω : (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)).RunDet D),
      runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D ω = q (a ⊗ₜ b) →
        ChainPoint.IsRunPushed f h ω (A.point.square E (t h a ⊗ₜ t h b))) :
    Nonempty (linedPoint hH x M q hq hM ⟶ A) := by
  subst hσ
  exact ⟨⟨linedHomTo (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x))
    (fun D => runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D)
    (fun D => runScalar_bijective hH (wholeIdentity.{u} n) x (disjoint_tuple x) D) q hq hM
    (fun _ _ _ => not_isSplit) f (fun h => t h) (fun h => ht₀ h) (fun h a b => ht h a b _
      (scalar_linedSquare (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)) _ _ q _ _)),
    ho, hf⟩⟩

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A surjection between invertible modules is bijective on squares. -/
theorem bijective_lift_square {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {b : M →ₗ[R] M →ₗ[R] R} (hM : Module.Invertible R M)
    (hb : Function.Surjective (TensorProduct.lift b)) :
    Function.Bijective (TensorProduct.lift b) :=
  Module.Invertible.bijective_of_surjective hb

/-- The point of a root of the trivial line on tuples. -/
abbrev gerbePoint (P : (tupleRootsGerbe X n).obj) : RootedGrassmannianPoint k H X n :=
  linedPoint hH (R := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj P.point)
    (fun i => P.point.2 ⟨i⟩) P.root (TensorProduct.lift P.square)
    (bijective_lift_square P.invertible P.square_surjective) P.invertible

/-- The morphism of points of a morphism of roots. -/
def gerbePointMap {P Q : (tupleRootsGerbe X n).obj} (m : P ⟶ Q) :
    gerbePoint hH P ⟶ gerbePoint hH Q :=
  linedPointMap hH (R := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj P.point)
    (S := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj Q.point)
    (fun i => P.point.2 ⟨i⟩) P.root (TensorProduct.lift P.square) _ _
    ((pointsStack X (ULift.{u} (Fin (n + 1)))).p.map m.point)
    (fun i => Q.point.2 ⟨i⟩) (fun i => (congrFun m.point.2 ⟨i⟩).symm) Q.root
    (TensorProduct.lift Q.square) _ _
    { toFun := m.root
      map_add' := m.root.map_add
      map_smul' := m.root_smul }
    m.span_range_root (fun a b => (TensorProduct.lift.tmul _ _).trans ((m.map_square a b).symm.trans
      (congrArg _ (TensorProduct.lift.tmul (f' := P.square) a b).symm)))

/-- A morphism of lined points is determined by its maps of chains and lines. -/
theorem gerbePointMap_ext {P Q : (tupleRootsGerbe X n).obj}
    {φ ψ : gerbePoint hH P ⟶ gerbePoint hH Q}
    (hc : φ.hom.chain = ψ.hom.chain)
    (hr : ∀ {D : RootSet (wholeIdentity.{u} n)} {D' : RootSet (wholeIdentity.{u} n)}
      (h : RootSet.IsComap φ.hom.chain.operation D D')
      (h' : RootSet.IsComap ψ.hom.chain.operation D D') (a : P.root),
      φ.hom.root h a = ψ.hom.root h' a) : φ = ψ :=
  RootedGrassmannianPoint.Hom.ext (RootedChainPoint.Hom.ext' hc fun h h' a => hr h h' a)

/-- **Roots of the trivial line on tuples as points of the Grassmannian.** -/
def gerbeToGrassmannian :
    (tupleRootsGerbe X n).toBasedCategory ⥤ᵇ (grassmannianGerbe k H X n).toBasedCategory where
  obj P := ⟨gerbePoint hH P, Grassmannian.hasBaseChanges_point hH _⟩
  map m := ObjectProperty.homMk (gerbePointMap hH m)
  map_id P := ObjectProperty.hom_ext _ (gerbePointMap_ext hH
    (congrArg (fun e => e.hom.chain) (unitPointMap_id hH (fun i => P.point.2 ⟨i⟩) _))
    fun {D D'} h h' a => by
      obtain rfl := rootSet_eq (n := n) D D'
      rfl)
  map_comp {P Q T} m m' := ObjectProperty.hom_ext _ (gerbePointMap_ext hH
    (congrArg (fun e => e.hom.chain) (unitPointMap_comp hH (fun i => P.point.2 ⟨i⟩) m.point.1
      (fun i => Q.point.2 ⟨i⟩) _ m'.point.1 (fun i => T.point.2 ⟨i⟩) _ _))
    fun {D D'} h h' a => by
      obtain rfl := rootSet_eq (n := n) D D'
      exact (RootedChainPoint.Hom.comp_root _ _ h' (RootSet.isComap_id_iff.2 rfl)
        (RootSet.isComap_id_iff.2 rfl) a).symm)
  w := rfl

end LanglandsTheory.UnitSection

end
