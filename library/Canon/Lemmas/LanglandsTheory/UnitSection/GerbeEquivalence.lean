import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack
import Canon.Lemmas.LanglandsTheory.UnitLocus.Rigid
import Canon.Lemmas.LanglandsTheory.UnitSection.Gerbe
import Canon.Lemmas.LanglandsTheory.UnitSection.Locus

/-!
# The unit locus is the gerbe of roots of the trivial line on tuples

The map from roots of the trivial line on tuples to the Grassmannian lands in the unit locus, is
fully faithful, and reaches every point of it: a point with trivial modification has the chain of
trivial bundles of its tuple, and its root is a root of the trivial line.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitSection.bijective_map_gerbeToGrassmannian`: fully faithful.
* `LanglandsTheory.UnitSection.exists_gerbePoint_hom`: every point of the unit locus is reached.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra DerivedGeometry
open scoped TensorProduct

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- A point of a root has trivial modification. -/
theorem isTrivialModification_gerbePoint (P : (tupleRootsGerbe X n).obj) :
    UnitLocus.IsTrivialModification (gerbePoint hH P) :=
  isTrivialModification_unitPoint hH (R := (pointsStack X (ULift.{u} (Fin (n + 1)))).p.obj P.point)
    fun i => P.point.2 ⟨i⟩

/-- The map lands in the unit locus. -/
theorem gerbeToGrassmannian_mem_unitLocus (P : (tupleRootsGerbe X n).obj) :
    (gerbeToGrassmannian hH).obj P ∈ UnitLocus.unitLocus k H X n :=
  isTrivialModification_gerbePoint hH P

/-- There is a run of steps over the identity of a colour of Hecke kind. -/
theorem nonempty_rootSet_wholeIdentity : Nonempty (RootSet (wholeIdentity.{u} n)) :=
  ⟨{ carrier := Set.univ
     subset_heckeInputs := fun a _ =>
      ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) a 0)⟩
     nonempty := ⟨(0 : Fin 1), trivial⟩
     mem_of_between := fun _ _ _ _ => trivial }⟩

/-- **The map from roots of the trivial line is fully faithful.** -/
theorem bijective_map_gerbeToGrassmannian (P Q : (tupleRootsGerbe X n).obj) :
    Function.Bijective ((gerbeToGrassmannian hH).map :
      (P ⟶ Q) → ((gerbeToGrassmannian hH).obj P ⟶ (gerbeToGrassmannian hH).obj Q)) := by
  obtain ⟨D⟩ := nonempty_rootSet_wholeIdentity (n := n)
  have hD : RootSet.IsComap (𝟙 (wholeIdentity.{u} n)) D D := RootSet.isComap_id_iff.2 rfl
  refine ⟨fun m m' e => ?_, fun φ => ?_⟩
  · have e' : gerbePointMap hH m = gerbePointMap hH m' := congrArg (fun f => f.hom) e
    refine SquareRootPoint.Hom.ext (CategoryOfElements.ext _ _ _
      (congrArg (fun f : gerbePoint hH P ⟶ gerbePoint hH Q => f.hom.chain.map) e'))
      (AddMonoidHom.ext fun a => ?_)
    have := congrArg (fun f : gerbePoint hH P ⟶ gerbePoint hH Q =>
      ∃ h : RootSet.IsComap f.hom.chain.operation D D, f.hom.root h a = m.root a) e'
    obtain ⟨_, h⟩ := this.mp ⟨hD, rfl⟩
    exact h.symm
  let φ' : gerbePoint hH P ⟶ gerbePoint hH Q := φ.hom
  have ho : φ'.hom.chain.operation = 𝟙 (wholeIdentity.{u} n) := φ'.operation_eq
  have hD' : RootSet.IsComap φ'.hom.chain.operation D D := ho ▸ hD
  have hpt : ∀ i : Fin (n + 1), Q.point.2 ⟨i⟩ = testHom φ'.hom.chain.map ≫ P.point.2 ⟨i⟩ :=
    fun i => (φ'.hom.chain.points_eq i).trans (congrArg (fun j => testHom _ ≫ P.point.2 ⟨j⟩)
      ((congrArg (labelMap · i) ho).trans (labelMap_id (ρ := wholeIdentity.{u} n) i)))
  let pt : P.point ⟶ Q.point :=
    ⟨φ'.hom.chain.map, (funext fun i : ULift.{u} (Fin (n + 1)) => hpt i.down).symm⟩
  have hr : ∀ a b : P.root,
      TensorProduct.lift Q.square (φ'.hom.root hD' a ⊗ₜ φ'.hom.root hD' b) =
        φ'.hom.chain.map.hom (TensorProduct.lift P.square (a ⊗ₜ b)) :=
    fun a b => pairing_linedPoint hH _ _ _ _ _ _ _ _ _ _ (φ := φ') hD' a b
  let m : P ⟶ Q :=
    { point := pt
      root := (φ'.hom.root hD').toAddMonoidHom
      root_smul := fun c a => (φ'.hom.root hD').map_smulₛₗ c a
      span_range_root := φ'.hom.span_root hD'
      map_square := fun a b =>
        ((TensorProduct.lift.tmul _ _).symm.trans ((hr a b).trans
          (congrArg _ (TensorProduct.lift.tmul (f' := P.square) a b)))).symm }
  refine ⟨m, ObjectProperty.hom_ext _ (gerbePointMap_ext hH
    (UnitLocus.chain_eq_of_map_eq (isTrivialModification_gerbePoint hH Q) _ φ' rfl)
    fun {E E'} h h' a => ?_)⟩
  obtain rfl := rootSet_eq (n := n) E D
  obtain rfl := rootSet_eq (n := n) E' E
  rfl

/-- A semilinear map out of a free rank one module whose image spans an invertible module turns
every module identified with the target into one identified with the ring. -/
theorem exists_scalar_of_span {R R' : Type*} [CommRing R] [CommRing R'] {M N T : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] [AddCommGroup T] [Module R' T]
    (σ : R →+* R') (p : M →ₛₗ[σ] N) (hspan : Submodule.span R' (Set.range p) = ⊤)
    (hN : Module.Invertible R' N) (s : M →ₗ[R] R) (hs : Function.Bijective s) (sq : T →ₗ[R'] N)
    (hsq : Function.Bijective sq) :
    ∃ q : T →ₗ[R'] R', Function.Bijective q ∧ ∀ z ω, σ (s ω) = q z → sq z = p ω := by
  obtain ⟨m, hm⟩ := hs.2 1
  have hp : ∀ ω, p ω = σ (s ω) • p m := fun ω => by
    have : ω = s ω • m := hs.1 (by rw [map_smul, hm, smul_eq_mul, mul_one])
    conv_lhs => rw [this, map_smulₛₗ]
  let l : R' →ₗ[R'] N := LinearMap.toSpanSingleton R' N (p m)
  have hl : Function.Surjective l := LinearMap.range_eq_top.1 (top_unique (hspan.ge.trans
    (Submodule.span_le.2 fun _ ⟨ω, hω⟩ => ⟨σ (s ω), (hp ω).symm.trans hω⟩)))
  let e := LinearEquiv.ofBijective l (Module.Invertible.bijective_of_surjective hl)
  refine ⟨e.symm.toLinearMap ∘ₗ sq, e.symm.bijective.comp hsq, fun z ω hω => ?_⟩
  rw [hp ω, hω]
  exact (e.apply_symm_apply _).symm

include hH in
/-- The roots of a chain receiving a map from trivial bundles pair into the algebra: the scalar
of the run pushed to a square. -/
theorem exists_pairing {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))
    (f : ChainPoint.Hom (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)) C)
    {D : RootSet (wholeIdentity.{u} n)}
    {E : RootSet C.operation} (h : RootSet.IsComap f.operation D E) {M : ModuleCat.{u} C.algebra}
    (sq : C.SquareMap E M) (hsq : Function.Bijective sq) :
    ∃ q : M ⊗[C.algebra] M →ₗ[C.algebra] C.algebra, Function.Bijective q ∧ ∀ z ω,
      f.map.hom (runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D ω) = q z →
        ChainPoint.IsRunPushed f h ω (sq z) := by
  obtain ⟨p, hspan, hp⟩ := exists_runPushMap hH f h
  obtain ⟨q, hq, hq'⟩ := exists_scalar_of_span f.map.hom.toRingHom p hspan
    (LanglandsSpectral.invertible_runDet_chainPoint hH C E)
    (runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D)
    (runScalar_bijective hH (wholeIdentity.{u} n) x (disjoint_tuple x) D) sq hsq
  exact ⟨q, hq, fun z ω hω => (hp _ _).2 (hq' z ω hω)⟩

/-- The root of the trivial line of a line with a perfect pairing over a tuple. -/
def pairingRoot {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) (M : ModuleCat.{u} R)
    (q : M ⊗[R] M →ₗ[R] R) (hq : Function.Bijective q) (hM : Module.Invertible R M) :
    SquareRootPoint (StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1))))) where
  point := ⟨R, fun i => x i.down⟩
  root := M
  invertible := hM
  square := (TensorProduct.curry q : M →ₗ[R] M →ₗ[R] R)
  square_surjective := fun c => by
    obtain ⟨z, hz⟩ := hq.2 c
    exact ⟨z, (LinearMap.congr_fun (TensorProduct.ext' (g := TensorProduct.lift
      (TensorProduct.curry q)) (h := q) fun a b => TensorProduct.lift.tmul _ _) z).trans hz⟩

/-- A point receiving one with a line receives that of its root. -/
theorem exists_gerbePoint_hom_of_linedPoint {A : RootedGrassmannianPoint k H X n}
    {R : CommAlgCat.{u} k}
    (x : Fin (n + 1) → (testScheme R ⟶ X)) (M : ModuleCat.{u} R) (q : M ⊗[R] M →ₗ[R] R)
    (hq : Function.Bijective q) (hM : Module.Invertible R M)
    (h : Nonempty (linedPoint hH x M q hq hM ⟶ A)) :
    ∃ P : (tupleRootsGerbe X n).obj, Nonempty (gerbePoint hH P ⟶ A) := by
  refine ⟨pairingRoot x M q hq hM, ?_⟩
  have key : ∀ (q' : M ⊗[R] M →ₗ[R] R) (hq' : Function.Bijective q'), q' = q →
      Nonempty (linedPoint hH x M q' hq' hM ⟶ A) := by
    rintro _ _ rfl
    exact h
  exact key _ _ (TensorProduct.ext' fun a b => TensorProduct.lift.tmul _ _)

include hH in
/-- **Every point of the unit locus is reached by a root of the trivial line.** -/
theorem exists_gerbePoint_hom (A : RootedGrassmannianPoint k H X n)
    (hA : UnitLocus.IsTrivialModification A) :
    ∃ P : (tupleRootsGerbe X n).obj, Nonempty (gerbePoint hH P ⟶ A) := by
  let x : Fin (n + 1) → (testScheme A.point.chain.algebra ⟶ X) := fun i =>
    A.point.chain.points (labelMap (eqToHom A.operation_eq) i)
  let U := unitPoint hH x
  have hp : ∀ j, A.point.chain.points j = testHom (𝟙 _) ≫ U.point.chain.points
      (labelMap (eqToHom (U.operation_eq.trans A.operation_eq.symm)) j) := fun j => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    refine congrArg A.point.chain.points ?_
    refine (labelMap_id j).symm.trans (Eq.trans ?_ (labelMap_comp _ j))
    exact congrArg (labelMap · j) ((eqToHom_refl _ rfl).symm.trans (eqToHom_trans _ _).symm)
  obtain ⟨f, ho, hg, hf⟩ := UnitLocus.exists_chainHom_of_isTrivialModification (A := U) (B := A)
    (𝟙 A.point.chain.algebra) hp (isTrivialModification_unitPoint hH x) hA
  have hgc : ∀ c : A.point.chain.algebra, f.map.hom.toRingHom c = c := fun c =>
    congrArg (fun g => g.hom c) hg
  obtain ⟨E⟩ : Nonempty (RootSet A.point.chain.operation) :=
    A.operation_eq.symm ▸ nonempty_rootSet_wholeIdentity
  let D := RootSet.comap f.operation E
  have h₀ : RootSet.IsComap f.operation D E := RootSet.isComap_comap _ _
  obtain ⟨q, hq, hq'⟩ := exists_pairing hH x f h₀ (A.point.square E)
    (A.point.square_bijective E)
  let σ : A.point.chain.algebra →+* A.point.chain.algebra := f.map.hom.toRingHom
  have key : ∀ {D' : RootSet (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)).operation}
      {E' : RootSet A.point.chain.operation} (h : RootSet.IsComap f.operation D' E'),
      ∃ r : A.point.root E →ₛₗ[σ] A.point.root E',
        Submodule.span A.point.chain.algebra (Set.range r) = ⊤ ∧
          ∀ a b (ω : (trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)).RunDet D'),
            runScalar H (wholeIdentity.{u} n) x (disjoint_tuple x) D' ω = q (a ⊗ₜ b) →
              ChainPoint.IsRunPushed f h ω (A.point.square E' (r a ⊗ₜ r b)) := fun {D' E'} h => by
    obtain rfl : E' = E := (TrivialGroupChain.subsingleton_rootSet A).elim _ _
    obtain rfl : D' = D := rootSet_eq _ _
    exact ⟨{ toFun := fun a => a
             map_add' := fun _ _ => rfl
             map_smul' := fun c a => congrArg (· • a) (hgc c).symm },
      top_unique fun a _ => Submodule.subset_span ⟨a, rfl⟩,
      fun a b ω hω => hq' (a ⊗ₜ b) ω ((hgc _).trans hω)⟩
  choose r hr₀ hr using @key
  exact exists_gerbePoint_hom_of_linedPoint hH x (A.point.root E) q hq (A.point.invertible E)
    (nonempty_linedPoint_hom hH x (A.point.root E) q hq (A.point.invertible E) f σ rfl ho hf
      (fun h => r h) (fun h => hr₀ h) fun h => hr h)

end LanglandsTheory.UnitSection

end
