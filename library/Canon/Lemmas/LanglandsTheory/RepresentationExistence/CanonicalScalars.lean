import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointRings
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TupleClasses
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots

/-!
# The scalars of a frame

The only natural endomorphism of the identity of algebras over an infinite field is the identity,
so natural scalars at the trivial torsors are the canonical ones, and the scalars of a frame at a
dg point act through them on the value of a sheaf there.

## Main results

* `LanglandsTheory.eq_id_of_natural`;
* `LanglandsTheory.canonicalScalars_naturality`;
* `LanglandsTheory.isScalars_eq`, `LanglandsTheory.isScalars_frameScalars`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open SSet.Truncated (HomotopyCategory)

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- A natural family of endomorphisms of all algebras over an infinite field is the identity. -/
theorem eq_id_of_natural [Infinite k] (δ : ∀ R : CommAlgCat.{u} k, R ⟶ R)
    (h : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S), δ R ≫ f = f ≫ δ S) (R : CommAlgCat.{u} k) :
    δ R = 𝟙 R := by
  let P := CommAlgCat.of k (Polynomial k)
  let p : Polynomial k := (δ P).hom Polynomial.X
  have key : ∀ (S : CommAlgCat.{u} k) (s : S), (δ S).hom s = Polynomial.aeval s p := fun S s => by
    have e := ConcreteCategory.congr_hom
      (h (CommAlgCat.ofHom (Polynomial.aeval s : Polynomial k →ₐ[k] S) : P ⟶ S)) Polynomial.X
    exact (congrArg (δ S).hom (Polynomial.aeval_X (R := k) s).symm).trans e.symm
  have hp : p = Polynomial.X := Polynomial.funext fun a => by
    rw [Polynomial.eval_X, ← Polynomial.coe_aeval_eq_eval, ← key (CommAlgCat.of k k) a]
    exact (δ (CommAlgCat.of k k)).hom.commutes a
  refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
  rw [key, hp, Polynomial.aeval_X]
  rfl

/-- Arrows of the nerve under equal maps agree up to the names of their ends. -/
theorem homEquiv_map_congr {X : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    {F G : X ⟶ nerve D} (h : F = G) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map F) =
      eqToHom (congrArg (fun H => nerveEquiv (H.app (op ⦋0⦌) x)) h) ≫
        nerve.homEquiv (e.map G) ≫
          eqToHom (congrArg (fun H => nerveEquiv (H.app (op ⦋0⦌) y)) h.symm) := by
  subst h
  simp

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  (η : powerClassifying k H n ⟶ Y.obj)

/-- The algebra of a trivial torsor, in the ring of its point. -/
def canonicalScalars (o : PowerTorsor k H n) :
    o.base ⟶ pointRing (animatedAlgebras.piZero k) Y.proj
      (η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ o)) :=
  componentsAlgebraIso.inv.app o.base ≫ eqToHom (piZero_torsor (η := η) o).symm

/-- It is natural in the torsor. -/
theorem canonicalScalars_naturality {o o' : PowerTorsor k H n} (f : o ⟶ o') :
    canonicalScalars η o ≫
        pointMap (animatedAlgebras.piZero k) Y.proj ((nerve.edgeMk f).map η.left) =
      f.base ≫ canonicalScalars η o' := by
  let C := (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
    (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙ AlgebraPresheaf.toAlgebra k
  have h : η.left ≫ Y.proj ≫ animatedAlgebras.piZero k =
      nerveMap ((ClassicalPrestack.classifying (powerGroup k H n)).p ⋙ C) := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ animatedAlgebras.piZero k) (Over.w η)).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ofAlgebraFunctor_piZero).trans rfl)
  have e : pointMap (animatedAlgebras.piZero k) Y.proj ((nerve.edgeMk f).map η.left) =
      eqToHom (piZero_torsor (η := η) o) ≫ C.map f.base ≫
        eqToHom (piZero_torsor (η := η) o').symm := by
    refine (homEquiv_map_congr h (nerve.edgeMk f)).trans ?_
    exact congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _)
      (nerve.homEquiv_edgeMk_map_nerveMap f _)
  have key : ∀ {A A' B B' P P' : CommAlgCat.{u} k} (i : A ⟶ B) (i' : A' ⟶ B') (a : A ⟶ A')
      (g : B ⟶ B') (hP : B = P) (hP' : B' = P'), i ≫ g = a ≫ i' →
      (i ≫ eqToHom hP) ≫ eqToHom hP.symm ≫ g ≫ eqToHom hP' = a ≫ i' ≫ eqToHom hP' := by
    rintro A A' B B' P P' i i' a g rfl rfl hi
    simp [hi]
  exact (congrArg (canonicalScalars η o ≫ ·) e).trans
    (key _ _ _ _ (piZero_torsor (η := η) o).symm (piZero_torsor (η := η) o').symm
      (componentsAlgebraIso.inv.naturality f.base).symm)

variable [Algebra ℚ k] {η}

omit [Algebra ℚ k] in
/-- The map of a frame to the components goes through the ring of the point. -/
theorem toComponents_eq {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) :
    e.toComponents = canonicalScalars η e.torsor ≫
      pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫ eqToHom (piZero_dgPoint y) :=
  (Category.assoc _ _ _).symm

omit [Algebra ℚ k] in
/-- Over equal algebras a transported cycle is the cycle. -/
theorem degreeZeroCycles_eqToHom_heq {R S : CommDGAlgCat.{u} k} (h : R = S) (a : zeroCycles R) :
    ((degreeZeroCycles (k := k)).map (eqToHom h)).hom a ≍ a := by
  subst h
  exact heq_of_eq (by simp; rfl)

/-- A cycle with the component of an element of a frame has its class as scalar, through the ring
of the point. -/
theorem pairRing_eq_of_component {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    (e : TorsorFrame η y) (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
    (h : (Prestack.sheafPair E y).tuple = M) (r : e.torsor.base) (a : zeroCycles M.alg.1)
    (ha : (show (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 from
        π₀.mk (componentPoint (a := ⟨1⟩)
          (MvPolynomial.aeval fun _ => tupleCycle E y hM a : MvPolynomial (Fin 1) k →ₐ[k] _))) =
        e.toComponents.hom r) :
    pairRing h ((canonicalScalars η e.torsor ≫
        pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫
          (Prestack.sheafPointRing E y).hom).hom r) =
      toZeroHomology _
        (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a) := by
  let q := (canonicalScalars η e.torsor ≫
    pointMap (animatedAlgebras.piZero k) Y.proj e.edge).hom r
  let a₁ : zeroCycles (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1 := tupleCycle E y hM a
  have hq : q = Prestack.dgPoints.cycleComponent y a₁ := by
    refine eq_of_heq (HEq.trans ?_ (cast_heq _ _).symm)
    have ht : e.toComponents.hom r ≍ q := by
      have key : ∀ {A B C D : CommAlgCat.{u} k} (g : A ⟶ B) (g' : B ⟶ C) (hCD : C = D) (x : A),
          (g ≫ g' ≫ eqToHom hCD).hom x ≍ (g ≫ g').hom x := by
        rintro A B C D g g' rfl x
        simp
      exact (heq_of_eq (congrArg (fun φ => φ.hom r) (toComponents_eq e))).trans (key _ _ _ r)
    exact ht.symm.trans (heq_of_eq ha.symm)
  have hI : ((Prestack.sheafPointRing E y).hom.hom q) ≍
      toZeroHomology _ a₁ := by
    refine (Prestack.sheafPointRing_hom_heq E y q).trans (heq_of_eq ?_)
    rw [hq, AlgEquiv.symm_apply_eq, Prestack.dgPoints.pointRingEquiv_toZeroHomology]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : zeroCycles (Prestack.sheafPair E y).alg.1, a₀ ≍ a₁ :=
    ⟨cast (congrArg (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => (zeroCycles R.1 : Type u))
      (Prestack.alg_sheafPair E y).symm) a₁, cast_heq _ _⟩
  have h₀ : (Prestack.sheafPointRing E y).hom.hom q = toZeroHomology _ a₀ := by
    refine eq_of_heq (hI.trans ?_)
    have key : ∀ {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (_ : R = S)
        {x : zeroCycles R.1} {x' : zeroCycles S.1}, x ≍ x' →
        toZeroHomology R.1 x ≍ toZeroHomology S.1 x' := by
      rintro R S rfl x x' hx
      rw [eq_of_heq hx]
    exact key (Prestack.alg_sheafPair E y).symm ha₀.symm
  refine (congrArg (pairRing h) h₀).trans ?_
  exact pairRing_toZeroHomology h a₀ a (ha₀.trans (degreeZeroCycles_eqToHom_heq _ a))

/-- The scalars of a frame through the ring of the point. -/
def frameScalars {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k} (e : TorsorFrame η y)
    (h : (Prestack.sheafPair E y).tuple = M) :
    e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology :=
  (pairRing h).comp (canonicalScalars η e.torsor ≫
    pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫ (Prestack.sheafPointRing E y).hom).hom

/-- Every element of a frame has a cycle with its component, so these are scalars of the frame. -/
theorem isScalars_frameScalars {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    (e : TorsorFrame η y) (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
    (h : (Prestack.sheafPair E y).tuple = M) : e.IsScalars hM (frameScalars e h) := by
  refine fun r => ⟨?_, fun a ha => pairRing_eq_of_component e hM h r a ha⟩
  have hA : M.alg.1 = (simplexAlgebra y.1.2 0).1 := by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y E).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra E) _) y)
  obtain ⟨b, hb⟩ := surjective_piZeroClass y.1.2 0 (e.toComponents.hom r)
  obtain ⟨a, rfl⟩ : ∃ a, tupleCycle E y hM a = b := by
    refine ⟨((degreeZeroCycles (k := k)).map (eqToHom hA.symm)).hom b, eq_of_heq ?_⟩
    exact (degreeZeroCycles_eqToHom_heq _ _).trans (degreeZeroCycles_eqToHom_heq _ b)
  have ha := (piZeroClass_apply y.1.2 0 _).symm.trans hb
  exact ⟨a, ha, pairRing_eq_of_component e hM h r a ha⟩

/-- **The scalars of a frame** act through the ring of the point and the algebra of the value of
the sheaf there. -/
theorem isScalars_eq {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    (e : TorsorFrame η y) (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
    (h : (Prestack.sheafPair E y).tuple = M)
    (c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology)
    (hc : e.IsScalars hM c) (r : e.torsor.base) :
    c r = pairRing h ((canonicalScalars η e.torsor ≫
      pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫
        (Prestack.sheafPointRing E y).hom).hom r) := by
  obtain ⟨⟨a, ha, hca⟩, -⟩ := hc r
  exact hca.trans (pairRing_eq_of_component e hM h r a ha).symm

end LanglandsTheory

end
