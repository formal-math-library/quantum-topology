import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleLoci
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalTruncation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartCover
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.Proofs.Cover
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackAtlas
import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Functions on the stack of a quasi-affine scheme

The global functions with affine basic opens of a quasi-affine scheme are functions on the points
of its stack; their loci among the classical points are affine and cover the points with values
in fields.

See more: Stacks Project, Tag 01QE.

## Main results

* `LanglandsSpectral.exists_functions_schemeStack`: the functions.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.PerfectStacks DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

/-- A point of a scheme lands in the basic open of a function exactly where the function is a
unit. -/
theorem range_subset_basicOpen_iff {R : CommRingCat.{u}} {X : Scheme.{u}}
    (g : AlgebraicGeometry.Spec R ⟶ X) (h : Γ(X, ⊤)) :
    Set.range g ⊆ (X.basicOpen h : Set X) ↔
      IsUnit ((Scheme.ΓSpecIso R).hom (g.appTop h)) := by
  have hq : ∀ q, g q ∈ X.basicOpen h ↔
      (Scheme.ΓSpecIso R).hom (g.appTop h) ∉ q.asIdeal := fun q => by
    rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
    rfl
  refine ⟨fun H => by_contra fun hu => ?_, ?_⟩
  · obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
    exact (hq ⟨m, hm.isPrime⟩).1 (H ⟨_, rfl⟩) hmem
  · rintro hu _ ⟨q, rfl⟩
    exact (hq q).2 fun hmem => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

/-- The value of a function at a point is carried along maps of points. -/
theorem appTop_value_map {R S : CommRingCat.{u}} {X : Scheme.{u}} (φ : R ⟶ S)
    {g : AlgebraicGeometry.Spec R ⟶ X} {g' : AlgebraicGeometry.Spec S ⟶ X}
    (hg : AlgebraicGeometry.Spec.map φ ≫ g = g') (h : Γ(X, ⊤)) :
    φ ((Scheme.ΓSpecIso R).hom (g.appTop h)) = (Scheme.ΓSpecIso S).hom (g'.appTop h) := by
  subst hg
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) (g.appTop h)).symm

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  {η : (schemeOrdinaryPoints k).obj X ⟶ W.obj}
  (hη : IsUniversalMapTo IsDerivedStack η)

include hη in
/-- **The classical points over an affine open are affine.** -/
theorem isAffineSubprestack_classical_pointLocus
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) W.proj x)) ⟶ X}
    (c : ∀ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      pointRing (animatedAlgebras.piZero k) W.proj
        (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)
    (hs : ∀ x y (d : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) W.proj d).op ≫ s x = s y)
    (hc : ∀ {t t' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (f : t ⟶ t'),
      pointMap (animatedAlgebras.piZero k) W.proj ((nerve.edgeMk f).map η.left) ≫ (c t').hom =
        (c t).hom ≫ f.1)
    (hst : ∀ t, s (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) =
      (algSpec _).map (c t).inv.op ≫ t.2)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsAffineSubprestack {y : (classicalDGPoints W : SSet.{u + 1}) _⦋0⦌ |
      y.1.1.1 ∈ pointLocus s (U : Set X.left)} := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  obtain ⟨B, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq (S := X) hU
  obtain ⟨h, hinit⟩ := isStronglyInitial_image_of_isOpenImmersion hη c hs hc hst j
  set x := η.left.app (op ⦋0⦌) (nerveEquiv.symm
    (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk B j))
  have hP := isZariskiOpen_pointLocus hs U
  rw [← hrange] at hP ⊢
  set P := pointLocus s (Set.range j.left)
  have hx : W.proj.app _ x ∈ discreteAnimatedObjects k :=
    Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) _) _)
      (ofAlgebraFunctor_mem_discreteAnimatedObjects k _)
  obtain ⟨t, a, ha⟩ := exists_classicalDGPoint hT x
  have hinv := isInvertibleEdge_of_isIso_pointMap a hx (classicalUnderlying_mem_discrete t) ha
  have hxP := (vertex_mem_fullSubcomplex_iff _).1 h
  have htP : t.1.1.1 ∈ P := hP.mem_of_edge a hxP
  let aF : SSet.Edge (X := (InfinityCat.fullSubcomplex W.points P : SSet.{u + 1})) ⟨x, h⟩
      ⟨t.1.1.1, (vertex_mem_fullSubcomplex_iff _).2 htP⟩ :=
    Edge.mk ⟨a.edge, mem_fullSubcomplex_of_edge a hxP htP⟩ (Subtype.ext a.src_eq)
      (Subtype.ext a.tgt_eq)
  have : Quasicategory (InfinityCat.fullSubcomplex W.points P : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex P
  have haF : IsInvertibleEdge aF :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' aF.edge) rfl (isInvertibleEdge_fullSubcomplex
      aF.edge (isInvertibleEdge_of_edge_eq (f := a) rfl hinv))
  obtain ⟨J⟩ := haF.nonempty_invStruct
  obtain ⟨hm, hs'⟩ := isStronglyInitial_dgPoints_of_open hT hP
    ((vertex_mem_fullSubcomplex_iff _).2 htP) (hinit.of_invStruct J)
  refine ⟨⟨t, (vertex_mem_fullSubcomplex_iff _).2 htP⟩, ?_⟩
  intro n σ hσ
  let Q : Set ((dgPoints W : SSet.{u + 1}) _⦋0⦌) := {z | z.1.1 ∈ P}
  let σ' : (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex (dgPoints W : SSet.{u + 1}) Q : SSet.{u + 1}) :=
    Subcomplex.lift (σ ≫ Subcomplex.ι _ ≫ (classicalDGPoints W).ι)
      (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2)
  obtain ⟨τ, hτ⟩ := hs' n σ' (Subtype.ext (congrArg (fun z => z.1.1) hσ))
  have hmem : ∀ v, (τ.app (op ⦋0⦌) v).1 ∈
      {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌ | ∀ i : ℤ, i ≠ 0 →
        (DGModule.self (algebraOf ((dgPoints.algebra W).app _ y)).1.obj).HomologyVanishes i} :=
    fun v => by
    have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ]
    rw [show τ.app _ v = σ'.app (op ⦋0⦌) ⟨v, hv⟩ from
      ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨v, hv⟩]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app (op ⦋0⦌) ⟨v, hv⟩).1.2
  refine ⟨Subcomplex.lift (Subcomplex.lift (τ ≫ Subcomplex.ι _)
      (range_le_fullSubcomplex _ hmem))
    (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1 (τ.app _ v).2), ?_⟩
  ext d v
  exact Subtype.ext (Subtype.ext
    (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hτ d) v) :))

variable (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))

include hη hcl in
/-- **Functions on the stack of a quasi-affine scheme with affine loci covering the field
points.** -/
theorem exists_functions_schemeStack [X.left.IsQuasiAffine] :
    ∃ (J : Type (u + 1)) (f : J → ∀ y : (dgPoints W : SSet.{u + 1}) _⦋0⦌, schemeRing y),
      (∀ j {y z : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y.1.1 z.1.1),
        edgeRes e (f j y) = f j z) ∧
      (∀ j, IsAffineSubprestack
        {y : (classicalDGPoints W : SSet.{u + 1}) _⦋0⦌ | IsUnit (f j y.1)}) ∧
      ∀ y : (classicalDGPoints W : SSet.{u + 1}) _⦋0⦌,
        IsField (algebraOf ((classicalDGPoints.algebra W).app _ y)).1.zeroHomology →
          ∃ j, IsUnit (f j y.1) := by
  obtain ⟨s, c, hs, hc, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  let r := fun (h : Γ(X.left, ⊤)) (x : W.points _⦋0⦌) =>
    (Scheme.ΓSpecIso (CommRingCat.of (pointRing (animatedAlgebras.piZero k) W.proj x))).hom
      ((s x).left.appTop h)
  let f := fun (j : ULift.{u + 1} {h : Γ(X.left, ⊤) // IsAffineOpen (X.left.basicOpen h)})
    (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) => (dgPoints.piZeroEquiv y).symm (r j.down.1 y.1.1)
  have hunit : ∀ j y, IsUnit (f j y) ↔
      y.1.1 ∈ pointLocus s (X.left.basicOpen j.down.1 : Set X.left) := fun j y =>
    (MulEquiv.isUnit_map _).trans (range_subset_basicOpen_iff _ _).symm
  refine ⟨_, f, fun j {y z} e => ?_, fun j => ?_, fun y hy => ?_⟩
  · rw [edgeRes_apply]
    refine congrArg (dgPoints.piZeroEquiv z).symm ?_
    rw [AlgEquiv.apply_symm_apply]
    exact appTop_value_map (CommRingCat.ofHom
      (pointMap (animatedAlgebras.piZero k) W.proj e).hom.toRingHom)
      (congrArg CommaMorphism.left (hs _ _ e)) j.down.1
  · have heq : {y : (classicalDGPoints W : SSet.{u + 1}) _⦋0⦌ | IsUnit (f j y.1)} =
        {y : (classicalDGPoints W : SSet.{u + 1}) _⦋0⦌ |
          y.1.1.1 ∈ pointLocus s (X.left.basicOpen j.down.1 : Set X.left)} :=
      Set.ext fun y => hunit j y.1
    rw [heq]
    exact isAffineSubprestack_classical_pointLocus hη c hs hc hst j.down.2
  · have hR := (isField_schemeRing_iff y.1).1 hy
    let R := pointRing (animatedAlgebras.piZero k) W.proj y.1.1.1
    have : Nontrivial R := hR.nontrivial
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum R) := inferInstance
    obtain ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, hq, -⟩ := (Scheme.IsQuasiAffine.isBasis_basicOpen
      X.left).exists_subset_of_mem_open (Set.mem_univ ((s y.1.1.1).left q)) isOpen_univ
    refine ⟨⟨⟨h, hh⟩⟩, (hunit _ _).2 ?_⟩
    rintro _ ⟨q', rfl⟩
    rw [primeSpectrum_eq_of_isField hR q' q]
    exact hq

end LanglandsSpectral

end
