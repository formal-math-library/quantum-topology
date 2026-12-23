import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductSmoothPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackOpenImages
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.Pi

/-!
# One smooth chart for the stack of a smooth scheme

Let the points of a separated quasi-compact smooth scheme map universally to a derived stack.
The image of an affine open immersion is an affine open point of the stack, and the product of
the algebras of a finite affine cover gives one discrete smooth algebra whose point is a smooth
atlas.

## Main results

* `LanglandsSpectral.exists_discrete_isSmoothAtlas_schemeStack`: one chart.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  {η : (schemeOrdinaryPoints k).obj X ⟶ W.obj}
  (hη : IsUniversalMapTo IsDerivedStack η)
  (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))

attribute [local instance] DivisionRing.toRatAlgebra

/-- A field has one prime. -/
theorem primeSpectrum_eq_of_isField {R : Type*} [CommRing R] (h : IsField R)
    (p q : PrimeSpectrum R) :
    p = q := by
  let := h.toField
  exact Subsingleton.elim p q

omit [CharZero k] [AlgebraicGeometry.IsSeparated X.hom] in
/-- Points that are initial over the members of a cover of the scheme are jointly surjective. -/
theorem isJointlySurjective_of_cover
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) W.proj x)) ⟶ X}
    {n : ℕ} {V : Fin n → Set X.left} {v : Fin n → W.points _⦋0⦌}
    {hmem : ∀ i, v i ∈ (InfinityCat.fullSubcomplex W.points (pointLocus s (V i))).obj (op ⦋0⦌)}
    (hinit : ∀ i, IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex W.points (pointLocus s (V i)) : SSet.{u + 1}))
      ⟨v i, hmem i⟩)
    (hcov : ∀ x : X.left, ∃ i, x ∈ V i) :
    IsJointlySurjective (animatedAlgebras.piZero k) W.proj
      fun i : ULift.{u + 1} (Fin n) => v i.down := by
  intro z p
  -- a prime is seen at a field, and a field-valued point lies in one of the opens
  obtain ⟨w, d, hw, hd⟩ := exists_edge_field (W.proj.app _ z) p
  obtain ⟨l, hl₁, hl₂⟩ := SSet.leftFibrations.exists_lift_edge W.property z d.edge d.src_eq
  let d' : SSet.Edge z (W.points.δ 0 l) := SSet.Edge.mk l hl₁ rfl
  obtain rfl : W.proj.app _ (W.points.δ 0 l) = w :=
    (SSet.δ_naturality_apply W.proj 0 l).trans ((congrArg _ hl₂).trans d.tgt_eq)
  obtain rfl : d'.map W.proj = d := SSet.Edge.ext hl₂
  let z' := W.points.δ 0 l
  let K := pointRing (animatedAlgebras.piZero k) W.proj z'
  have : Nontrivial K := hw.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  obtain ⟨i, hi⟩ := hcov ((s z').left q)
  have hone : ∀ q' : PrimeSpectrum K, q' = q := fun q' => primeSpectrum_eq_of_isField hw q' q
  have hz' : z' ∈ pointLocus s (V i) := by
    rintro _ ⟨q', rfl⟩
    rw [hone q']
    exact hi
  obtain ⟨d''⟩ := (hinit i).nonempty_edge ⟨z', (vertex_mem_fullSubcomplex_iff _).2 hz'⟩
  exact ⟨⟨i⟩, z', d', d''.map (InfinityCat.fullSubcomplex W.points _).ι, q, hd ⟨q, rfl⟩⟩


/-- Points over finitely many algebras give a point over their product. -/
theorem exists_pointOfProduct {k : Type u} [CommRing k]
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {n : ℕ} {B : Fin n → CommAlgCat.{u} k}
    (j : ∀ i, (algSpec (CommRingCat.of k)).obj (op (B i)) ⟶ X) :
    ∃ g : (algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (∀ i : ULift.{u} (Fin n), B i.down))) ⟶ X,
      ∀ i, (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        (Pi.evalAlgHom k (fun i : ULift.{u} (Fin n) => B i.down) ⟨i⟩)).op ≫ g = j i := by
  let ι := ULift.{u} (Fin n)
  let R : CommAlgCat.{u} k := CommAlgCat.of k (∀ i : ι, B i.down)
  let π : ∀ i, R ⟶ B i := fun i =>
    CommAlgCat.ofHom (Pi.evalAlgHom k (fun i : ι => B i.down) ⟨i⟩)
  let C : ι → CommRingCat.{u} := fun i => CommRingCat.of (B i.down)
  let g₀ : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ X.left :=
    inv (sigmaSpec C) ≫ Sigma.desc fun i : ι => (j i.down).left
  have hg : g₀ ≫ X.hom = ((algSpec (CommRingCat.of k)).obj (op R)).hom := by
    refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 ?_)
    refine Sigma.hom_ext _ _ fun i => ?_
    refine (Sigma.ι_desc_assoc _ _ _).trans ((Over.w (j i.down)).trans ?_)
    refine Eq.trans ?_ (ι_sigmaSpec_assoc C i _).symm
    exact (Over.w ((algSpec (CommRingCat.of k)).map (π i.down).op)).symm
  let g : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X := Over.homMk g₀ hg
  have hπ : ∀ i, (algSpec (CommRingCat.of k)).map (π i).op ≫ g = j i := fun i => by
    refine Over.OverMorphism.ext ?_
    change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ (⟨i⟩ : ι))) ≫
      inv (sigmaSpec C) ≫ Sigma.desc (fun i : ι => (j i.down).left) = (j i).left
    rw [← ι_sigmaSpec C ⟨i⟩, Category.assoc, IsIso.hom_inv_id_assoc]
    exact Sigma.ι_desc _ _
  exact ⟨g, hπ⟩

include hη hcl in
/-- **The stack of a separated quasi-compact smooth scheme has one chart**: the point of one
smooth algebra, over its discrete animated algebra, is a smooth atlas. -/
theorem exists_discrete_isSmoothAtlas_schemeStack [CompactSpace X.left]
    [AlgebraicGeometry.Smooth X.hom] :
    ∃ x : DiscretePoint W.proj, Algebra.Smooth k x.R ∧
      Prestack.IsSmoothAtlas W fun _ : PUnit.{u + 2} => x.pt := by
  have hT := isEquivalence_toAnimated (k := k)
  have hdiag := Prestack.hasAffineDiagonal_of_schemeOnClassicalPoints hη hcl
  have := W.quasicategory_points
  obtain ⟨n, U, hU, hcov⟩ : ∃ (n : ℕ) (U : Fin n → X.left.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ ∀ x : X.left, ∃ i, x ∈ U i := by
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun U : X.left.affineOpens => ((U : X.left.Opens) : Set X.left)) (fun U => U.1.isOpen)
      (fun q _ => Set.mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1
        ((iSup_affineOpens_eq_top X.left).ge (TopologicalSpace.Opens.mem_top q))))
    refine ⟨T.card, fun i => (T.equivFin.symm i).1.1, fun i => (T.equivFin.symm i).1.2,
      fun x => ?_⟩
    obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    refine ⟨T.equivFin ⟨V, hV⟩, ?_⟩
    beta_reduce
    rwa [Equiv.symm_apply_apply]
  choose B j hj hrange using fun i => Scheme.exists_algSpec_range_eq (hU i)
  have hB : ∀ i, Algebra.Smooth k (B i) := fun i => by
    have := hj i
    have : AlgebraicGeometry.Smooth ((algSpec (CommRingCat.of k)).obj (op (B i))).hom := by
      rw [← Over.w (j i)]
      infer_instance
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)
  -- the point over the product of the charts
  let ι := ULift.{u} (Fin n)
  let R : CommAlgCat.{u} k := CommAlgCat.of k (∀ i : ι, B i.down)
  let π : ∀ i, R ⟶ B i := fun i =>
    CommAlgCat.ofHom (Pi.evalAlgHom k (fun i : ι => B i.down) ⟨i⟩)
  obtain ⟨g, hπ⟩ := exists_pointOfProduct j
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have hover : ∀ t : F.Elements,
      W.proj.app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) = discreteVertex t.1 := fun t =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  let y : DiscretePoint W.proj := ⟨_, R, hover (F.elementsMk R g)⟩
  let x : Fin n → DiscretePoint W.proj := fun i => ⟨_, B i, hover (F.elementsMk (B i) (j i))⟩
  let e : ∀ i, SSet.Edge y.pt (x i).pt := fun i => (nerve.edgeMk
    (CategoryOfElements.homMk (F.elementsMk R g) (F.elementsMk (B i) (j i)) (π i) (hπ i))).map
      η.left
  have he : ∀ i, DiscretePoint.hom (e i) = π i := fun i => DiscretePoint.hom_eq_of_edge <| by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl rfl)
  have hy : Function.Bijective fun (a : y.R) i => (DiscretePoint.hom (e i)).hom a := by
    simp only [he]
    exact ⟨fun a b h => funext fun i => congrFun h i.down, fun b => ⟨fun i => b i.down, rfl⟩⟩
  obtain ⟨s, c, hs, hc, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  have hinit : ∀ i, ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex W.points
      (pointLocus s (Set.range (j i).left)) : SSet.{u + 1})) ⟨(x i).pt, h⟩ := fun i =>
    have := hj i
    isStronglyInitial_image_of_isOpenImmersion hη c hs hc hst (j i)
  choose hmem hinit using hinit
  have hsm : ∀ i, Prestack.IsSmoothPoint W (x i).pt := fun i =>
    have := hj i
    Prestack.isSmoothPoint_of_isAffineOpenPoint hT hdiag
      ⟨_, isZariskiOpen_pointLocus hs (j i).left.opensRange, hmem i, hinit i⟩
  refine ⟨y, show Algebra.Smooth k (∀ i : ι, B i.down) from ⟨inferInstance, inferInstance⟩,
    DiscretePoint.isSmoothAtlas_product e hy hT hdiag ⟨fun i => hsm i.down, fun z p => ?_⟩⟩
  exact isJointlySurjective_of_cover hinit (fun x => (hcov x).imp fun i h =>
    (hrange i).symm ▸ h) z p

end LanglandsSpectral

end
