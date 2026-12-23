import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique
import Canon.Lemmas.RingTheory.LaurentSmooth
import Canon.DerivedGeometry.SingularityFunctional

/-!
# The global nilpotent cone of a torus is the zero section

A torus is its own Borel subgroup, so it is its only parabolic subgroup, and the map of classifying
stacks of an isomorphism of groups is an equivalence. It induces an equivalence of the stacks of
local systems, under which smooth points go to smooth points. Between smooth points every class of
degree two has a related class, so a nilpotent point of the singularities kills all classes.

## Main results

* `DerivedGeometry.exists_inverse_of_isInducedClassifyingMap`: isomorphic groups have equivalent
  classifying stacks.
* `LanglandsStatement.isEquivalence_localSystemsMap`: so their stacks of local systems agree.
* `LanglandsStatement.nilpotentSupport_eq_zeroSectionCondition`: the cone of a torus is zero.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry
open InfinityCat (AreNaturallyEquivalentOver IsEquivalence)

noncomputable section

namespace HopfAlgebra

open HopfPoint

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A group isomorphic to a split torus has a smooth connected trivial ideal and commutative
points. -/
theorem isSmoothConnected_bot_of_equiv {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    IsOppositeBorelPair.IsSmoothConnected k (⊥ : Ideal H) := by
  let T := AddMonoidAlgebra k (Fin r →₀ ℤ)
  have : Algebra.Smooth k T := Algebra.smooth_addMonoidAlgebra_finsupp k (Fin r)
  let e' : T ≃ₐ[k] H :=
    (AddMonoidAlgebra.domCongr k k
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv).trans
      (e : H ≃ₐ[k] AddMonoidAlgebra k (Fin r → ℤ)).symm
  have : Algebra.Smooth k H := Algebra.Smooth.of_equiv e'
  have : IsDomain T := NoZeroDivisors.to_isDomain _
  have : IsDomain H := e'.symm.toMulEquiv.isDomain
  exact ⟨isHopfIdeal_bot k, smooth_quotient_bot k _, connectedSpace_quotient_bot _⟩

/-- A bialgebra isomorphic to a cocommutative one is cocommutative. -/
theorem isCocomm_of_equiv {B : Type u} [CommRing B] [Bialgebra k B] [Coalgebra.IsCocomm k B]
    (e : H ≃ₐc[k] B) : Coalgebra.IsCocomm k H := by
  refine ⟨LinearMap.ext fun a => ?_⟩
  let m := TensorProduct.congr (e : H ≃ₐ[k] B).toLinearEquiv (e : H ≃ₐ[k] B).toLinearEquiv
  have hm : ∀ x : H, m (Coalgebra.comul x) = Coalgebra.comul (R := k) (e x) :=
    fun x => CoalgHomClass.map_comp_comul_apply e x
  have hc : ∀ t, m (TensorProduct.comm k H H t) = TensorProduct.comm k B B (m t) :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add x y hx hy => simp [hx, hy]
  refine m.injective ((hc _).trans ?_)
  rw [hm, Coalgebra.comm_comul]

/-- A parabolic subgroup of a group isomorphic to a split torus is the whole group. -/
theorem IsParabolic.bijective_of_equiv [IsAlgClosed k] {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (h : IsParabolic π) : Function.Bijective π := by
  have := isCocomm_of_equiv e
  obtain ⟨hπ, J, hJ, hker⟩ := h
  have hJ' : J ≤ ⊥ := hJ.2 ⟨isSmoothConnected_bot_of_equiv e, isSolvable_closure_of_isCocomm _⟩
    bot_le
  exact ⟨(RingHom.injective_iff_ker_eq_bot (π : H →ₐ[k] H').toRingHom).2
    (le_bot_iff.1 (hker.trans hJ')), hπ⟩

/-- A group isomorphic to a split torus is its own Borel subgroup. -/
theorem exists_borel_of_equiv {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    ∃ J : Ideal H, Minimal (fun I : Ideal H => IsOppositeBorelPair.IsSmoothConnected k I ∧
      Group.IsSolvable (pointsOn k I)) J := by
  have := isCocomm_of_equiv e
  exact ⟨⊥, ⟨isSmoothConnected_bot_of_equiv e, isSolvable_closure_of_isCocomm _⟩,
    fun _ _ _ => bot_le⟩

end HopfAlgebra

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H H' H'' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [CommRing H''] [HopfAlgebra k H'']

/-- The maps of classifying prestacks compose. -/
theorem classifyingPointsMap_comp (π : H →ₐc[k] H') (π' : H' →ₐc[k] H'') :
    classifyingPointsMap (π'.comp π) = classifyingPointsMap π' ≫ classifyingPointsMap π :=
  Over.OverMorphism.ext rfl

variable {Z Z' : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {η' : classifyingPoints k H' ⟶ Z'.obj} {f : Z' ⟶ Z}

/-- Maps induced by inverse homomorphisms compose to the identity up to natural equivalence. -/
theorem areNaturallyEquivalentOver_comp_of_inverse (hη' : IsClassifyingStack k H' η')
    {π : H →ₐc[k] H'} {ρ : H' →ₐc[k] H} (hρ : π.comp ρ = BialgHom.id k H') {g : Z ⟶ Z'}
    (hf : IsInducedClassifyingMap π η' η f) (hg : IsInducedClassifyingMap ρ η η' g) :
    AreNaturallyEquivalentOver Z'.proj (f ≫ g).hom.left (𝟙 Z' : Z' ⟶ Z').hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq := SSet.leftFibrations.isCoCartesianFibration Z'.property
  refine SSet.IsUniversalMapTo.areNaturallyEquivalentOver hη' Z'.property hη'.2.1
    (f := (f ≫ g).hom) (f' := (𝟙 Z' : Z' ⟶ Z').hom) ?_
  have h₁ : AreNaturallyEquivalentOver Z'.proj ((η'.left ≫ f.hom.left) ≫ g.hom.left)
      (((classifyingPointsMap π).left ≫ η.left) ≫ g.hom.left) :=
    InfinityCat.areNaturallyEquivalentOver_comp_overHom Z'.property g.hom hf
  have h₂ : AreNaturallyEquivalentOver Z'.proj
      ((classifyingPointsMap π).left ≫ η.left ≫ g.hom.left)
      ((classifyingPointsMap π).left ≫ (classifyingPointsMap ρ).left ≫ η'.left) :=
    InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left _ hg
  have e : (classifyingPointsMap π).left ≫ (classifyingPointsMap ρ).left = 𝟙 _ :=
    (congrArg CommaMorphism.left (classifyingPointsMap_comp ρ π)).symm.trans
      (by rw [hρ, classifyingPointsMap_id]; rfl)
  rw [Category.assoc, Category.assoc] at h₁
  rw [reassoc_of% e] at h₂
  simpa using InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂

/-- **The map of classifying stacks of an isomorphism has a homotopy inverse.** -/
theorem exists_inverse_of_isInducedClassifyingMap (hη : IsClassifyingStack k H η)
    (hη' : IsClassifyingStack k H' η') {π : H →ₐc[k] H'} (hπ : Function.Bijective π)
    (hf : IsInducedClassifyingMap π η' η f) :
    ∃ g : Z ⟶ Z', AreNaturallyEquivalentOver Z'.proj (f ≫ g).hom.left (𝟙 Z' : Z' ⟶ Z').hom.left ∧
      AreNaturallyEquivalentOver Z.proj (g ≫ f).hom.left (𝟙 Z : Z ⟶ Z).hom.left := by
  have := animatedAlgebras.quasicategory k
  let E := BialgEquiv.ofBijective π hπ
  let ρ : H' →ₐc[k] H := E.symm
  have h₁ : π.comp ρ = BialgHom.id k H' := BialgHom.ext fun a => E.apply_symm_apply a
  have h₂ : ρ.comp π = BialgHom.id k H := BialgHom.ext fun a => E.symm_apply_apply a
  obtain ⟨g₀, hg⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη.2.2 Z'.obj Z'.property hη'.2.1) Z'.property (classifyingPointsMap ρ ≫ η')
  let g : Z ⟶ Z' := ObjectProperty.homMk g₀
  have hg' : IsInducedClassifyingMap ρ η η' g := hg
  exact ⟨g, areNaturallyEquivalentOver_comp_of_inverse hη' h₁ hf hg',
    areNaturallyEquivalentOver_comp_of_inverse hη h₂ hg' hf⟩

/-- A point of the kernel of the singular codifferential of a map kills the classes that have
related classes along it. -/
theorem DG.AnnihilatesImage.ι_mem_of_isRelatedClass {R R' : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R')] [Fact (IsSemifree R)] {φ : R ⟶ R'}
    {x : PrimeSpectrum (DG.SingularityRingAlong φ)} (hx : DG.AnnihilatesImage φ x)
    {ξ : DG.DegreeTwoClass R} {ξ' : DG.DegreeTwoClass R'} (hξ : DG.IsRelatedClass φ ξ ξ') :
    SymmetricAlgebra.ι _ _ ξ ∈ (PrimeSpectrum.comap (DG.singularityProjection φ) x).asIdeal := by
  change DG.singularityProjection φ _ ∈ x.asIdeal
  rw [← hξ]
  exact hx ⟨ξ', rfl⟩

namespace Prestack

/-- Along an equivalence of prestacks, a point of the singularities under the kernel of the singular
codifferential of a smooth point is in the zero section. -/
theorem mem_zeroSectionLocus_of_annihilatesImage [Algebra ℚ k] [IsNoetherianRing k]
    (hT : IsEquivalence (toAnimated k)) {Y Y' : Prestack k} (F : Y' ⟶ Y)
    (hF : IsEquivalence F.hom.left)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
    (a : SSet.Edge y.1 ((dgPointsMap F).app _ y'.1))
    {φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y').app _ y')).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ a.edge)
    {x : PrimeSpectrum (DG.SingularityRingAlong φ)} (hx : DG.AnnihilatesImage φ x) :
    PrimeSpectrum.comap (DG.singularityProjection φ) x ∈
      DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 := by
  rintro _ ⟨ξ, rfl⟩
  have hy₂ : IsSmoothPoint Y ((dgPointsMap F).app _ y'.1).1.1 :=
    (isSmoothPoint_of_mem_smoothPoints y').app_of_isEquivalence F.hom hF
  obtain ⟨ξ', hξ'⟩ := exists_isRelatedClass_of_isSmoothPoint hT hft hqs
    (isSmoothPoint_of_mem_smoothPoints y) hy₂ a φ hφ ξ
  exact hx.ι_mem_of_isRelatedClass hξ'

end Prestack

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry.Prestack InfinityCat.mappingFibration

section

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] in
/-- Composition of maps gives composition of the maps of local systems. -/
theorem localSystemsMap_comp {Z Z' Z'' : Prestack k} (f : Z ⟶ Z') (g : Z' ⟶ Z'') :
    localSystemsMap X (f ≫ g) = localSystemsMap X f ≫ localSystemsMap X g :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <| NatTrans.ext <| funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg (InfinityCat.MappingSimplex.mk _) (Category.assoc _ _ _).symm

omit [IsAlgClosed k] in
/-- Homotopic maps give homotopic maps of local systems. -/
theorem areNaturallyEquivalentOver_localSystemsMap {Z Z' : Prestack k} {f f' : Z ⟶ Z'}
    (h : AreNaturallyEquivalentOver Z'.proj f.hom.left f'.hom.left) :
    AreNaturallyEquivalentOver (localSystems X Z').proj (localSystemsMap X f).hom.left
      (localSystemsMap X f').hom.left := by
  have := animatedAlgebras.quasicategory k
  let N := (schemeDeRham X).obj
  let M := InfinityCat.mappingFibration N Z.obj
  have key : ∀ a : Z.obj ⟶ Z'.obj, (uncurry (postcomp N a)).left =
      (uncurry (𝟙 M)).left ≫ a.left := fun a => by
    rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact congrArg CommaMorphism.left
      ((congrArg adjunct (Category.id_comp _).symm).trans (adjunct_postcomp (𝟙 M) a))
  refine areNaturallyEquivalentOver_of_uncurry (localSystems X Z).property Z'.property
    (f := postcomp N f.hom) (g := postcomp N f'.hom) ?_
  exact (congrArg₂ (AreNaturallyEquivalentOver Z'.proj) (key f.hom) (key f'.hom)).mpr
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left _ h)

omit [IsAlgClosed k] in
/-- **A map with a homotopy inverse gives an equivalence of local systems.** -/
theorem isEquivalence_localSystemsMap {Z Z' : Prestack k} {f : Z' ⟶ Z} {g : Z ⟶ Z'}
    (h₁ : AreNaturallyEquivalentOver Z'.proj (f ≫ g).hom.left (𝟙 Z' : Z' ⟶ Z').hom.left)
    (h₂ : AreNaturallyEquivalentOver Z.proj (g ≫ f).hom.left (𝟙 Z : Z ⟶ Z).hom.left) :
    IsEquivalence (localSystemsMap X f).hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ W : Prestack k, SSet.Quasicategory W.points := fun W =>
    have := W.property.innerFibration
    SSet.quasicategory_of_innerFibration W.proj
  have e₁ := areNaturallyEquivalentOver_localSystemsMap X h₁
  have e₂ := areNaturallyEquivalentOver_localSystemsMap X h₂
  rw [localSystemsMap_comp, localSystemsMap_id] at e₁ e₂
  exact ⟨hq _, hq _, (localSystemsMap X g).hom.left,
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
      (SSet.leftFibrations.isCoCartesianFibration (localSystems X Z').property)
      e₁).areNaturallyEquivalent, e₂.areNaturallyEquivalent⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **The global nilpotent cone of a torus is the zero section**, once the stack of local systems
is quasi-smooth. -/
theorem nilpotentSupport_eq_zeroSectionCondition (hT : IsEquivalence (toAnimated k))
    (hη : IsClassifyingStack k H η) (hLS : IsQuasiSmoothStack (localSystems X Z))
    {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    nilpotentSupport X H η = zeroSectionCondition (localSystems X Z) := by
  refine congrArg SupportCondition.ofCharts (funext fun y => ?_)
  refine Set.Subset.antisymm ?_ (zeroSectionLocus_subset_nilpotentPoints X hη
    (HopfAlgebra.exists_borel_of_equiv e) y)
  rintro _ ⟨H', _, _, π, Z', η', f, hπ, hη', hf, y', a, φ, x, hφ, hx, rfl⟩
  obtain ⟨g, h₁, h₂⟩ :=
    exists_inverse_of_isInducedClassifyingMap hη hη' (hπ.bijective_of_equiv e) hf
  exact mem_zeroSectionLocus_of_annihilatesImage hT (localSystemsMap X f)
    (isEquivalence_localSystemsMap X h₁ h₂) (finiteType_zeroHomology_smoothPoints hLS.2.1)
    hLS.isQuasiSmoothAlgebra y y' a hφ hx

end LanglandsStatement

end
