import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChartInclusions
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeRhamLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CotangentOfLinear
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CurveChartConnectivity
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LocalSystemsDeformations

/-!
# The tangent complex of the stack of local systems from the charts

Let a point of the stack of local systems on a curve over a field be given with its two coordinate
charts.  When on each chart the components and the loops of the deformations over vector spaces
are the tensor products with the cokernel and the kernel of the covariant derivative of the
adjoint bundle of a bundle with connection, compatibly with restriction, the tangent cohomology at
the point is the shifted de Rham cohomology of that bundle.

## Main result

* `LanglandsSpectral.exists_linear_localSystems_of_legs`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry AlgebraicGeometry
open InfinityCat.mappingFibration (precomp)
open LanglandsStatement ClassicalLanglands.Picard DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H) {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  (C : TwoChartCover X.hom)

variable {A} {V} {σ : (localSystems X Z).points _⦋0⦌}
  {σ₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₀₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {M₀ M₁ M N₀ N₁ N : ModuleCat.{u} A.toBunPoint.algebra} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {q₀ : N₀ ⟶ N} {q₁ : N₁ ⟶ N}
  {ι₀ : N₀ →ₗ[A.toBunPoint.algebra] (bundleTerm A V).obj.obj (op (chartPreimage A C.U₀))}
  {ι₁ : N₁ →ₗ[A.toBunPoint.algebra] (bundleTerm A V).obj.obj (op (chartPreimage A C.U₁))}
  {ι : N →ₗ[A.toBunPoint.algebra]
    (bundleTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))}
  {π₀ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀)) →ₗ[A.toBunPoint.algebra] M₀}
  {π₁ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra] M₁}
  {π : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))
    →ₗ[A.toBunPoint.algebra] M}

/-- **The deformations are linear and the tangent cohomology is the shifted de Rham cohomology**
once the deformations on the charts are described by the legs of the de Rham complex. -/
theorem exists_linear_localSystems_of_legs
    (hη : IsClassifyingStack k H η) (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (h₀₁ : IsCoordinateChart (chartInl C ≫ C.ι₀))
    (hA : IsField A.toBunPoint.algebra)
    (hσ : (localSystems X Z).proj.app _ σ = pointVertex A.toBunPoint.algebra)
    (hσ₀ : (precomp (chartDeRhamMap C.ι₀) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap C.ι₁) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap (chartInl C)) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap (chartInr C)) Z.obj).left.app _ σ₁ = σ₀₁)
    (hS : IsLocalOverModules (deformationsOver A.toBunPoint.algebra (localSystems X Z) σ))
    (hX : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀))
    (hU : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁))
    (hW : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁))
    (hι₀ : Function.Injective ι₀) (hι₀r : LinearMap.range ι₀ =
      LinearMap.ker ((A.covariantDerivative V).hom.app (op (chartPreimage A C.U₀))).hom)
    (hι₁ : Function.Injective ι₁) (hι₁r : LinearMap.range ι₁ =
      LinearMap.ker ((A.covariantDerivative V).hom.app (op (chartPreimage A C.U₁))).hom)
    (hι : Function.Injective ι) (hιr : LinearMap.range ι = LinearMap.ker
      ((A.covariantDerivative V).hom.app
        (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom)
    (hπ₀ : Function.Surjective π₀) (hπ₀k : LinearMap.ker π₀ =
      LinearMap.range ((A.covariantDerivative V).hom.app (op (chartPreimage A C.U₀))).hom)
    (hπ₁ : Function.Surjective π₁) (hπ₁k : LinearMap.ker π₁ =
      LinearMap.range ((A.covariantDerivative V).hom.app (op (chartPreimage A C.U₁))).hom)
    (hπ : Function.Surjective π) (hπk : LinearMap.ker π = LinearMap.range
      ((A.covariantDerivative V).hom.app
        (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom)
    (hιq₀ : ∀ x, (bundleTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op (ι₀ x) =
        ι (q₀ x))
    (hιq₁ : ∀ x, (bundleTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op (ι₁ x) =
        ι (q₁ x))
    (hπr₀ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₀ (π₀ y))
    (hπr₁ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₁ (π₁ y))
    {φ₀ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₀ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ₁ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₁ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    (hφ₀ : IsTensorComponents (constModules A.toBunPoint.algebra) M₀ φ₀)
    (hφ₁ : IsTensorComponents (constModules A.toBunPoint.algebra) M₁ φ₁)
    (hφ : IsTensorComponents (constModules A.toBunPoint.algebra) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ)
    {ψ₀ : LoopComponents (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀)
        (constModules A.toBunPoint.algebra) N₀}
    {ψ₁ : LoopComponents (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁)
        (constModules A.toBunPoint.algebra) N₁}
    {ψ : LoopComponents (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁)
        (constModules A.toBunPoint.algebra) N}
    (hψ₀ : ∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) N₀ (ψ₀ t))
    (hψ₁ : ∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) N₁ (ψ₁ t))
    (hψ : ∀ t, IsTensorComponents (constModules A.toBunPoint.algebra) N (ψ t))
    (hq₀ : ∀ t t' (e : t ≫ deformationsMap _ ha = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap _ ha) e) q₀ (ψ₀ t) (ψ t'))
    (hq₁ : ∀ t t' (e : t ≫ deformationsMap _ hb = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap _ hb) e) q₁ (ψ₁ t) (ψ t'))
    (hd₀ : ∀ (t : ModuleSection (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀))
      (E : ModuleCat.{u} A.toBunPoint.algebra) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules A.toBunPoint.algebra).obj E)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hd₁ : ∀ (t : ModuleSection (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁))
      (E : ModuleCat.{u} A.toBunPoint.algebra) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules A.toBunPoint.algebra).obj E)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hd : ∀ (t : ModuleSection (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁))
      (E : ModuleCat.{u} A.toBunPoint.algebra) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules A.toBunPoint.algebra).obj E)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y))) :
    ∃ Lm L₀ L₁ : ModuleCat.{u} A.toBunPoint.algebra,
      IsLinearDeformationFunctor (deformationsOver A.toBunPoint.algebra (localSystems X Z) σ)
          Lm L₀ L₁ ∧
        Nonempty (L₁ ≅ ModuleCat.of A.toBunPoint.algebra
          (Module.Dual A.toBunPoint.algebra (A.deRhamCohomology V 2))) ∧
        Prestack.IsTangentCohomology (localSystems X Z) σ A.toBunPoint.algebra
          (fun i => A.deRhamCohomology V (i + 1)) := by
  have := h₀.1
  have := h₁.1
  have (R : Type u) [CommRing R] [Algebra k R] :
      IsSeparated ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have := locallyOfFiniteType_of_isCoordinateChart h₀
  have := locallyOfFiniteType_of_isCoordinateChart h₁
  have := locallyOfFiniteType_of_isCoordinateChart h₀₁
  have hfin := finite_legs A V hA C.isAffineOpen₀ C.isAffineOpen₁ C.sup_eq_top hι₀ hι₀r hι₁ hι₁r
    hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hιq₀ hιq₁ hπr₀ hπr₁
  have := hfin.1
  have := hfin.2.1
  have := hfin.2.2.1
  have := hfin.2.2.2
  have h := isLinearDeformationFunctor_deformations_localSystems C.isPullback_ι C.range_ι_union hη
    (fun n hn => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀ hn)
    (fun n hn => injectiveOnShift_localSystems_of_isCoordinateChart hη h₁ hn)
    (fun n hn => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀₁ hn)
    hσ₀ hσ₁ ha hb hσ hA hS hX hU hW hφ₀ hφ₁ hφ hr₀ hr₁ hψ₀ hψ₁ hψ hq₀ hq₁ hd₀ hd₁ hd
  obtain ⟨-, -, ⟨e⟩⟩ := nonempty_deRhamCohomology_equiv_legs A V hA C.isAffineOpen₀
    C.isAffineOpen₁ C.sup_eq_top hι₀ hι₀r hι₁ hι₁r hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hιq₀ hιq₁
    hπr₀ hπr₁
  have hdual : ∀ (W : Type u) [AddCommGroup W] [Module A.toBunPoint.algebra W]
      [Module.Finite A.toBunPoint.algebra W],
      Module.Finite A.toBunPoint.algebra (Module.Dual A.toBunPoint.algebra W) :=
    fun W => let := hA.toField; inferInstance
  have := hdual (LinearMap.ker (legsDifference q₀ q₁))
  have := hdual (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom))
  have := hdual (LinearMap.ker (legsDifference r₀ r₁))
  have := hdual (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom))
  exact ⟨_, _, _, h, ⟨e.dualMap.toModuleIso⟩, isTangentCohomology_of_linear hA hσ h _ <|
    nonempty_deRhamCohomology_iso_dualCohomology_of_legs A V hA C.isAffineOpen₀
      C.isAffineOpen₁ C.sup_eq_top hι₀ hι₀r hι₁ hι₁r hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hιq₀ hιq₁
      hπr₀ hπr₁ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (isZero_tripleFamily _ _ _)⟩

end LanglandsSpectral

end
