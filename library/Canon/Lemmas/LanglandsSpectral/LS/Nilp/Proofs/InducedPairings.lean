import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.BundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedPoints
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedReadings

/-!
# Pairings at the points of reductions over fields

Let points over fields of the bundles of a group and of a parabolic be the whole fibres, and let
the images of the points of the reductions be joined to the points of their bundles naturally and
over the fields.  Then every point of the parabolic local systems over a bundle comes from one of
its reductions, so pairings at the reductions give the readings of the nilpotent cone.

## Main results

* `LanglandsSpectral.exists_reduction_of_evaluations`: exhaustion by reductions.
* `LanglandsSpectral.exists_reductionPairings`: the readings.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack CommDGAlgCat DerivedGeometry.DGModule HopfAlgebra
open ClassicalLanglands LanglandsStatement
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order
attribute [local instance] quasicategory_points

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {Z Z' : Prestack k} {f : Z' ⟶ Z}

/-- The point of a bundle in a family of points over fields. -/
abbrev bundleFamilyPoint (φ : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
    (localSystems X Z).points) (A : (fieldBundles X H).FullSubcategory) :
    (localSystems X Z).points _⦋0⦌ :=
  φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A)

/-- **Exhaustion by reductions** for maps keeping evaluations, at families of points over fields
that are the whole fibres. -/
theorem exists_reduction_of_evaluations
    {φ : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points}
    {φ' : (nerve (fieldBundles X H').FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z').points}
    {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X Z).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he : IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e)
    (hφ : e ≫ pullback.fst _ _ = φ)
    {e' : (nerve (fieldBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X Z').proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he' : IsEquivalenceOver (nerveMap (toField X H')) (pullback.snd _ _) e')
    (hφ' : e' ≫ pullback.fst _ _ = φ')
    (n : ∀ a : (fieldReductions π X).FullSubcategory,
      hoObj ((Hom.points (localSystemsMap X f)).app _
          (bundleFamilyPoint φ' ((reductionSmall π X).obj a))) ≅
        hoObj (bundleFamilyPoint φ ((reductionBundle π X).obj a)))
    (hn : ∀ a (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
      dgPoints.IsEvaluationAlong (w := v) b θ₀ → dgPoints.IsEvaluationAlong
        (K := ((reductionBundle π X).obj a).1.toBunPoint.algebra) (b ≫ (n a).hom) θ₀)
    (hnat : ∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
      imageClass (Hom.points (localSystemsMap X f))
          (edgeClass ((nerve.edgeMk ((reductionSmall π X).map m)).map φ')) ≫ (n a').hom =
        (n a).hom ≫ edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map φ))
    (hex : ∀ (R : CommAlgCat.{u} k), IsField R →
      ∀ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
          (MonoidalCategoryStruct.tensorObj X (DeRhamCrystal.parameters R)))
        (c' : Q.ConnectionAlongFst),
      ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
          (MonoidalCategoryStruct.tensorObj X (DeRhamCrystal.parameters R)))
        (c : P.ConnectionAlongFst) (w : TorsorMapAlong π Q P), w.IsCompatible c' c)
    (B : (fieldBundles X H).FullSubcategory) {τ : (localSystems X Z').points _⦋0⦌}
    (hτ : (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra)
    (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (bundleFamilyPoint φ B))
    (hn' : ∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
      dgPoints.IsEvaluationAlong (w := v) b θ₀ →
        dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ n') θ₀) :
    ∃ Q c' w hw, ∃ a : hoObj τ ⟶ hoObj (bundleFamilyPoint φ' (fieldBundleOver B Q c')),
      (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
        dgPoints.IsEvaluationAlong (w := v) b θ₀ →
          dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
      imageClass (Hom.points (localSystemsMap X f)) a ≫
        (n ⟨⟨B.1, Q, c', w, hw⟩, B.2⟩).hom = n' := by
  subst hφ hφ'
  obtain ⟨Q, c', w, hw, a, ha, han⟩ := exists_reduction_of_imageClass he he' n
    (fun a => (preservesConstants_iff _ _ _).2 (hn a)) hnat hex B hτ n'
    ((preservesConstants_iff _ _ _).2 hn')
  exact ⟨Q, c', w, hw, a, (preservesConstants_iff _ _ _).1 ha, han⟩

omit [CharZero k] in
/-- The edge of a map of bundles over fields among the points of all bundles. -/
theorem edgeClass_map_fieldBundles
    (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points)
    {A A' : (fieldBundles X H).FullSubcategory} (m : A ⟶ A') :
    edgeClass ((nerve.edgeMk m).map (nerveMap (ObjectProperty.ιOfLE (P := fieldBundles X H)
      (P' := allBundles X H) fun _ _ => trivial) ≫ g)) = bundleMorphismClass g m.hom :=
  congrArg edgeClass (SSet.Edge.ext (congrArg (g.app (op ⦋1⦌))
    (CategoryTheory.nerveMap_app_mk₁ _ m)))

end LanglandsSpectral

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order
attribute [local instance] quasicategory_points

open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open scoped MonoidalCategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **The readings of the cone at the points of the bundles**, from pairings at the reductions to
parabolic subgroups that follow the maps of points. -/
theorem exists_reductionPairings
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {f₀ : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points}
    (hg : IsComparedBundlePoints ψ ρ hρ f₀ g)
    {β : ∀ (A : (fieldBundles X H).FullSubcategory) (i : ℕ),
      ShiftDeformation A.1.toBunPoint.algebra (Fin i → A.1.toBunPoint.algebra)
          (bundlePoint g A.1) →
        A.1.horizontalSections (coadjointComodule k H) →ₗ[A.1.toBunPoint.algebra]
          (Fin i → A.1.toBunPoint.algebra)}
    (hpairs : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z'.obj)
        (f₁ : Over.mk (nerveMap (propertyAlgebras (allBundles X H')) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z').obj)
        (g' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
          (localSystems X Z').points),
      AreNaturallyEquivalentOver Z'.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left →
      (∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (ClassicalPrestack.torsors k H').pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Z'.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
          ψ'.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ').symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) →
      IsComparedBundlePoints ψ' ρ hρ f₁ g' →
      ∀ L' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (localSystems X Z').points,
      L' ≫ (localSystems X Z').proj = nerveMap (propertyAlgebras (allBundles X H')) ▷ Δ[1] ≫ G →
      SSet.ι₀ ≫ L' = f₁.left → SSet.ι₁ ≫ L' = g' →
      ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
          hoObj ((Hom.points (localSystemsMap X f)).app _ (bundlePoint g' a.1.small)) ≅
            hoObj (bundlePoint g a.1.bundle),
        (∀ a (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
          dgPoints.IsEvaluationAlong (w := v) b θ₀ → dgPoints.IsEvaluationAlong
            (K := a.1.bundle.toBunPoint.algebra) (b ≫ (n a).hom) θ₀) ∧
        (∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
          imageClass (Hom.points (localSystemsMap X f)) (bundleMorphismClass g' m.hom.small) ≫
              (n a').hom = (n a).hom ≫ bundleMorphismClass g m.hom.bundle) ∧
        ∀ (B : (fieldBundles X H).FullSubcategory) Q c'
          (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection),
          ∃ β' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
              (Fin i → B.1.toBunPoint.algebra) (bundlePoint g' (reductionPoint B.1 c')) →
            (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
              B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
            IsDeformationPairing β' ∧ ∀ d' d, ShiftDeformation.IsImage (localSystemsMap X f)
              (n ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩).hom d' d →
                ∀ s, β B 1 d s = β' 1 d' (reductionSections B.1 c' w hc s)) :
    ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ B : (fieldBundles X H).FullSubcategory,
      ∃ (σ' : ∀ Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (MonoidalCategoryStruct.tensorObj X
            ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))),
          Q.ConnectionAlongFst → (localSystems X Z').points _⦋0⦌)
        (n : ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor),
          w.IsCompatible c' B.1.connection →
          (hoObj ((Hom.points (localSystemsMap X f)).app _ (σ' Q c')) ⟶ hoObj (bundlePoint g B.1))),
        (∀ Q c', (localSystems X Z').proj.app _ (σ' Q c') =
          constantVertex B.1.toBunPoint.algebra) ∧
        (∀ Q c' w hc (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n Q c' w hc) θ₀) ∧
        (∀ (τ : (localSystems X Z').points _⦋0⦌)
          (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (bundlePoint g B.1)),
          (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n') θ₀) →
          ∃ Q c' w hc, ∃ a : hoObj τ ⟶ hoObj (σ' Q c'),
            (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
              dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
            imageClass (Hom.points (localSystemsMap X f)) a ≫ n Q c' w hc = n') ∧
        ∀ Q c' (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection),
          ∃ β' : ∀ i : ℕ, ShiftDeformation B.1.toBunPoint.algebra
              (Fin i → B.1.toBunPoint.algebra) (σ' Q c') →
            (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
              B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra),
            IsDeformationPairing β' ∧ ∀ d' d,
              ShiftDeformation.IsImage (localSystemsMap X f) (n Q c' w hc) d' d →
                ∀ s, β B 1 d s = β' 1 d' (reductionSections B.1 c' w hc s) := by
  intro H' _ _ _ π Z' η' f hπ hη' hf B
  obtain ⟨ψ', hψη', hψ'⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη'
    (isInitialOver_torsorArrows_of_finiteType hη')
  obtain ⟨f₁, g', hg', L', hL', hL'₀, hL'₁⟩ :=
    exists_comparedBundlePoints_over (X := X) hG₀ hG₁ hGi ψ' hψ' ρ hρ hρc
  obtain ⟨n, hn, hnat, hβ⟩ :=
    hpairs H' π Z' η' f hπ hη' hf ψ' f₁ g' hψη' hψ' hg' L' hL' hL'₀ hL'₁
  obtain ⟨-, e, -, he, -, -, hφ⟩ := hg.exists_comparedFieldPoints hψ
  obtain ⟨-, e', -, he', -, -, hφ'⟩ := hg'.exists_comparedFieldPoints hψ'
  refine ⟨fun Q c' => bundlePoint g' (reductionPoint B.1 c'),
    fun Q c' w hc => (n ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩).hom,
    fun Q c' => hg'.proj_bundlePoint _, fun Q c' w hc => hn ⟨⟨B.1, Q, c', w, hc⟩, B.2⟩,
    fun τ n' hτ hn' => ?_, hβ B⟩
  refine exists_reduction_of_evaluations he hφ he' hφ' n hn (fun a a' m => ?_)
    (fun _ _ Q c' => exists_inducedBundle π Q c') B hτ n' hn'
  exact (congrArg (fun z => imageClass (Hom.points (localSystemsMap X f)) z ≫ (n a').hom)
    (edgeClass_map_fieldBundles g' ((reductionSmall π X).map m))).trans ((hnat m).trans
      (congrArg ((n a).hom ≫ ·) (edgeClass_map_fieldBundles g ((reductionBundle π X).map m)).symm))

end LanglandsSpectral

end
