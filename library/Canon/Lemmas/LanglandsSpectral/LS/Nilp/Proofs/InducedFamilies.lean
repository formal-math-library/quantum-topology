import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPoints
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FamilyRings
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport

/-!
# Reductions and the map of local systems of an induced classifying map

On torsors a map of classifying stacks induced by a map of groups is the formation of induced
torsors, so on the bundles with connection with a reduction the composite of the classifying
family of the reductions with it and the classifying family of the bundles are homotopic over the
base.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_inducedTorsors`
* `LanglandsSpectral.isClassifyingFamily_postcomp`
* `LanglandsSpectral.exists_homotopy_fieldReductions`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement RightComodule

noncomputable section

namespace LanglandsSpectral

attribute [local instance] quasicategory_points

section Induced

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FiniteType k H] {π : H →ₐc[k] H'}
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {BG Z : Prestack k}

/-- The induced torsors of the trivial ones are the trivial ones of the larger group. -/
theorem areNaturallyEquivalentOver_classifyingInduced
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj) :
    AreNaturallyEquivalentOver BG.obj.hom
      (classifyingPointsMap π ≫
        ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫
        ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  let α := classifyingInduced π hμ
  have hw : ψ.left ≫ BG.obj.hom = (ClassicalPrestack.torsors k H).pointsProjection ≫
      animatedAlgebras.ofAlgebraFunctor k := Over.w ψ
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := classifyingPoints k H') BG.property
    (HigherCat.nerveHomotopyMap α ≫ ψ.left) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.left) (HigherCat.nerveHomotopyMap_ι₀ α))
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.left) (HigherCat.nerveHomotopyMap_ι₁ α))
  · let G : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H')) ⥤
        CommAlgCat.{u} k := torsorClassifyingFunctor k H' ⋙ LocallyTrivialTorsor.forget k H'
    have h₁ : ((classifyingFunctor π).toFunctor ⋙ torsorClassifyingFunctor k H) ⋙
        LocallyTrivialTorsor.forget k H = G := rfl
    have h₂ : (torsorClassifyingFunctor k H' ⋙ inducedFunctor π hμ) ⋙
        LocallyTrivialTorsor.forget k H = G := rfl
    have h₃ : HigherCat.nerveHomotopyMap α ≫ nerveMap (LocallyTrivialTorsor.forget k H) =
        fst _ _ ≫ nerveMap G :=
      nerveHomotopyMap_comp_nerveMap _ h₁ h₂ α fun a =>
        (forget_map_classifyingInduced_app π hμ a).trans (eqToHom_refl _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (HigherCat.nerveHomotopyMap α ≫ ·) hw).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) h₃).trans (Category.assoc _ _ _)

/-- **On torsors an induced classifying map is the formation of induced torsors.** -/
theorem areNaturallyEquivalentOver_inducedTorsors {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) {η' : classifyingPoints k H' ⟶ Z.obj} {f : Z ⟶ BG}
    (hf : IsInducedClassifyingMap π η' η f)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
    (hψ' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left) :
    AreNaturallyEquivalentOver BG.obj.hom (ψ' ≫ f.hom).left
      (ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  have := BG.property.innerFibration
  have : SSet.Quasicategory BG.obj.left := quasicategory_points BG
  refine SSet.IsLocalAlong.areNaturallyEquivalentOver BG.property
    (isLocalAlong_classifyingToTorsors (H := H') (fun _ hF =>
      ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra (isEquivalence_toAnimated k)⟩) hη.2.1) ?_
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := BG.obj.hom) f.hom.left
    (Over.w f.hom) hψ'
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (classifyingPointsMap π).left
    (areNaturallyEquivalentOver_symm hψ)
  exact areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_trans
    (areNaturallyEquivalentOver_trans h₁ hf) h₂)
    (areNaturallyEquivalentOver_classifyingInduced hμ ψ)

end Induced

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] {r : C ⥤ CommAlgCat.{u} k}
  {q : J ⥤ CommAlgCat.{u} k} {BG Z : Prestack k}
  {N : Over (animatedAlgebras k : SSet.{u + 1})}
  {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left} {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {ψ ψ₁ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}

/-- **Composition with a map of prestacks keeps classifying maps.** -/
theorem isClassifyingFamily_postcomp {ψ' : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
    {g : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N Z.obj}
    (hg : IsClassifyingFamily r q ψ' ρ hρ u' Φ g) (φ : Z.obj ⟶ BG.obj) :
    IsClassifyingFamily r q (ψ' ≫ φ) ρ hρ u' Φ (g ≫ InfinityCat.mappingFibration.postcomp N φ) := by
  obtain ⟨K, h₀, h₁, hK⟩ := hg
  refine ⟨K ≫ φ.left, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.left) h₀).trans ?_)
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (congrArg CommaMorphism.left (adjunct_postcomp g φ)).symm)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.left) h₁).trans rfl)
  · exact (Category.assoc _ _ _).trans ((congrArg (K ≫ ·) (Over.w φ)).trans hK)

variable (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
  r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))

include hΦ in
/-- Equivalent maps from the torsors give the torsors of a family in one component. -/
theorem π₀_mk_torsorPoints_eq_of_over
    (h : AreNaturallyEquivalentOver BG.obj.hom ψ.left ψ₁.left) :
    SSet.π₀.mk (vertexOfMap (torsorPoints ψ Φ)
        ((torsorPoints_hom r q hΦ ψ).trans (tensorArrows_target _ q (tensorLeft k)).symm)) =
      SSet.π₀.mk (vertexOfMap (torsorPoints ψ₁ Φ)
        ((torsorPoints_hom r q hΦ ψ₁).trans (tensorArrows_target _ q (tensorLeft k)).symm)) := by
  obtain ⟨K, h₀, h₁, hK, -⟩ := h.exists_invertibleTransformation
  let a : nerve C ⊗ nerve J ⟶ (ClassicalPrestack.torsors k H).animatedPoints.left :=
    (nerveProdIso C J).inv ≫ nerveMap Φ
  have hw : a ≫ ψ.left ≫ BG.obj.hom = tensorValuesMap (nerveMap r) q :=
    (congrArg (a ≫ ·) rfl).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ BG.obj.hom) (Category.assoc _ _ _)).trans (torsorPoints_hom r q hΦ ψ)))
  refine SSet.π₀.sound (mapOverEdge _ _ ((a ▷ Δ[1]) ≫ K) ?_ ?_ ?_)
  · refine Eq.trans ?_ (congrArg (fst _ _ ≫ ·) (tensorArrows_target _ q (tensorLeft k)).symm)
    exact (Category.assoc _ _ _).trans ((congrArg ((a ▷ Δ[1]) ≫ ·) hK).trans
      ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hw)))
  · exact (SSet.ι₀_comp_assoc _ _).trans ((congrArg (a ≫ ·) h₀).trans (Category.assoc _ _ _))
  · exact (SSet.ι₁_comp_assoc _ _).trans ((congrArg (a ≫ ·) h₁).trans (Category.assoc _ _ _))

end Families

section Reductions

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  (π : H →ₐc[k] H') (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- The reductions of bundles with connection over fields. -/
abbrev fieldReductions : ObjectProperty (Reduction π X) :=
  fun a => IsField a.bundle.toBunPoint.algebra

/-- The bundle of a reduction over a field. -/
abbrev reductionBundle :
    (fieldReductions π X).FullSubcategory ⥤ (fieldBundles X H).FullSubcategory :=
  (fieldBundles X H).lift ((fieldReductions π X).ι ⋙ Reduction.toBundle π X) fun a => a.2

/-- The smaller bundle of a reduction over a field. -/
abbrev reductionSmall :
    (fieldReductions π X).FullSubcategory ⥤ (fieldBundles X H').FullSubcategory :=
  (fieldBundles X H').lift ((fieldReductions π X).ι ⋙ Reduction.toSmall π X) fun a => a.2

/-- The field under a reduction. -/
abbrev reductionAlgebras : (fieldReductions π X).FullSubcategory ⥤ CommAlgCat.{u} k :=
  reductionBundle π X ⋙ propertyAlgebras (fieldBundles X H)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- It is also the field under the smaller bundle. -/
theorem reductionSmall_algebras :
    reductionSmall π X ⋙ propertyAlgebras (fieldBundles X H') = reductionAlgebras π X :=
  congrArg ((fieldReductions π X).ι ⋙ ·) (Reduction.toSmall_toAlgebra π X)

variable {π X} [Algebra.Smooth k H] {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ) {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {η' : classifyingPoints k H' ⟶ Z.obj}

include hμ in
/-- **On bundles with a reduction the classifying family of the reductions, composed with an
induced classifying map, and that of the bundles are homotopic over the base.** -/
theorem exists_homotopy_fieldReductions (hη : IsClassifyingStack k H η) {f : Z ⟶ BG}
    (hf : IsInducedClassifyingMap π η' η f)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
    (hψ : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {g : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hg : IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X)
      ψ ρ hρ (classicalPointsMap X) (propertyTorsors (fieldBundles X H)) g)
    {g' : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H')) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    (hg' : IsClassifyingFamily (propertyAlgebras (fieldBundles X H')) (ReductionPoint.forget X)
      ψ' ρ hρ (classicalPointsMap X) (propertyTorsors (fieldBundles X H')) g') :
    ∃ K : nerve (fieldReductions π X).FullSubcategory ⊗ Δ[1] ⟶ (localSystems X BG).obj.left,
      SSet.ι₀ ≫ K =
          nerveMap (reductionSmall π X) ≫ g'.left ≫ (localSystemsMap X f).hom.left ∧
        SSet.ι₁ ≫ K = nerveMap (reductionBundle π X) ≫ g.left ∧
        K ≫ (localSystems X BG).obj.hom =
          fst _ _ ≫ nerveMap (reductionAlgebras π X) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let C := (fieldReductions π X).FullSubcategory
  let ΦG := (reductionBundle π X).prod (𝟭 (ReductionPoint X)) ⋙ propertyTorsors (fieldBundles X H)
  let ΦP := (reductionSmall π X).prod (𝟭 (ReductionPoint X)) ⋙ propertyTorsors (fieldBundles X H')
  have hΦG : ΦG ⋙ LocallyTrivialTorsor.forget k H =
      (reductionAlgebras π X).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) := rfl
  have hΦP : ΦP ⋙ LocallyTrivialTorsor.forget k H' =
      (reductionAlgebras π X).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    congrArg (fun F => F.prod (ReductionPoint.forget X) ⋙
      MonoidalCategory.tensor (CommAlgCat.{u} k)) (reductionSmall_algebras π X)
  have hG := isClassifyingFamily_comp_index (propertyTorsors_forget _) (reductionBundle π X)
    (r' := reductionAlgebras π X) rfl hg
  have hP := isClassifyingFamily_postcomp (isClassifyingFamily_comp_index
    (propertyTorsors_forget _) (reductionSmall π X) (reductionSmall_algebras π X) hg') f.hom
  let I := ClassicalPrestack.animatedPointsMap (inducedTorsors π hμ)
  let ΦI := ΦP ⋙ inducedFunctor π hμ
  have hΦI : ΦI ⋙ LocallyTrivialTorsor.forget k H =
      (reductionAlgebras π X).prod (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) := hΦP
  let α : ΦG ⟶ ΦI :=
    { app := fun z => (Reduction.toInduced hμ).app (z.1.1, z.2)
      naturality := fun z z' m => (Reduction.toInduced hμ).naturality
        (X := (z.1.1, z.2)) (Y := (z'.1.1, z'.2)) (m.1.hom, m.2) }
  have e₁ := π₀_mk_torsorPoints_eq_of_over hΦP
    (areNaturallyEquivalentOver_inducedTorsors hμ hη hf hψ hψ')
  have e₂ := π₀_mk_torsorPoints_eq_of_natTrans (ψ := ψ) hΦG hΦI α fun z =>
    (Reduction.forget_map_toInduced_app hμ (z.1.1, z.2)).trans (eqToHom_refl _ _).symm
  rw [isClassifyingFamily_iff_π₀ hΦP] at hP
  have hP' : IsClassifyingFamily (reductionAlgebras π X) (ReductionPoint.forget X) ψ ρ hρ
      (classicalPointsMap X) ΦG _ :=
    (isClassifyingFamily_iff_π₀ hΦG).2 ((hP.trans e₁).trans e₂.symm)
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_of_isClassifyingFamily (fun _ => inferInstance)
    (schemeDeRham X).property hρc (fun _ => isLocalAlong_classicalPointsMap X
      (leftFibrations_hom BG.property)) hΦG hΦG rfl hP' hG
  exact ⟨K, h₀.trans (Category.assoc _ _ _), h₁, hK⟩

end Reductions

end LanglandsSpectral

end
