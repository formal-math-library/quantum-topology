import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ClassifyingPairs
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.TorusPerfect

/-!
# Local systems along a splitting of the group

If the points of a group `G = Spec H` are the pairs of points of `G₁` and `G₂`, through two
homomorphisms `G ⟶ G₁` and `G ⟶ G₂`, then any maps of classifying stacks induced by the two
homomorphisms exhibit the local systems of `G` as the pairs of local systems of `G₁` and `G₂`,
and pullback identifies the sheaves on the two stacks. For a split torus with characters
`M × N` the two homomorphisms are given by the inclusions of `M` and of `N`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.exists_inducedMap`: induced maps between given classifying stacks exist.
* `LanglandsTheory.exists_inverse_lift_of_isInducedClassifyingMap`: the pair of induced maps has a
  homotopy inverse.
* `LanglandsTheory.isEquivalence_lift_localSystemsMap`: local systems are pairs of local systems.
* `LanglandsTheory.isEquivalence_underlyingPullback_lift_localSystemsMap`: the sheaves agree.
* `LanglandsTheory.bijective_pointsPair_characters`: split tori split along their characters.
-/

universe u

open CategoryTheory Limits Simplicial SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsSpectral
open InfinityCat (baseProd AreNaturallyEquivalentOver IsEquivalence)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {Z Z₁ Z₂ : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj} {η₂ : classifyingPoints k H₂ ⟶ Z₂.obj}
  {π₁ : H₁ →ₐc[k] H} {π₂ : H₂ →ₐc[k] H} {f₁ : Z ⟶ Z₁} {f₂ : Z ⟶ Z₂}

omit [CharZero k] in
/-- A homomorphism induces a map between any classifying stacks of the two groups. -/
theorem exists_inducedMap (hη : IsClassifyingStack k H η) (h₁ : IsClassifyingStack k H₁ η₁)
    (π : H₁ →ₐc[k] H) : ∃ f : Z ⟶ Z₁, IsInducedClassifyingMap π η η₁ f := by
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη.2.2 Z₁.obj Z₁.property h₁.2.1) Z₁.property (classifyingPointsMap π ≫ η₁)
  exact ⟨ObjectProperty.homMk f₀, hf⟩

/-- **The pair of induced maps of classifying stacks has a homotopy inverse.** -/
theorem exists_inverse_lift_of_isInducedClassifyingMap (hη : IsClassifyingStack k H η)
    (h₁ : IsClassifyingStack k H₁ η₁) (h₂ : IsClassifyingStack k H₂ η₂)
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
    (hf₁ : IsInducedClassifyingMap π₁ η η₁ f₁) (hf₂ : IsInducedClassifyingMap π₂ η η₂ f₂) :
    ∃ g : Prestack.prod Z₁ Z₂ ⟶ Z,
      AreNaturallyEquivalentOver Z.proj (Prestack.prod.lift f₁ f₂ ≫ g).hom.left
        (𝟙 Z : Z ⟶ Z).hom.left ∧
      AreNaturallyEquivalentOver (Prestack.prod Z₁ Z₂).proj
        (g ≫ Prestack.prod.lift f₁ f₂).hom.left
        (𝟙 (Prestack.prod Z₁ Z₂) : Prestack.prod Z₁ Z₂ ⟶ _).hom.left := by
  have := animatedAlgebras.quasicategory k
  refine exists_inverse_of_isInducedClassifyingMap (isClassifyingStack_lift h₁ h₂ hπ) hη
    (π := BialgHom.id k H) Function.bijective_id ?_
  refine InfinityCat.areNaturallyEquivalentOver_pairs Z₁.property Z₂.property ?_ ?_
  · rw [classifyingPointsMap_id]
    refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr hf₁
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.id_comp _))
  · rw [classifyingPointsMap_id]
    refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mpr hf₂
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (Category.id_comp _))

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))

omit [CharZero k] [IsAlgClosed k] in
/-- The pair of the maps of local systems is the map of the pair followed by the identification
of local systems with values in a product. -/
theorem lift_localSystemsMap (f₁ : Z ⟶ Z₁) (f₂ : Z ⟶ Z₂) :
    Prestack.prod.lift (localSystemsMap X f₁) (localSystemsMap X f₂) =
      localSystemsMap X (Prestack.prod.lift f₁ f₂) ≫ (localSystemsProdIso X Z₁ Z₂).hom := by
  have e₁ : Prestack.prod.lift f₁ f₂ ≫ Prestack.prod.fst Z₁ Z₂ = f₁ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  have e₂ : Prestack.prod.lift f₁ f₂ ≫ Prestack.prod.snd Z₁ Z₂ = f₂ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  have h₁ : localSystemsMap X f₁ =
      localSystemsMap X (Prestack.prod.lift f₁ f₂) ≫ localSystemsMap X (Prestack.prod.fst Z₁ Z₂) :=
    (congrArg (localSystemsMap X) e₁.symm).trans (localSystemsMap_comp X _ _)
  have h₂ : localSystemsMap X f₂ =
      localSystemsMap X (Prestack.prod.lift f₁ f₂) ≫ localSystemsMap X (Prestack.prod.snd Z₁ Z₂) :=
    (congrArg (localSystemsMap X) e₂.symm).trans (localSystemsMap_comp X _ _)
  rw [h₁, h₂]
  exact ObjectProperty.hom_ext _ (baseProd.comp_lift _ _ _).symm

omit [IsAlgClosed k] in
/-- **Local systems along a splitting of the group are pairs of local systems.** -/
theorem isEquivalence_lift_localSystemsMap (hη : IsClassifyingStack k H η)
    (h₁ : IsClassifyingStack k H₁ η₁) (h₂ : IsClassifyingStack k H₂ η₂)
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
    (hf₁ : IsInducedClassifyingMap π₁ η η₁ f₁) (hf₂ : IsInducedClassifyingMap π₂ η η₂ f₂) :
    IsEquivalence (Prestack.prod.lift (localSystemsMap X f₁) (localSystemsMap X f₂)).hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg₁, hg₂⟩ := exists_inverse_lift_of_isInducedClassifyingMap hη h₁ h₂ hπ hf₁ hf₂
  rw [lift_localSystemsMap]
  have : Quasicategory (localSystems X (Prestack.prod Z₁ Z₂)).obj.left :=
    quasicategory_of_leftFibrations (localSystems X _).property
  have : Quasicategory (Prestack.prod (localSystems X Z₁) (localSystems X Z₂)).obj.left :=
    quasicategory_of_leftFibrations (Prestack.prod _ _).property
  have : IsIso (localSystemsProdIso X Z₁ Z₂).hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
      (localSystemsProdIso X Z₁ Z₂).hom))
  exact (isEquivalence_localSystemsMap X hg₁ hg₂).comp
    (InfinityCat.isEquivalence_of_isIso_map _)

omit [IsAlgClosed k] in
/-- **Sheaves on the local systems along a splitting of the group are sheaves on pairs of local
systems.** -/
theorem isEquivalence_underlyingPullback_lift_localSystemsMap
    (hη : IsClassifyingStack k H η) (h₁ : IsClassifyingStack k H₁ η₁)
    (h₂ : IsClassifyingStack k H₂ η₂)
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
    (hf₁ : IsInducedClassifyingMap π₁ η η₁ f₁) (hf₂ : IsInducedClassifyingMap π₂ η η₂ f₂) :
    IsEquivalence (Prestack.underlyingPullback
      (Prestack.prod.lift (localSystemsMap X f₁) (localSystemsMap X f₂))) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact Prestack.isEquivalence_underlyingPullback_of_isEquivalence _
    (isEquivalence_lift_localSystemsMap X hη h₁ h₂ hπ hf₁ hf₂)

omit [Field k] [CharZero k] [IsAlgClosed k] in
/-- **A split torus with characters `M × N` is the product of those with characters `M` and
`N`**, through the inclusions of the characters. -/
theorem bijective_pointsPair_characters {k : Type u} [CommRing k] (M N : Type)
    [AddCommGroup M] [AddCommGroup N] (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : HopfAlgebra.Points k (AddMonoidAlgebra k (M × N)) R =>
      (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inl M N)) R p,
        pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inr M N)) R p) := by
  have hl : ∀ (p : HopfAlgebra.Points k (AddMonoidAlgebra k (M × N)) R) m,
      (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inl M N)) R p).1.ofConv
        (AddMonoidAlgebra.single m 1) = p.1.ofConv (AddMonoidAlgebra.single (m, (0 : N)) 1) :=
    fun p m => congrArg p.1.ofConv
      (AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.inl M N) m 1)
  have hr : ∀ (p : HopfAlgebra.Points k (AddMonoidAlgebra k (M × N)) R) n,
      (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inr M N)) R p).1.ofConv
        (AddMonoidAlgebra.single n 1) = p.1.ofConv (AddMonoidAlgebra.single ((0 : M), n) 1) :=
    fun p n => congrArg p.1.ofConv
      (AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.inr M N) n 1)
  constructor
  · intro p q hpq
    refine HopfPoint.ext fun a => ?_
    suffices p.1.ofConv = q.1.ofConv from AlgHom.congr_fun this a
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    have h₁ := congrArg (fun t => t.1.1.ofConv (AddMonoidAlgebra.single x.1 1)) hpq
    have h₂ := congrArg (fun t => t.2.1.ofConv (AddMonoidAlgebra.single x.2 1)) hpq
    simp only [hl, hr] at h₁ h₂
    rw [show AddMonoidAlgebra.single x (1 : k) = AddMonoidAlgebra.single (x.1, (0 : N)) 1 *
        AddMonoidAlgebra.single ((0 : M), x.2) 1 by rw [AddMonoidAlgebra.single_mul_single]; simp,
      map_mul, map_mul, h₁, h₂]
  · rintro ⟨p, q⟩
    let F : Multiplicative (M × N) →* R :=
      ((AddMonoidAlgebra.lift k R M).symm p.1.ofConv).comp
          (AddMonoidHom.fst M N).toMultiplicative *
        ((AddMonoidAlgebra.lift k R N).symm q.1.ofConv).comp
          (AddMonoidHom.snd M N).toMultiplicative
    refine ⟨HopfPoint.ofAlgHom (AddMonoidAlgebra.lift k R (M × N) F), Prod.ext
      (HopfPoint.ext fun a => ?_) (HopfPoint.ext fun a => ?_)⟩
    all_goals induction a using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single m c => ?_
    all_goals rw [← mul_one c, ← AddMonoidAlgebra.smul_single', map_smul, map_smul]
    · rw [hl, HopfPoint.ofAlgHom_apply, AddMonoidAlgebra.lift_single, one_smul]
      simp [F, AddMonoidAlgebra.lift_symm_apply, ← AddMonoidAlgebra.one_def]
    · rw [hr, HopfPoint.ofAlgHom_apply, AddMonoidAlgebra.lift_single, one_smul]
      simp [F, AddMonoidAlgebra.lift_symm_apply, ← AddMonoidAlgebra.one_def]

end LanglandsTheory

end
