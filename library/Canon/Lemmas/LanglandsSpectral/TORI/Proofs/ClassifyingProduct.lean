import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.LanglandsSpectral.TORI.PairsOfPoints
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Classifying stacks of products of groups

A product of groups has the product of the classifying stacks as classifying stack and the trivial
group has the point.  The points of the group of characters `M × N` are pairs of points of those of
`M` and `N`, so this computes the classifying stack of every split torus from that of the
multiplicative group.

## Main results

* `LanglandsSpectral.exists_isClassifyingStack_prod`: the product.
* `LanglandsSpectral.exists_isClassifyingStack_point`: the trivial group.
* `LanglandsSpectral.exists_affineGroupFunctor_prod_iso`: the points of a product of character
  groups.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, 2.4.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityCat.LeftLocalization DerivedGeometry DerivedGeometry.ClassicalPrestack
  WithConv

noncomputable section

namespace LanglandsSpectral

section Points

variable (k : Type u) [CommRing k] (M N : Type) [AddCommGroup M] [AddCommGroup N]

/-- The restrictions of a point of the group with characters `M × N` to those of `M` and of `N`. -/
def pointsPairHom : affineGroupFunctor k (AddMonoidAlgebra k (M × N)) ⟶
    groupProd (affineGroupFunctor k (AddMonoidAlgebra k M))
      (affineGroupFunctor k (AddMonoidAlgebra k N)) where
  app R := GrpCat.ofHom
    ((pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inl M N)) R).prod
      (pointsPrecomp (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inr M N)) R))
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    Prod.ext (Units.ext rfl) (Units.ext rfl))

/-- **The points of a product of character groups are pairs of points.** -/
theorem exists_affineGroupFunctor_prod_iso :
    Nonempty (affineGroupFunctor k (AddMonoidAlgebra k (M × N)) ≅
      groupProd (affineGroupFunctor k (AddMonoidAlgebra k M))
        (affineGroupFunctor k (AddMonoidAlgebra k N))) := by
  have h : ∀ R : CommAlgCat.{u} k, Function.Bijective ((pointsPairHom k M N).app R).hom := by
    intro R
    let φ := ((pointsPairHom k M N).app R).hom
    have e₁ : ∀ p m, (φ p).1.1.ofConv (AddMonoidAlgebra.single m 1) =
        p.1.ofConv (AddMonoidAlgebra.single (m, (0 : N)) 1) := fun p m =>
      congrArg p.1.ofConv (AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.inl M N) m 1)
    have e₂ : ∀ p n, (φ p).2.1.ofConv (AddMonoidAlgebra.single n 1) =
        p.1.ofConv (AddMonoidAlgebra.single ((0 : M), n) 1) := fun p n =>
      congrArg p.1.ofConv (AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.inr M N) n 1)
    constructor
    · intro p q hpq
      refine Units.ext (ofConv_injective
        (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)))
      have hpq' : φ p = φ q := hpq
      have hx : AddMonoidAlgebra.single x (1 : k) =
          AddMonoidAlgebra.single (x.1, (0 : N)) 1 * AddMonoidAlgebra.single ((0 : M), x.2) 1 := by
        rw [AddMonoidAlgebra.single_mul_single]
        simp
      rw [hx, map_mul, map_mul, ← e₁, ← e₂, hpq', e₁, e₂]
    · rintro ⟨p, q⟩
      let f := (AddMonoidAlgebra.lift k R M).symm p.1.ofConv
      let g := (AddMonoidAlgebra.lift k R N).symm q.1.ofConv
      let F : Multiplicative (M × N) →* R :=
        f.comp (AddMonoidHom.fst M N).toMultiplicative *
          g.comp (AddMonoidHom.snd M N).toMultiplicative
      refine ⟨HopfAlgebra.Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R (M × N) F),
        Prod.ext (Units.ext (ofConv_injective
          (AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _))))
          (Units.ext (ofConv_injective
            (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _))))⟩
      · refine (e₁ _ m).trans ?_
        change AddMonoidAlgebra.lift k R (M × N) F _ = p.1.ofConv _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change f (Multiplicative.ofAdd m) * g 1 = _
        rw [map_one, mul_one]
        rfl
      · refine (e₂ _ n).trans ?_
        change AddMonoidAlgebra.lift k R (M × N) F _ = q.1.ofConv _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change f 1 * g (Multiplicative.ofAdd n) = _
        rw [map_one, one_mul]
        rfl
  have : ∀ R, IsIso ((pointsPairHom k M N).app R) := fun R =>
    (inferInstance : IsIso (MulEquiv.ofBijective _ (h R)).toGrpIso.hom)
  exact ⟨NatIso.ofComponents (fun R => asIso ((pointsPairHom k M N).app R))
    fun f => (pointsPairHom k M N).naturality f⟩

end Points

variable {k : Type u} [Field k] [CharZero k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]

/-- **The classifying stack of a product of groups is the product of the classifying stacks.** -/
theorem exists_isClassifyingStack_prod {Z₁ Z₂ : Prestack k}
    {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj} {η₂ : classifyingPoints k H₂ ⟶ Z₂.obj}
    (h₁ : IsClassifyingStack k H₁ η₁) (h₂ : IsClassifyingStack k H₂ η₂)
    (e : affineGroupFunctor k H ≅ groupProd (affineGroupFunctor k H₁) (affineGroupFunctor k H₂)) :
    ∃ η : classifyingPoints k H ⟶ (Prestack.prod Z₁ Z₂).obj,
      IsClassifyingStack k H η := by
  have := animatedAlgebras.quasicategory k
  let G₁ := affineGroupFunctor k H₁
  let G₂ := affineGroupFunctor k H₂
  let f₁ := animatedPointsMap (classifyingHom (groupProdFst G₁ G₂)) ≫ η₁
  let f₂ := animatedPointsMap (classifyingHom (groupProdSnd G₁ G₂)) ≫ η₂
  let κ : (classifying (groupProd G₁ G₂)).animatedPoints ⟶ (Prestack.prod Z₁ Z₂).obj :=
    baseProd.lift f₁ f₂
  have hs : IsDerivedStack (Prestack.prod Z₁ Z₂).obj := isDerivedStack_prod h₁.2.1 h₂.2.1
  let c : classifyingPoints k H ⟶ (classifying (groupProd G₁ G₂)).animatedPoints :=
    animatedPointsMap (classifyingHom e.hom)
  have : IsIso c := ⟨animatedPointsMap (classifyingHom e.inv),
    Over.OverMorphism.ext (show pointsMap (classifyingHom (e.hom ≫ e.inv)) = 𝟙 _ by
      rw [e.hom_inv_id]; rfl),
    Over.OverMorphism.ext (show pointsMap (classifyingHom (e.inv ≫ e.hom)) = 𝟙 _ by
      rw [e.inv_hom_id]; rfl)⟩
  refine ⟨c ≫ κ, hs.1, hs, fun W hW hW' => (isLocalAlong_of_isIso hW c).comp ?_⟩
  exact (classifying G₁).isLocalAlong_pairs_of_isUniversalMapTo (isEquivalence_toAnimated k)
    (fun _ => inferInstance) (isPullback_classifyingProd G₁ G₂) h₁ h₂ hW
    (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k)
      hY hW')
    κ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- **The classifying stack of the trivial group is the point.** -/
theorem exists_isClassifyingStack_point (hH : ∀ R : CommAlgCat.{u} k,
      Subsingleton (HopfAlgebra.Points k H R)) :
    ∃ η : classifyingPoints k H ⟶ (Prestack.point k).obj, IsClassifyingStack k H η := by
  have := animatedAlgebras.quasicategory k
  let G := affineGroupFunctor k H
  let η : classifyingPoints k H ⟶ (Prestack.point k).obj :=
    Over.homMk (classifyingPoints k H).hom (Category.comp_id _)
  let a : (classifying G).obj := ⟨CommAlgCat.of k k, PUnit.unit⟩
  have ha : Limits.IsInitial a :=
    IsInitial.ofUniqueHom (fun b => ⟨CommAlgCat.isInitialSelf.to b.base, 1, rfl⟩)
      fun b f => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.isInitialSelf.hom_ext _ _)
        ((hH b.base).elim _ _)
  let v : (classifyingPoints k H).left _⦋0⦌ := nerveEquiv.symm a
  have hv : IsStronglyInitial v :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial ha n σ hσ
  have hb : IsStronglyInitial ((classifyingPoints k H).hom.app _ v) := by
    have h := isStronglyInitial_ofAlgebraFunctor_self (k := k) (isEquivalence_toAnimated k)
    have e : (classifyingPoints k H).hom.app _ v =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
      congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    rwa [e]
  refine ⟨η, (Prestack.point k).property, Prestack.point.isDerivedStack k, fun W hW _ => ?_⟩
  let i : Over.mk (SSet.yonedaEquiv.symm v ≫ (classifyingPoints k H).hom) ⟶
      classifyingPoints k H := Over.homMk (SSet.yonedaEquiv.symm v) rfl
  refine IsLocalAlong.of_comp_left (g := i)
    (isLocalAlong_of_leftAnodyne i hv.leftAnodyne hW) (isLocalAlong_of_leftAnodyne (i ≫ η) ?_ hW)
  change leftAnodyne (SSet.yonedaEquiv.symm v ≫ (classifyingPoints k H).hom)
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, ← SSet.yonedaEquiv_symm_zero]
  exact hb.leftAnodyne

end LanglandsSpectral

end
