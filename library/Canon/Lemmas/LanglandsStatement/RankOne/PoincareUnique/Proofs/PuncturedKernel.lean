import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PoincareRestriction
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.Proofs.Conservative

/-!
# Multiplicative kernels that are trivial on the curve without its point

Let `A` be the Jacobian of a pointed curve and `W` a reduced scheme.  A line bundle on `W × A_dR`
that is multiplicative for the addition of `A` and trivial over the curve without its point is
trivial on `W × A`: over each rational point of `W` it is a line bundle on `A` of degree zero that
is trivial on an open part of the curve.

See more: Milne, *Jacobian varieties*, Section 6.

## Main results

* `LanglandsSpectral.RK1.exists_isReduction_isConservative`: the map `A ⟶ A_dR`.
* `LanglandsSpectral.RK1.pullbackClass_reduction_eq_one`: triviality on `W × A`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)
open DerivedGeometry.Prestack (QCoh IsLineBundle)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Scheme.LineClass (along along_along along_one)
open SatakeTheory.RankOne.SmoothCrystalsLight (isConservative_underlyingPullback_toDeRham)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y))

include hθ in
/-- **The map from the stack of a smooth scheme to its de Rham prestack** restricts points to
reduced quotients, and pullback along it is conservative. -/
theorem exists_isReduction_isConservative {A : Over (Spec (CommRingCat.of k))}
    (hA : smoothSeparatedFiniteType k A) :
    ∃ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g ∧
      IsConservative (Prestack.underlyingPullback g) := by
  obtain ⟨s, hs⟩ := Prestack.exists_isToDeRham (F.obj A)
  obtain ⟨φ, hφ, hr⟩ := exists_deRham_schemeDeRham (θ.app A)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ A)) hs
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hφe := Prestack.isEquivalence_underlying_pullback_of_fibrewise φ hφ
  refine ⟨s ≫ φ, hr, (congrArg IsConservative (Prestack.underlyingPullback_comp s φ)).mpr
    fun _ _ a ha => hφe.isInvertibleEdge_of_map a ?_⟩
  exact isConservative_underlyingPullback_toDeRham (F := (smoothSeparatedFiniteType k).ι ⋙ F)
    (smoothStackMap F θ) ⟨A, hA⟩ (hθ A) hs (a.map _) (isInvertibleEdge_of_edge_eq rfl ha)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
  {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)

include hθ in
/-- **A multiplicative kernel that is trivial on the curve without its point is trivial** after
the connections along `A` are forgotten. -/
theorem pullbackClass_reduction_eq_one :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {D : Over (Spec (CommRingCat.of k))} {Pd : RigidifiedLineBundle η[A] D},
      IsDualAbelianVariety A D Pd →
    ∀ (φ : D ≅ A) {U : RigidifiedLineBundle p A}, (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U →
      (∀ (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ D),
        Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (Autoduality.curveMap r ▷ T).left).obj
            ((Scheme.Modules.pullback (A ◁ y).left).obj Pd.bundle.1))) →
    ∀ {W : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsReduced W.left]
      [LocallyOfFiniteType W.hom]
      {K : (QCoh (Prestack.prod (F.obj W) (schemeDeRham A)) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ K →
      pullbackClass (prodDeRhamMap (F.obj W) μ[A]) (sheafClass K) =
        pullbackClass (prodDeRhamMap (F.obj W) (fst A A)) (sheafClass K) *
          pullbackClass (prodDeRhamMap (F.obj W) (snd A A)) (sheafClass K) →
      (∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
        Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
        pullbackClass (prodDeRhamMap (F.obj W) (j ≫ Autoduality.curveMap r)) (sheafClass K) = 1) →
    ∀ ψ : ∀ Y : (qcsSchemes k).FullSubcategory,
        Y.obj.left.LineClass →* SheafClasses (F.obj Y.obj),
      (∀ Y, Function.Injective (ψ Y)) →
      (∀ (Y : (qcsSchemes k).FullSubcategory) (N : (QCoh (F.obj Y.obj) : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (F.obj Y.obj) N → ∃ b, ψ Y b = sheafClass N) →
      (∀ (Y Y' : (qcsSchemes k).FullSubcategory) (f : Y' ⟶ Y) (b : Y.obj.left.LineClass),
        ψ Y' (along f.hom b) = pullbackClass (F.map f.hom) (ψ Y b)) →
    qcsSchemes k A → qcsSchemes k W → ∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g →
      pullbackClass (Prestack.prod.map (𝟙 (F.obj W)) g) (sheafClass K) = 1 := by
  let := jacobianGrpObj C p r
  intro _ D Pd hPd φ U hU hφ W _ _ K hK hμ hf ψ hψi hψs hψn hA hW g hg
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : IsProper X.hom := inferInstance
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  let X₀ : (qcsSchemes k).FullSubcategory := ⟨X, ⟨inferInstance, inferInstance⟩⟩
  let A₀ : (qcsSchemes k).FullSubcategory := ⟨A, hA⟩
  let Y : (qcsSchemes k).FullSubcategory := ⟨W, hW⟩
  let cm : X₀ ⟶ A₀ := ObjectProperty.homMk (Autoduality.curveMap r)
  have hsq : IsPullback (snd A W) (fst A W) (toUnit W) (toUnit A) :=
    IsPullback.of_isLimit' ⟨toUnit_unique _ _⟩ (Limits.PullbackCone.IsLimit.mk _
      (fun c => CartesianMonoidalCategory.lift c.snd c.fst)
      (fun c => lift_snd _ _) (fun c => lift_fst _ _)
      fun c m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
        (h₂.trans (lift_fst _ _).symm) (h₁.trans (lift_snd _ _).symm))
  refine injective_pullbackClass _
    (isEquivalence_underlyingPullback_schemeStackProduct F θ hθ _ _ hsq) ?_
  rw [map_one, Prestack.pullbackClass_pullbackClass,
    show Prestack.prod.lift (F.map (snd A W)) (F.map (fst A W)) ≫
        Prestack.prod.map (𝟙 (F.obj W)) g = reductionPair W g from Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Prestack.prod.lift_fst])
      (by rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
        Prestack.prod.lift_snd])]
  obtain ⟨b, hb⟩ := hψs (A₀ ⊗ Y) _ (hK.pullback (reductionPair W g))
  replace hb : ψ (A₀ ⊗ Y) b = pullbackClass (reductionPair W g) (sheafClass K) :=
    hb.trans (Prestack.pullbackClass_sheafClass _ _).symm
  suffices hb1 : b = 1 by rw [← hb, hb1, map_one]
  have hmb := along_mul_of_pullbackClass_prodDeRhamMap_mul hθ hψi hψn (A := A₀) (W := Y) hμ hg hb
  refine eq_one_of_multiplicative_of_forall_fibre r hU hPd φ hφ hmb fun s => ?_
  let x : closedPoints X.left := ⟨p.left.base (IsLocalRing.closedPoint k), by
    have : IsClosedImmersion (p.left ≫ X.hom) := by
      rw [show p.left ≫ X.hom = 𝟙 _ from Over.w p]; infer_instance
    have : IsClosedImmersion p.left := IsClosedImmersion.of_comp _ X.hom
    let : Unique (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Unique (PrimeSpectrum k))
    rw [mem_closedPoints_iff, Subsingleton.elim (IsLocalRing.closedPoint k) default,
      ← Set.range_unique]
    exact p.left.isClosedEmbedding.isClosed_range⟩
  let U₀ : (qcsSchemes k).FullSubcategory := ⟨openOver (punctured x), by
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨inferInstanceAs (QuasiCompact ((punctured x).ι ≫ X.hom)),
      inferInstanceAs (IsSeparated ((punctured x).ι ≫ X.hom))⟩⟩
  let j : U₀ ⟶ X₀ := ObjectProperty.homMk (openι (punctured x))
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion (punctured x).ι)
  obtain ⟨gU, hgU⟩ := exists_isReduction hθ U₀.obj
  have hj : along ((j.hom ≫ cm.hom) ▷ W) b = 1 := hψi (U₀ ⊗ Y)
    ((apply_along_whiskerRight hθ hψn (A := A₀) (W := Y) hg hb (j ≫ cm) hgU).trans
      ((congrArg _ (hf j.hom (Scheme.Opens.range_ι _))).trans ((map_one _).trans (map_one _).symm)))
  refine along_eq_one_of_punctured r hU hPd φ hφ (multiplicative_along s hmb) x
    (nonempty_punctured X.hom x)
    (fun q => congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _))
    ?_
  have e : (j.hom ▷ 𝟙_ _ ≫ Autoduality.curveMap r ▷ 𝟙_ _) ≫ A ◁ s =
      U₀.obj ◁ s ≫ (j.hom ≫ cm.hom) ▷ W := by
    rw [← comp_whiskerRight, ← whisker_exchange]
    rfl
  refine (along_along _ _ _).trans ((along_along _ _ _).trans ?_)
  refine (congrArg (fun m => along m b) e).trans ((along_along _ _ _).symm.trans ?_)
  exact (congrArg _ hj).trans (along_one _)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
