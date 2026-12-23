import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuotientStackAtlas
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuasiAffineFunctions
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientFunctionsPerfect

/-!
# The quotient stack of a smooth quasi-affine scheme is perfect

The fibre over the trivial torsor of a stack universal under the points of `[F/G]` is the stack of
the scheme, so for a quasi-affine scheme the quotient stack is perfect.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Corollary 3.22.

## Main results

* `LanglandsSpectral.exists_isQuotientStack_schemeStack`: the stack of the scheme over it.
* `LanglandsSpectral.isPerfectArtinStack_quotientModel`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {A : ActedFunctor (affineGroupFunctor k H)}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (α : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj X)
  {BG W : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (hη : IsClassifyingStack k H η) {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
  (hη' : IsUniversalMapTo IsDerivedStack η') (φ : W.obj ⟶ BG.obj) (hφ : leftFibrations φ.left)
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)

include α hη hη' hφ hfac in
/-- **A fibred model of the quotient stack is the quotient of the stack of the scheme.** -/
theorem exists_isQuotientStack_schemeStack :
    ∃ (P : DerivedGeometry.Prestack k) (ηP : (schemeOrdinaryPoints k).obj X ⟶ P.obj) (q : P ⟶ W),
      IsUniversalMapTo IsDerivedStack ηP ∧
        InfinityCat.IsEquivalence (schemeOnClassicalPoints ηP) ∧ IsQuotientStack k H q := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.obj.left := quasicategory_of_leftFibrations BG.property
  let v := torsorVertex H η
  let σ := sliceEnd v
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have hsnd : leftFibrations (pullback.snd φ.left σ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) φ.left σ hφ
  let P : DerivedGeometry.Prestack k :=
    ⟨Over.mk (pullback.snd φ.left σ ≫ σ ≫ BG.obj.hom),
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hsnd
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ BG.property)⟩
  have hPW : pullback.fst φ.left σ ≫ W.obj.hom = P.obj.hom := by
    rw [← Over.w φ, pullback.condition_assoc]
    rfl
  have huniv := isUniversalMapTo_quotientFibreMap η φ hfac hη.2.1 hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_torsorVertex hT η hη.2.1 V hV)
    (fun R => isInitialOver_torsorArrows_of_finiteType hη R)
  let ψ : (schemeOrdinaryPoints k).obj X ⟶ (ClassicalPrestack.ofFunctor A.space).animatedPoints :=
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.inv)
  have : IsIso ψ := ⟨ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α.hom),
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.inv ≫ α.hom)) = _
      rw [α.inv_hom_id]; rfl,
    by
      change ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap
        (α.hom ≫ α.inv)) = _
      rw [α.hom_inv_id]; rfl⟩
  let ηP : (schemeOrdinaryPoints k).obj X ⟶ P.obj := ψ ≫ quotientFibreMap η η' φ hfac
  have hηP : IsUniversalMapTo IsDerivedStack ηP :=
    ⟨huniv.1, huniv.2.1, fun V hV hPV =>
      (isLocalAlong_of_isIso hV ψ).comp (huniv.2.2 V hV hPV)⟩
  obtain ⟨E, hE, hEfst⟩ := exists_equivalence_pointFibreProduct BG.property φ hφ v
  let e : P.obj ⟶ basePointFibre φ v := Over.homMk E <| by
    change E ≫ (pointFibreProduct φ.left v).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ W.obj.hom = _
    rw [← Category.assoc _ _ W.obj.hom, ← Category.assoc E, hEfst]
    exact hPW
  exact ⟨P, ηP, ObjectProperty.homMk (e ≫ basePointFibre.fst φ v), hηP,
    isEquivalence_schemeOnClassicalPoints hT ηP hηP, hη'.2.1, BG, η, φ, e, hη, hE, rfl⟩

include α hη hη' hφ hfac in
/-- **A fibred model of the quotient stack of a smooth quasi-affine scheme is perfect.** -/
theorem isPerfectArtinStack_quotientModel [AlgebraicGeometry.IsSeparated X.hom]
    [AlgebraicGeometry.Smooth X.hom] [X.left.IsQuasiAffine] : IsPerfectArtinStack W := by
  obtain ⟨P, ηP, q, hηP, hcl, hq⟩ := exists_isQuotientStack_schemeStack α hη hη' φ hφ hfac
  obtain ⟨J, f, hf, haff, hfield⟩ := exists_functions_schemeStack hηP hcl
  exact isPerfectArtinStack_of_quotient_functions hq
    (isArtinStack_quotientModel α hη hη' φ hφ hfac).1
    (isQuasiCompactScheme_of_schemeOnClassicalPoints hηP hcl)
    (hasAffineDiagonal_of_schemeOnClassicalPoints hηP hcl) f hf haff hfield

end LanglandsSpectral

end
