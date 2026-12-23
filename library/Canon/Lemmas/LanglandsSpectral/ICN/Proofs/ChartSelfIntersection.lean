import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.LS.LiftingFibreProduct

/-!
# Locality and deformations of the self-intersection of a chart

The strict self-intersection of the affine of a point is the fibre product by paths, as the map of
the affine is a left fibration.  So it is Postnikov local when the prestack is, and its deformations
are connected over `T ⊕ N[n]`, `n ≥ 1`, when the affine is smooth, those of the prestack are
connected for `n ≥ 1` and the affine lifts deformations over `T ⊕ N`.

## Main results

* `LanglandsSpectral.isPostnikovLocal_of_isEquivalenceOver`: locality passes along equivalences.
* `LanglandsSpectral.isEquivalenceOver_selfIntersection`: the comparison.
* `LanglandsSpectral.isPostnikovLocal_selfIntersection`,
  `LanglandsSpectral.injectiveOnShift_selfIntersection`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet (overFibreMap leftFibrations IsLocalAlong)

noncomputable section

namespace LanglandsSpectral

section Generic

variable {B : SSet.{u}}

/-- Locality passes along equivalences of left fibrations over the base. -/
theorem isLocalAlong_of_isEquivalenceOver {T T' X Y : Over B} (g : T ⟶ T')
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (φ : X ⟶ Y)
    (hφ : IsEquivalenceOver X.hom Y.hom φ.left) (h : IsLocalAlong g Y) : IsLocalAlong g X := by
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp] at h ⊢
  have := fun {K : SSet.{u}} (p : K ⟶ B) => hX.kanComplex_mapOver p
  have := fun {K : SSet.{u}} (p : K ⟶ B) => hY.kanComplex_mapOver p
  rw [SSet.isEquivalence_iff_isWeakEquivalence] at h ⊢
  have w : ∀ {K : SSet.{u}} (p : K ⟶ B),
      HigherCat.IsWeakEquivalence (mapOver.postcomp p φ.left (Over.w φ)) := fun p =>
    mapOver.isWeakEquivalence_postcomp_of_fibrewise p hX hY φ.left (Over.w φ) fun s =>
      have := hX.innerFibration
      have := hY.innerFibration
      have := kanComplex_fibre_of_leftFibration hX (p.app _ s)
      have := kanComplex_fibre_of_leftFibration hY (p.app _ s)
      have := HigherCat.kanComplex_stdSimplex_zero.{u}
      (SSet.isEquivalence_iff_isWeakEquivalence _).1 (hφ.isEquivalence_baseChange
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  refine HigherCat.IsWeakEquivalence.of_comp_right (w T.hom) ?_
  rw [← mapOver.postcomp_precomp]
  exact (w T'.hom).comp h

/-- The strict fibre product along a left fibration is the one by paths. -/
theorem isEquivalenceOver_selfIntersection [SSet.Quasicategory B] {S W : Over B} (σ : S ⟶ W)
    (hS : leftFibrations S.hom) (hW : leftFibrations W.hom) (hσ : leftFibrations σ.left) :
    IsEquivalenceOver (pullback.fst σ.left σ.left ≫ S.hom) (InfinityCat.pathFibreProduct σ σ).hom
      (pathFibreProduct.lift
        (Over.homMk (pullback.fst σ.left σ.left) rfl :
          Over.mk (pullback.fst σ.left σ.left ≫ S.hom) ⟶ S)
        (Over.homMk (pullback.snd σ.left σ.left) (by
          change _ ≫ S.hom = pullback.fst σ.left σ.left ≫ S.hom
          rw [← Over.w σ, pullback.condition_assoc]))
        (Over.OverMorphism.ext pullback.condition)).left := by
  let T : Over B := Over.mk (pullback.fst σ.left σ.left ≫ S.hom)
  let a : T ⟶ S := Over.homMk (pullback.fst σ.left σ.left) rfl
  let b : T ⟶ S := Over.homMk (pullback.snd σ.left σ.left) (by
    change _ ≫ S.hom = pullback.fst σ.left σ.left ≫ S.hom
    rw [← Over.w σ, pullback.condition_assoc])
  have hab : a ≫ σ = b ≫ σ := Over.OverMorphism.ext pullback.condition
  have hT₀ : leftFibrations T.hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) σ.left σ.left hσ) hS
  refine isEquivalenceOver_of_isWeakEquivalence_fibres hT₀
    (pathFibreProduct.leftFibrations_hom _ _ hS hS hW) (pathFibreProduct.lift a b hab) fun s => ?_
  have := kanComplex_fibre_of_leftFibration hS s
  have := kanComplex_fibre_of_leftFibration hW s
  have hσs : leftFibrations (overFibreMap σ s) := by
    refine MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.flip ?_ : IsPullback (pullback.fst S.hom (SSet.const (X := Δ[0]) s))
        (overFibreMap σ s) σ.left (pullback.fst W.hom (SSet.const (X := Δ[0]) s))) hσ
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback W.hom _).flip
    rw [show overFibreMap σ s ≫ pullback.snd _ _ = pullback.snd _ _ from
      (pullback.lift_snd _ _ _).trans (Category.comp_id _), Over.w σ]
    exact (IsPullback.of_hasPullback S.hom _).flip
  have := hσs.fibration_of_kanComplex
  have hT := pathFibreProduct.isPullback_pullbackFibreMap (a := a) (c := b) (f := σ) (g := σ)
    (IsPullback.of_hasPullback σ.left σ.left) (SSet.const (X := Δ[0]) s)
  exact (pathFibreProduct.isWeakEquivalence_fibre_lift_iff σ σ hS hS hW a b hab s).2
    (.of_isWeakEquivalence_lift hT.w
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left hT))

end Generic

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] in
/-- Postnikov locality passes along equivalences over animated algebras. -/
theorem isPostnikovLocal_of_isEquivalenceOver [Algebra ℚ k]
    {X Y : Over (animatedAlgebras k : SSet.{u + 1})} (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (φ : X ⟶ Y) (hφ : IsEquivalenceOver X.hom Y.hom φ.left)
    (h : IsPostnikovLocal Y) : IsPostnikovLocal X where
  tower A hA hs := ⟨isLocalAlong_of_isEquivalenceOver _ hX hY φ hφ (h.tower A hA hs).1,
    fun n => isLocalAlong_of_isEquivalenceOver _ hX hY φ hφ ((h.tower A hA hs).2 n)⟩
  split T _ _ N _ _ _ _ _ _ m :=
    isLocalAlong_of_isEquivalenceOver _ hX hY φ hφ (h.split T N m)

variable {X : DerivedGeometry.Prestack k} (x : DiscretePoint X.proj)

/-- The self-intersection of the affine of a point. -/
abbrev selfIntersection : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (pullback.fst (chartMap X x.pt) (chartMap X x.pt) ≫ chartMap X x.pt ≫ X.proj)

omit [CharZero k] in
/-- The self-intersection is a left fibration over animated algebras. -/
theorem leftFibrations_selfIntersection : leftFibrations (selfIntersection x).hom := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hσ : leftFibrations (chartMap X x.pt) := altSlice.leftFibrations_forget _
  exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ hσ)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ X.property)

/-- **The self-intersection of a chart is Postnikov local.** -/
theorem isPostnikovLocal_selfIntersection (hX : IsPostnikovLocal X.obj) :
    IsPostnikovLocal (selfIntersection x) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hσ : leftFibrations (pointSliceMap x).left := altSlice.leftFibrations_forget _
  have hS : leftFibrations (pointSlice x).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ X.property
  exact isPostnikovLocal_of_isEquivalenceOver (leftFibrations_selfIntersection x)
    (pathFibreProduct.leftFibrations_hom _ _ hS hS X.property) _
    (isEquivalenceOver_selfIntersection (pointSliceMap x) hS X.property hσ)
    ((isPostnikovLocal_pointSlice x).pathFibreProduct hS hS X.property
      (isPostnikovLocal_pointSlice x) hX _ _)

/-- **The self-intersection of a smooth chart has connected deformations** when the prestack has
them above degree zero and the chart lifts deformations in degree zero. -/
theorem injectiveOnShift_selfIntersection [Algebra.Smooth k x.R] (hX : IsPostnikovLocal X.obj)
    (hf : LiftsDeformations (pointSliceMap x) 0)
    (hiX : ∀ n : ℕ, InjectiveOnShift X.obj (n + 1 : ℕ)) (n : ℕ) :
    InjectiveOnShift (selfIntersection x) (n + 1 : ℕ) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hσ : leftFibrations (pointSliceMap x).left := altSlice.leftFibrations_forget _
  have hS : leftFibrations (pointSlice x).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ X.property
  refine InjectiveOnShift.of_isEquivalenceOver ?_ (leftFibrations_selfIntersection x)
    (pathFibreProduct.leftFibrations_hom _ _ hS hS X.property) _
    (isEquivalenceOver_selfIntersection (pointSliceMap x) hS X.property hσ)
  have hiS := injectiveOnShift_pointSlice x n
  rw [Nat.cast_add, Nat.cast_one] at hiS ⊢
  cases n with
  | zero =>
    exact InjectiveOnShift.pathFibreProduct_of_lifts _ _ hS hS X.property 0 hiS hiS
      (by rwa [Nat.cast_zero]) (isPostnikovLocal_pointSlice x) hX
  | succ m =>
    have hi : InjectiveOnShift X.obj (((m + 1 : ℕ) : ℤ) + 1) := by
      have := hiX (m + 1)
      rwa [Nat.cast_add (m + 1) 1, Nat.cast_one] at this
    exact InjectiveOnShift.pathFibreProduct _ _ hS hS X.property (m + 1) hiS hiS hi (hiX m) hX

end LanglandsSpectral

end
