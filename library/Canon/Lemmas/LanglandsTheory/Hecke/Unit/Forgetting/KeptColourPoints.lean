import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.LanglandsTheory.Family.KeepColoursCoCartesian
import Canon.Lemmas.LanglandsTheory.Family.KeptPositions
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack

/-!
# The points over a colour operation are the colour points

If the points among kept colours embed into all points and every point over kept operations is one
of them, then at each kept operation the kept points are all points.  The chains over an operation
with a colour as output are exactly the chains on discs, so this holds for the colour points of
the automorphic spaces; as the base of both is a left fibration, the two are equivalent over it,
which is the hypothesis of descent to the kept positions.

## Main results

* `LanglandsTheory.isIso_keptPointsAt`
* `LanglandsTheory.isIso_keptPointsAt_keptColourDgPoints`,
  `LanglandsTheory.isEquivalenceOver_keptPointsAt_keptColourDgPoints`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsSpectral (operationPoints mono_keptColourDgPoints leftFibrations_localOperations
  isPullback_lift_const)

noncomputable section

namespace LanglandsTheory

section

variable {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}}
  {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B W W' : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

include hβ in
/-- The kept points at an operation lie over the base. -/
theorem keptPointsAt_base (κ : KeptOperation ι) :
    keptPointsAt ι α hω κ ≫ operationPoints.base ω β _ = operationPoints.base ω' β' _ :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((toKeptPoints ι κ ≫= hβ).trans (pullback.lift_snd_assoc _ _ _ _)))

/-- **If the kept points are exactly the points over kept operations, at each kept operation they
are all points.** -/
theorem isIso_keptPointsAt [Mono α]
    (hfull : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d)
      (τ : ComposableArrows (KeptOperation ι) d.unop.len),
      ω.app d w = τ ⋙ KeptOperation.toWhole ι → ∃ a, α.app d a = w)
    (hinj : ∀ {n : ℕ} {τ τ' : ComposableArrows (KeptOperation ι) n},
      τ ⋙ KeptOperation.toWhole ι = τ' ⋙ KeptOperation.toWhole ι → τ = τ')
    (κ : KeptOperation ι) : IsIso (keptPointsAt ι α hω κ) := by
  have hb : ∀ d, Function.Bijective ((keptPointsAt ι α hω κ).app d) := by
    intro d
    let K : Δ[0] ⟶ nerve (Operation π) :=
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ))
    let K' : Δ[0] ⟶ nerve (Operation π') :=
      SSet.const (nerveEquiv.symm ((KeptOperation.toKept ι).obj κ))
    have h₁ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (show keptPointsAt ι α hω κ ≫ pullback.fst _ _ = pullback.fst _ _ from
        pullback.lift_fst _ _ _) d) z
    have h₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (show keptPointsAt ι α hω κ ≫ pullback.snd _ _ = toKeptPoints ι κ ≫ α from
        pullback.lift_snd _ _ _) d) z
    have k₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (show toKeptPoints ι κ ≫ pullback.snd (nerveMap (KeptOperation.toKept ι)) ω' =
        (pullback.snd _ _ : operationPoints ω' _ ⟶ W') from
        pullback.lift_snd _ _ _) d) z
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
        ((h₁ x).symm.trans ((congrArg _ h).trans (h₁ y))) ?_
      have hα := (mono_iff_injective (α.app d)).1 inferInstance
      exact (k₂ x).symm.trans ((congrArg _ (hα ((h₂ x).symm.trans
        ((congrArg _ h).trans (h₂ y))))).trans (k₂ y))
    · let c : ComposableArrows (KeptOperation ι) d.unop.len :=
        (SSet.const (nerveEquiv.symm κ) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (KeptOperation ι)).app d
          ((pullback.fst (SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ)) :
            Δ[0] ⟶ nerve (Operation π)) ω).app d z)
      have hc : ω.app d ((pullback.snd (SSet.const (nerveEquiv.symm
            ((KeptOperation.toWhole ι).obj κ)) : Δ[0] ⟶ nerve (Operation π)) ω).app d z) =
          c ⋙ KeptOperation.toWhole ι := by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := K) (g := ω)) d) z).symm.trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((SSet.const_comp (nerveEquiv.symm κ) (nerveMap (KeptOperation.toWhole ι))).trans
            (congrArg SSet.const (ComposableArrows.ext₀ rfl))) d) _).symm
      obtain ⟨a, ha⟩ := hfull d _ c hc
      have hfa : (pullback.fst (nerveMap (KeptOperation.toKept ι)) ω').app d a = c :=
        hinj ((ConcreteCategory.congr_hom (NatTrans.congr_app hω d) a).symm.trans
          ((congrArg (ω.app d) ha).trans hc))
      have hop : (SSet.const (nerveEquiv.symm ((KeptOperation.toKept ι).obj κ)) :
            Δ[0] ⟶ nerve (Operation π')).app d ((pullback.fst K ω).app d z) =
          ω'.app d ((pullback.snd (nerveMap (KeptOperation.toKept ι)) ω').app d a) := by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := nerveMap (KeptOperation.toKept ι)) (g := ω')) d) a)
        refine Eq.trans ?_ (congrArg ((nerveMap (KeptOperation.toKept ι)).app d) hfa).symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (show (SSet.const (nerveEquiv.symm κ) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
              nerveMap (KeptOperation.toKept ι) = K' from
            (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))) d)
          ((pullback.fst K ω).app d z)).symm
      obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback K' ω') _ _ hop
      have hxa : (toKeptPoints ι κ).app d x = a := by
        refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ((k₂ x).trans hx₂)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (show toKeptPoints ι κ ≫ pullback.fst (nerveMap (KeptOperation.toKept ι)) ω' =
              (pullback.fst K' ω' : operationPoints ω' _ ⟶ Δ[0]) ≫ SSet.const (nerveEquiv.symm κ) from
            pullback.lift_fst _ _ _) d) x).trans ?_
        exact (congrArg ((SSet.const (nerveEquiv.symm κ) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (KeptOperation ι)).app d) hx₁).trans hfa.symm
      refine ⟨x, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ((h₁ x).trans hx₁) ?_⟩
      exact (h₂ x).trans ((congrArg _ hxa).trans ha)
  have : ∀ d, IsIso ((keptPointsAt ι α hω κ).app d) := fun d => (isIso_iff_bijective _).2 (hb d)
  exact NatIso.isIso_of_isIso_app _

/-- Points that form a left fibration over operations and a base form, at each operation, one over
the base. -/
theorem leftFibrations_operationPoints_base (h : leftFibrations (lift ω β)) (ρ : Operation π) :
    leftFibrations (operationPoints.base ω β ρ) := by
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (f' := (pullback.snd _ _ : operationPoints ω ρ ⟶ W))
    (f := lift (SSet.const (nerveEquiv.symm ρ : (nerve (Operation π)) _⦋0⦌)) (𝟙 B)) (g := lift ω β)
    (IsPullback.of_bot ?_ ?_ (isPullback_lift_const _)) h
  · rw [lift_fst, stdSimplex.isTerminalObj₀.hom_ext
      (operationPoints.base ω β ρ ≫ stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _)]
    exact (IsPullback.of_hasPullback _ _).flip
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← pullback.condition,
        SSet.comp_const]
    · erw [Category.assoc, lift_snd]

include hβ in
/-- The kept points are then equivalent to all points over a base over which they form a left
fibration. -/
theorem isEquivalenceOver_keptPointsAt (κ : KeptOperation ι)
    [IsIso (keptPointsAt ι α hω κ)]
    (h : leftFibrations (operationPoints.base ω' β' ((KeptOperation.toKept ι).obj κ))) :
    IsEquivalenceOver (operationPoints.base ω' β' _) (operationPoints.base ω β _)
      (keptPointsAt ι α hω κ) := by
  have h' : leftFibrations (operationPoints.base ω β ((KeptOperation.toWhole ι).obj κ)) :=
    (MorphismProperty.arrow_mk_iso_iff (leftHornInclusions.{u + 1}.rlp)
      (Arrow.isoMk (asIso (keptPointsAt ι α hω κ)) (Iso.refl B)
        (by simpa using keptPointsAt_base ι α hω hβ κ))).1 h
  exact isEquivalenceOver_of_overIso (X := Over.mk _) (Y := Over.mk _) h h'
    (Over.isoMk (asIso (keptPointsAt ι α hω κ)) (keptPointsAt_base ι α hω hβ κ))

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The points over an operation with a colour as output are the colour points.** -/
theorem isIso_keptPointsAt_keptColourDgPoints
    (κ : KeptOperation HeckeActionOperad.algebraEmbedding.{u + 1}) :
    IsIso (keptPointsAt HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) κ) := by
  have := mono_keptColourDgPoints χ hχ
  refine isIso_keptPointsAt _ _ _ (exists_keptColourDgPoints_eq χ hχ) (fun h => ?_) κ
  have : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).Faithful :=
    ⟨fun e => e⟩
  exact nerveMap_app_injective (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1})
    (fun _ _ e => colourOperation_whole_injective e) (op ⦋_⦌) h

/-- **The kept colour points are equivalent over the algebras to the points over their
operation.** -/
theorem isEquivalenceOver_keptPointsAt_keptColourDgPoints
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (κ : KeptOperation HeckeActionOperad.algebraEmbedding.{u + 1}) :
    IsEquivalenceOver
      (operationPoints.base (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) _)
      (operationPoints.base (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) _)
      (keptPointsAt HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) κ) := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ κ
  exact @isEquivalenceOver_keptPointsAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) κ this
    (leftFibrations_operationPoints_base (leftFibrations_localOperations hL) _)

end LanglandsTheory

end
