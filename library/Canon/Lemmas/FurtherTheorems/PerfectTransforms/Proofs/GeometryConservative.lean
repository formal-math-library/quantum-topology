import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryTransform
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.RestrictionConservative

/-!
# Linear functors to an affine one are determined over it

Let `Y` be a prestack with affine diagonal over a commutative ring, `v : s ⟶ Y` a map from an
affine one and `f : X ⟶ Y` any map, with projection `p` from the fibre product to `X`.  Restriction
along pushforward by `p` of functors from sheaves on `X` to sheaves on `s`, linear over sheaves on
`Y`, is conservative.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isConservative_linearRestriction_of_isExchangeEquivalence`: for
  symmetric monoidal functors with base change.
* `FurtherTheorems.PerfectTransforms.isConservative_restriction_fst`: for sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.leftModuleOfFunctor IntegralKernel

namespace FurtherTheorems.PerfectTransforms

section Abstract

variable {A B C E : SymmetricMonoidalInfinityCategory.{u}} {af : A.total ⟶ B.total}
  {ag : A.total ⟶ C.total} {ah : B.total ⟶ E.total} {bh : C.total ⟶ E.total}
  (haf : IsSymmetricMonoidalFunctor A B af) (hag : IsSymmetricMonoidalFunctor A C ag)
  (hah : IsSymmetricMonoidalFunctor B E ah) (hbh : IsSymmetricMonoidalFunctor C E bh)
  (hsq : af ≫ ah = ag ≫ bh) {Gg : underlyingQCat C ⟶ underlyingQCat A}
  (adjg : InfinityCat.Adjunction (underlyingFunctor hag) Gg)
  {Gh : underlyingQCat E ⟶ underlyingQCat B}
  (adjh : InfinityCat.Adjunction (underlyingFunctor hah) Gh)
  (hbc : IsExchangeEquivalence adjg adjh (underlyingFunctor haf) (underlyingFunctor hbh)
    (CartesianMonoidalCategory.fst _ Δ[1] ≫ (underlyingFunctor haf ≫ underlyingFunctor hah).hom))

include hsq hbc in
/-- Base change gives the value at the unit of one right adjoint from that of the other. -/
theorem nonempty_iso_rightAdjoint_unit {Γ} (a : colourMap hag ⊣ Γ) {Γ'} (a' : colourMap hah ⊣ Γ') :
    Nonempty ((colourMap haf).obj (Γ.obj (𝟙_ _)) ≅ Γ'.obj (𝟙_ _)) := by
  obtain ⟨e, -, he⟩ := exists_strictColourSquare hag haf hbh hah hsq
  have hu := underlyingFunctor_square hag haf hbh hah hsq
  have := isIso_exchangeMap hag haf hbh hah _ (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adjg adjh hbc a a' e.hom
    (fun k => by
      obtain ⟨h, hh⟩ := he (colourAt _ k)
      rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
      rfl) (𝟙_ _)
  exact ⟨asIso (CategoryTheory.Adjunction.exchangeMap a a' e.hom (𝟙_ _)) ≪≫
    Functor.mapIso _ (Functor.Monoidal.εIso (colourMap hbh)).symm⟩

variable {f : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  {h : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}

include hsq hbc haf hbh in
/-- **Restriction of linear functors along a right adjoint with base change and projection formula
is conservative.** -/
theorem isConservative_linearRestriction_of_isExchangeEquivalence
    (hfc : f ≫ Limits.pullback.fst B.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hgc : g ≫ Limits.pullback.fst C.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ ag)
    (hhc : h ≫ Limits.pullback.fst E.proj (NDelta.cut 1) =
      Limits.pullback.fst B.proj (NDelta.cut 1) ≫ ah)
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
    (hh : IsMonoidalFunctor (associativeMonoidal B.proj) (associativeMonoidal E.proj) h)
    (hpf : SatisfiesProjectionFormula hah adjh)
    {φ : leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h)}
    (hφ : φ ≫ arrow (associativeMonoidal E.proj) (f ≫ h) =
      arrow (associativeMonoidal B.proj) f ≫ (ihom (Δ[1] : SSet.{u})).map h)
    {hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal B.proj) f)}
    {hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h))}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h) ⟶
      leftModuleOfFunctor (associativeMonoidal B.proj) f}
    {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hr : IsLinearAdjunction (associativeMonoidal A.proj) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
      (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal E.proj) (f ≫ h)) adj)
    {P : (leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g) → Prop}
    {Q : (leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g) → Prop}
    (hPQ : ∀ G, IsLinearFunctor (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g) G →
        P G → Q (R ≫ G)) :
    IsConservative (linearRestriction (s := toAlgebra (associativeMonoidal C.proj) g) hr.2.1
      hPQ) := by
  have := isLeftAdjoint_colourFunctor hag adjg
  have := isLeftAdjoint_colourFunctor hah adjh
  let a := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hag)
  let a' := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hah)
  obtain ⟨i⟩ := nonempty_iso_rightAdjoint_unit haf hag hah hbh hsq adjg adjh hbc a a'
  exact isConservative_linearRestriction haf hag hah hfc hgc hhc hf hg hh hφ hr a a'
    (isIso_projectionMap hah adjh hpf a') i hPQ

end Abstract

variable {k : Type u} [CommRing k] {X Y s : Prestack k} (hY : HasAffineDiagonal Y.proj)
  {o : s.points _⦋0⦌} (ho : IsStronglyInitial o) (f : X ⟶ Y) (v : s ⟶ Y)

include hY ho in
/-- The projection to the other factor from the fibre product with a map from an affine has perfect
fibres. -/
theorem isPerfectQC_fibreProduct_fst (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ X) :
    IsPerfectQC (fibreProduct a (fibreProduct.fst f v)) := by
  rw [isPerfectQC_fibreProduct_comm, isPerfectQC_fibreProduct_fst_iff]
  exact isPerfectQC_fibreProduct_of_hasAffineDiagonal hY ho v A (a ≫ f)

include hY ho in
/-- **Restriction of linear functors along pushforward from the fibre product with an affine is
conservative.** -/
theorem isConservative_restriction_fst
    {φ : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f v)))
        (qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f v))}
    (hφ : φ ≫ arrow _ _ = arrow _ _ ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (qcMonoidalPullback (fibreProduct.fst f v)))
    {hM hN R} {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩)
      (ObjectProperty.homMk φ) (ObjectProperty.homMk R)}
    (hr : IsLinearAdjunction (associativeMonoidal (qcProj Y)) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (toAlgebra (associativeMonoidal (qcProj (fibreProduct f v)))
        (qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f v))) adj)
    {P : (leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement v)))
        (qcMonoidalPullback (pathReplacement.proj v))) → Prop}
    {Q : (leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f v)))
        (qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f v)) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement v)))
        (qcMonoidalPullback (pathReplacement.proj v))) → Prop}
    (hPQ : ∀ G, IsLinearFunctor (associativeMonoidal (qcProj Y))
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement v)))
        (qcMonoidalPullback (pathReplacement.proj v))) G → P G → Q (R ≫ G)) :
    IsConservative (linearRestriction
      (s := toAlgebra (associativeMonoidal (qcProj (pathReplacement v)))
        (qcMonoidalPullback (pathReplacement.proj v))) hr.2.1 hPQ) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hs := fun {U V : Prestack k} (e : U ⟶ V) => isSymmetricMonoidalFunctor_qcPullback hq e
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hv := isPerfectQC_fibreProduct_of_hasAffineDiagonal hY ho v
  obtain ⟨Gp, adjp, -, -⟩ := exists_qcPushforward_fst hq v hv (𝟙 Y)
  obtain ⟨Gb, adjb, -, hpf⟩ := exists_qcPushforward_of_perfect_fibres hq (fibreProduct.fst f v)
    (isPerfectQC_fibreProduct_fst hY ho f v)
  exact isConservative_linearRestriction_of_isExchangeEquivalence (A := qcMonoidal hq Y)
    (B := qcMonoidal hq X) (C := qcMonoidal hq (pathReplacement v))
    (E := qcMonoidal hq (fibreProduct f v)) (hs f) (hs (pathReplacement.proj v))
    (hs (fibreProduct.fst f v)) (hs (fibreProduct.toPathReplacement f v))
    (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj]) adjp adjb
    (isExchangeEquivalence_toPathReplacement hq v hv f adjp adjb)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _) (hm f) (hm _) (hm _) hpf hφ hr hPQ

end FurtherTheorems.PerfectTransforms
