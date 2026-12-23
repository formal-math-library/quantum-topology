import Canon.Lemmas.FurtherTheory.EnvelopingAlgebra.AssociativeFunctor
import Canon.Lemmas.FurtherTheory.EnvelopingAlgebra.StableAlgebra
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Balanced
import Canon.Lemmas.FurtherTheory.ZeroTensor

/-!
# Exterior products of symmetric monoidal functors

For symmetric monoidal functors the exterior product of the underlying monoidal functors is, on
pairs, the tensor product of the symmetric monoidal infinity-category.  So a tensor product `T` of
algebras `B` and `C` over `A` has the universal property of a pushout: maps of algebras `b : B ⟶ E`
and `c : C ⟶ E` that agree on `A` extend to `T`.

## Main results

* `FurtherTheory.ExteriorProduct.exists_pairs_associative`
* `FurtherTheory.ExteriorProduct.exists_extension`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory.ExteriorProduct

/-- The monoidal functor of a symmetric monoidal functor on underlying infinity-categories. -/
theorem fibreMap_associativeFunctor {B E : SSet.{u}} {qB : B ⟶ NFin.{u}} {qE : E ⟶ NFin.{u}}
    {b : B ⟶ E} (hb : b ≫ qE = qB)
    (h : associativeFunctor b hb ≫ associativeMonoidal qE = associativeMonoidal qB) :
    fibreMap (associativeFunctor b hb) h (NDelta.corolla.{u} 1) ≫ associativeUnderlying qE =
      associativeUnderlying qB ≫ fibreMap b hb (NFin.pt 1) := by
  have h' : associativeFunctor b hb ≫ Limits.pullback.fst qE (NDelta.cut 1) =
      Limits.pullback.fst qB (NDelta.cut 1) ≫ b := Limits.pullback.lift_fst _ _ _
  refine (cancel_mono (underlying qE).ι).1 ?_
  simp only [associativeUnderlying, fibreMap, Category.assoc, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc, h']

variable {A B C : SSet.{u}} {qA : A ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}
  [IsSymmetricMonoidal qA] [IsSymmetricMonoidal qB] [IsSymmetricMonoidal qC] {f : A ⟶ B} {g : A ⟶ C}

/-- The pairs of an object of `B` and one of `C` are objects of the bar construction, and on them
the exterior product of any two symmetric monoidal functors is the tensor product of the images. -/
theorem exists_pairs_associative (hf : IsSymMonFunctor qA qB f) (hg : IsSymMonFunctor qA qC g) :
    ∃ s : (underlying qB : SSet.{u}) ⊗ (underlying qC : SSet.{u}) ⟶
        functorBar (associativeMonoidal qB) (associativeMonoidal qC) (associativeFunctor f hf.1)
          (associativeFunctor g hg.1),
      ∀ {E : SSet.{u}} {qE : E ⟶ NFin.{u}} (hE : IsSymmetricMonoidal qE) {b : B ⟶ E} {c : C ⟶ E}
        (hb : b ≫ qE = qB) (hc : c ≫ qE = qC)
        {μ : (underlying qE : SSet.{u}) ⊗ (underlying qE : SSet.{u}) ⟶ underlying qE}
        (_ : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨E, qE, hE⟩ μ)
        {P : functorBar (associativeMonoidal qB) (associativeMonoidal qC)
          (associativeFunctor f hf.1) (associativeFunctor g hg.1) ⟶
            (deltaUnderlying 1 (associativeMonoidal qE) : SSet.{u})}
        (_ : IsExteriorProduct (associativeMonoidal qB) (associativeMonoidal qC)
          (associativeMonoidal qE) (associativeFunctor f hf.1) (associativeFunctor g hg.1)
          (associativeFunctor b hb) (associativeFunctor c hc) (associativeMonoidal qA) P),
        AreNaturallyEquivalent (s ≫ P ≫ associativeUnderlying qE)
          ((fibreMap b hb (NFin.pt 1) ⊗ₘ fibreMap c hc (NFin.pt 1)) ≫ μ) := by
  have hf' : IsMonoidalFunctor (associativeMonoidal qA) (associativeMonoidal qB)
    (associativeFunctor f hf.1) := ZeroTensor.isMonoidalFunctor_lift hf
  have hg' : IsMonoidalFunctor (associativeMonoidal qA) (associativeMonoidal qC)
    (associativeFunctor g hg.1) := ZeroTensor.isMonoidalFunctor_lift hg
  obtain ⟨s, hs⟩ := exists_pairs (isDeltaMonoidal_associativeMonoidal qA)
    (isDeltaMonoidal_associativeMonoidal qB) (isDeltaMonoidal_associativeMonoidal qC) hf' hg'
  have := isIso_associativeUnderlying qB
  have := isIso_associativeUnderlying qC
  refine ⟨(inv (associativeUnderlying qB) ⊗ₘ inv (associativeUnderlying qC)) ≫ s,
    fun {E qE} hE {b c} hb hc {μ} hμ {P} hP => ?_⟩
  have := isIso_associativeUnderlying qE
  have := hE.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre qE (NFin.pt 1)
  have hb' : associativeFunctor b hb ≫ associativeMonoidal qE = associativeMonoidal qB :=
    Limits.pullback.lift_snd _ _ _
  have hc' : associativeFunctor c hc ≫ associativeMonoidal qE = associativeMonoidal qC :=
    Limits.pullback.lift_snd _ _ _
  have h := ((hs hb' hc' hμ.isMonoidalProduct hP).comp_right (associativeUnderlying qE)).comp_left
    (inv (associativeUnderlying qB) ⊗ₘ inv (associativeUnderlying qC))
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    fibreMap_associativeFunctor, IsIso.inv_hom_id_assoc] at h ⊢
  exact h

/-- The infinity-categories underlying a symmetric monoidal infinity-category and the monoidal one
are equivalent. -/
theorem isEquivalence_associativeUnderlying {V : SSet.{u}} (q : V ⟶ NFin.{u})
    [h : IsSymmetricMonoidal q] : InfinityCat.IsEquivalence (associativeUnderlying q) := by
  have := isIso_associativeUnderlying q
  have := h.isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_fibre q (NFin.pt 1)
  have := quasicategory_fibre (associativeMonoidal q) (NDelta.corolla.{u} 1)
  exact isEquivalence_of_isIso _

/-- The monoidal functor of a symmetric monoidal functor preserves the colimits that this
preserves. -/
theorem preservesSmallColimits_associativeFunctor {B E : SSet.{u}} {qB : B ⟶ NFin.{u}}
    {qE : E ⟶ NFin.{u}} [IsSymmetricMonoidal qB] [IsSymmetricMonoidal qE] {b : B ⟶ E}
    (hb : b ≫ qE = qB) (hbc : SSet.PreservesSmallColimits.{w} (fibreMap b hb (NFin.pt 1)))
    (h : associativeFunctor b hb ≫ associativeMonoidal qE = associativeMonoidal qB) :
    SSet.PreservesSmallColimits.{w}
      (fibreMap (associativeFunctor b hb) h (NDelta.corolla.{u} 1)) := by
  have := isIso_associativeUnderlying qE
  have hαB := isEquivalence_associativeUnderlying qB
  obtain ⟨_, _, -⟩ := id hαB
  obtain ⟨_, _, -⟩ := isEquivalence_associativeUnderlying qE
  rw [← Category.comp_id (fibreMap _ h _), ← IsIso.hom_inv_id (associativeUnderlying qE),
    ← Category.assoc, fibreMap_associativeFunctor]
  exact PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
    hαB.preservesSmallColimits hbc)
    (isEquivalence_of_isIso (inv (associativeUnderlying qE))).preservesSmallColimits

section Extension

variable {A B C T E : SSet.{w + 1}} {qA : A ⟶ NFin} {qB : B ⟶ NFin} {qC : C ⟶ NFin} {qT : T ⟶ NFin}
  {qE : E ⟶ NFin} [IsSymmetricMonoidal qA] [IsSymmetricMonoidal qB] [IsSymmetricMonoidal qC]
  {hqT : IsSymmetricMonoidal qT} {hqE : IsSymmetricMonoidal qE} {f : A ⟶ B} {g : A ⟶ C}
  {jB : B ⟶ T} {jC : C ⟶ T} {b : B ⟶ E} {c : C ⟶ E}

/-- **The universal property among algebras.**  Let the exterior product of `jB` and `jC` exhibit
`T` as the tensor product of `B` and `C` over `A`.  For maps of algebras `b : B ⟶ E` and `c : C ⟶ E`
that agree on `A` there is a functor `φ : T ⟶ E` that preserves small colimits and carries
`jB x ⊗ jC y` to `b x ⊗ c y`. -/
theorem exists_extension (hf : IsSymMonFunctor qA qB f) (hg : IsSymMonFunctor qA qC g)
    (hjB : jB ≫ qT = qB) (hjC : jC ≫ qT = qC)
    {P : functorBar (associativeMonoidal qB) (associativeMonoidal qC)
      (associativeFunctor f hf.1) (associativeFunctor g hg.1) ⟶
        (deltaUnderlying 1 (associativeMonoidal qT) : SSet.{w + 1})}
    (hP : IsExteriorProduct (associativeMonoidal qB) (associativeMonoidal qC)
      (associativeMonoidal qT) (associativeFunctor f hf.1) (associativeFunctor g hg.1)
      (associativeFunctor jB hjB) (associativeFunctor jC hjC) (associativeMonoidal qA) P)
    (hPu : IsStableRelativeTensor.{w} (associativeMonoidal qA)
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal qB) (associativeFunctor f hf.1))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal qC) (associativeFunctor g hg.1)) P)
    (hE : SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal.{w} ⟨E, qE, hqE⟩)
    (hb : IsSymMonFunctor qB qE b) (hc : IsSymMonFunctor qC qE c)
    (hbc : SSet.PreservesSmallColimits.{w} (fibreMap b hb.1 (NFin.pt 1)))
    (hcc : SSet.PreservesSmallColimits.{w} (fibreMap c hc.1 (NFin.pt 1))) (hfg : f ≫ b = g ≫ c)
    {μ : (underlying qT : SSet.{w + 1}) ⊗ (underlying qT : SSet.{w + 1}) ⟶ underlying qT}
    (hμ : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨T, qT, hqT⟩ μ)
    {ν : (underlying qE : SSet.{w + 1}) ⊗ (underlying qE : SSet.{w + 1}) ⟶ underlying qE}
    (hν : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨E, qE, hqE⟩ ν) :
    ∃ φ : (underlying qT : SSet.{w + 1}) ⟶ underlying qE, SSet.PreservesSmallColimits.{w} φ ∧
      AreNaturallyEquivalent
        ((fibreMap jB hjB (NFin.pt 1) ⊗ₘ fibreMap jC hjC (NFin.pt 1)) ≫ μ ≫ φ)
        ((fibreMap b hb.1 (NFin.pt 1) ⊗ₘ fibreMap c hc.1 (NFin.pt 1)) ≫ ν) := by
  have hf' : IsMonoidalFunctor (associativeMonoidal qA) (associativeMonoidal qB)
    (associativeFunctor f hf.1) := ZeroTensor.isMonoidalFunctor_lift hf
  have hg' : IsMonoidalFunctor (associativeMonoidal qA) (associativeMonoidal qC)
    (associativeFunctor g hg.1) := ZeroTensor.isMonoidalFunctor_lift hg
  have hb' : IsMonoidalFunctor (associativeMonoidal qB) (associativeMonoidal qE)
    (associativeFunctor b hb.1) := ZeroTensor.isMonoidalFunctor_lift hb
  have hc' : IsMonoidalFunctor (associativeMonoidal qC) (associativeMonoidal qE)
    (associativeFunctor c hc.1) := ZeroTensor.isMonoidalFunctor_lift hc
  have hfg' : associativeFunctor f hf.1 ≫ associativeFunctor b hb.1 =
      associativeFunctor g hg.1 ≫ associativeFunctor c hc.1 := by
    rw [associativeFunctor_comp, associativeFunctor_comp]
    simp only [hfg]
  have hEd := isDeltaMonoidal_associativeMonoidal qE
  obtain ⟨G, hG⟩ := exists_isExteriorProduct hEd hf' hg' hb' hc' hfg'
  obtain ⟨_, hEp⟩ := StableAlgebra.isPresentable hE
  obtain ⟨ψ, hψ, e⟩ := hPu.exists_factor hEp (StableAlgebra.isStableCategory hE)
    (isBalancedCocontinuous (isDeltaMonoidal_associativeMonoidal qA)
      (isDeltaMonoidal_associativeMonoidal qB) (isDeltaMonoidal_associativeMonoidal qC) hEd
      (fun _ => StableAlgebra.preservesColimitsInEachVariable hE) hb'.1 hc'.1
      (preservesSmallColimits_associativeFunctor hb.1 hbc hb'.1)
      (preservesSmallColimits_associativeFunctor hc.1 hcc hc'.1) hG)
  obtain ⟨s, hs⟩ := exists_pairs_associative hf hg
  have := isIso_associativeUnderlying qT
  have h₁ := hs hqT hjB hjC hμ hP
  have h₂ := hs hqE hb.1 hc.1 hν hG
  have hαE := StableAlgebra.isEquivalence_associativeUnderlying hE
  have hαT := isEquivalence_associativeUnderlying qT
  obtain ⟨_, _, -⟩ := id hαE
  obtain ⟨_, _, -⟩ := id hαT
  refine ⟨inv (associativeUnderlying qT) ≫ ψ ≫ associativeUnderlying qE,
    PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso (inv (associativeUnderlying qT))).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hψ hαE.preservesSmallColimits), ?_⟩
  have h₃ := (h₁.symm.comp_right (inv (associativeUnderlying qT))).comp_right
    (ψ ≫ associativeUnderlying qE)
  have h₄ := (e.comp_left s).comp_right (associativeUnderlying qE)
  simp only [Category.assoc, IsIso.hom_inv_id_assoc] at h₃ h₄
  exact h₃.trans (h₄.trans h₂)

end Extension

end FurtherTheory.ExteriorProduct
