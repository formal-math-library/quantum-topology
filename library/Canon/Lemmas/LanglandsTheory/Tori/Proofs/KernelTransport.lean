import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Operators.KernelSquare
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ForgetfulSquare
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedKernel

/-!
# Kernel functors and equivalences of their source, target and kernel space

A correspondence `A ← N → B` with a kernel on `N` gives the functor pullback, tensor product,
pushforward.  An equivalence of correspondences that carries one kernel to the other carries one
functor to the other, so one is an equivalence if and only if the other is.  This is how
transforms are moved along comparisons of products and along exchanges of factors.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_kernel_transport`: the square.
* `LanglandsTheory.isEquivalence_kernel_transport_iff`: transport of equivalences.
* `LanglandsTheory.isEquivalence_pullbackKernel_iff`: the same for sheaves on prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

section Monoidal

variable {A B M A' B' M' : SymmetricMonoidalInfinityCategory.{u}} {g : M.total ⟶ M'.total}
  {a : underlyingQCat A ⟶ underlyingQCat A'} {b : underlyingQCat B ⟶ underlyingQCat B'}
  {q : underlyingQCat A ⟶ underlyingQCat M} {q' : underlyingQCat A' ⟶ underlyingQCat M'}
  {p : underlyingQCat B ⟶ underlyingQCat M} {p' : underlyingQCat B' ⟶ underlyingQCat M'}
  {S : underlyingQCat M ⟶ underlyingQCat B} {S' : underlyingQCat M' ⟶ underlyingQCat B'}
  {T : (underlying M.proj : SSet.{u}) ⊗ (underlying M.proj : SSet.{u}) ⟶
    (underlying M.proj : SSet.{u})}
  {T' : (underlying M'.proj : SSet.{u}) ⊗ (underlying M'.proj : SSet.{u}) ⟶
    (underlying M'.proj : SSet.{u})}
  {K : (underlying M.proj : SSet.{u}) _⦋0⦌} {K' : (underlying M'.proj : SSet.{u}) _⦋0⦌}

/-- **The functor of a transported kernel**: the functor of `K` followed by the equivalence of
targets is the equivalence of sources followed by the functor of the image of `K`. -/
theorem areNaturallyEquivalent_kernel_transport (hg : IsSymmetricMonoidalFunctor M M' g)
    (hge : InfinityCat.IsEquivalence (underlyingFunctor hg).hom)
    (hb : InfinityCat.IsEquivalence b.hom)
    (adj : InfinityCat.Adjunction p S) (adj' : InfinityCat.Adjunction p' S')
    (hq : AreNaturallyEquivalent (q.hom ≫ (underlyingFunctor hg).hom) (a.hom ≫ q'.hom))
    (hp : AreNaturallyEquivalent (p.hom ≫ (underlyingFunctor hg).hom) (b.hom ≫ p'.hom))
    (hT : M.IsTensorProduct T) (hT' : M'.IsTensorProduct T')
    (e : Edge ((underlyingFunctor hg).hom.app _ K) K') (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent ((q.hom ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ≫ b.hom)
      (a.hom ≫ q'.hom ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) := by
  obtain ⟨G, ⟨ag⟩, -, ⟨ig⟩, -⟩ := exists_adjoints_of_isEquivalence hge
  obtain ⟨H, ⟨ab⟩, -, -, ⟨jb⟩⟩ := exists_adjoints_of_isEquivalence hb
  obtain ⟨ag'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨ag⟩
  obtain ⟨ab'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨ab⟩
  obtain ⟨c⟩ := InfinityCat.Adjunction.nonempty_comp ab' adj'
  -- the pushforwards
  have hS : AreNaturallyEquivalent (S.hom ≫ b.hom) ((underlyingFunctor hg).hom ≫ S'.hom) := by
    have h₁ : AreNaturallyEquivalent (G.hom ≫ S.hom) (S'.hom ≫ H.hom) :=
      adj.areNaturallyEquivalent_right_comp ag' c hp
    have h₂ := (areNaturallyEquivalent_of_isIso ig.hom (hm := ig.isIso_hom)).comp_right S.hom
    have h₃ := areNaturallyEquivalent_of_isIso jb.hom (hm := jb.isIso_hom)
    have h₄ := (h₁.comp_left (underlyingFunctor hg).hom).comp_right b.hom
    have h₅ := h₃.comp_left ((underlyingFunctor hg).hom ≫ S'.hom)
    have h₆ := h₂.comp_right b.hom
    simp only [Category.assoc] at h₄ h₅ h₆ ⊢
    exact h₆.trans (h₄.trans h₅)
  -- the functor of the middle is monoidal
  let K₁ := (underlyingFunctor hg).hom.app _ K
  have hm : AreNaturallyEquivalent
      ((lift (𝟙 _) (SSet.const K) ≫ T) ≫ (underlyingFunctor hg).hom)
      ((underlyingFunctor hg).hom ≫ lift (𝟙 _) (SSet.const K') ≫ T') := by
    have h := (areNaturallyEquivalent_lift_comp_tensor hg hT hT'
      (𝟙 (underlying M.proj : SSet.{u})) (SSet.const K)).symm
    rw [const_comp, Category.id_comp] at h
    rw [show (underlyingFunctor hg).hom ≫ lift (𝟙 _) (SSet.const K') ≫ T' =
      lift (underlyingFunctor hg).hom (SSet.const K') ≫ T' by
        simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id]]
    exact h.trans ((areNaturallyEquivalent_lift (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_const_of_edge e he)).comp_right T')
  have t₁ := hS.comp_left (q.hom ≫ lift (𝟙 _) (SSet.const K) ≫ T)
  have t₂ := (hm.comp_left q.hom).comp_right S'.hom
  have t₃ := hq.comp_right ((lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom)
  simp only [Category.assoc] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

/-- **Transport of equivalences**: in an equivalence of correspondences the functor of a kernel
is an equivalence if and only if that of its image is. -/
theorem isEquivalence_kernel_transport_iff (hg : IsSymmetricMonoidalFunctor M M' g)
    (hge : InfinityCat.IsEquivalence (underlyingFunctor hg).hom)
    (ha : InfinityCat.IsEquivalence a.hom) (hb : InfinityCat.IsEquivalence b.hom)
    (adj : InfinityCat.Adjunction p S) (adj' : InfinityCat.Adjunction p' S')
    (hq : AreNaturallyEquivalent (q.hom ≫ (underlyingFunctor hg).hom) (a.hom ≫ q'.hom))
    (hp : AreNaturallyEquivalent (p.hom ≫ (underlyingFunctor hg).hom) (b.hom ≫ p'.hom))
    (hT : M.IsTensorProduct T) (hT' : M'.IsTensorProduct T')
    (e : Edge ((underlyingFunctor hg).hom.app _ K) K') (he : IsInvertibleEdge e) :
    InfinityCat.IsEquivalence (q.hom ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ↔
      InfinityCat.IsEquivalence (q'.hom ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) := by
  have := (underlyingQCat A).property
  have := (underlyingQCat A').property
  have := (underlyingQCat B).property
  have := (underlyingQCat B').property
  have h := areNaturallyEquivalent_kernel_transport hg hge hb adj adj' hq hp hT hT' e he
  exact ⟨fun H => ha.of_comp_left ((H.comp hb).of_areNaturallyEquivalent h),
    fun H => IsEquivalence.of_comp_right hb ((ha.comp H).of_areNaturallyEquivalent h.symm)⟩

end Monoidal

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- **Transport along a map of correspondences of prestacks** whose three pullbacks of sheaves are
equivalences: the two kernel functors are equivalences together. -/
theorem isEquivalence_pullbackKernel_iff {A B N A' B' N' : Prestack k} (q : N ⟶ A) (p : N ⟶ B)
    (q' : N' ⟶ A') (p' : N' ⟶ B') (a : A' ⟶ A) (b : B' ⟶ B) (c : N' ⟶ N)
    (hqc : c ≫ q = q' ≫ a) (hpc : c ≫ p = p' ≫ b)
    (ha : InfinityCat.IsEquivalence (underlyingPullback a))
    (hb : InfinityCat.IsEquivalence (underlyingPullback b))
    (hc : InfinityCat.IsEquivalence (underlyingPullback c))
    {S : underlyingQCat (qcohMonoidal hq N) ⟶ underlyingQCat (qcohMonoidal hq B)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B)
      (D := qcohMonoidal hq N) (isSymMonFunctor_pullback hq p)) S)
    {S' : underlyingQCat (qcohMonoidal hq N') ⟶ underlyingQCat (qcohMonoidal hq B')}
    (adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B')
      (D := qcohMonoidal hq N') (isSymMonFunctor_pullback hq p')) S')
    {T : (QCoh N : SSet.{u + 1}) ⊗ (QCoh N : SSet.{u + 1}) ⟶ (QCoh N : SSet.{u + 1})}
    (hT : (qcohMonoidal hq N).IsTensorProduct T)
    {T' : (QCoh N' : SSet.{u + 1}) ⊗ (QCoh N' : SSet.{u + 1}) ⟶ (QCoh N' : SSet.{u + 1})}
    (hT' : (qcohMonoidal hq N').IsTensorProduct T')
    {K : (QCoh N : SSet.{u + 1}) _⦋0⦌} {K' : (QCoh N' : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K' = pullbackClass c (sheafClass K)) :
    InfinityCat.IsEquivalence (X := (QCoh A : SSet.{u + 1})) (Y := (QCoh B : SSet.{u + 1}))
        (underlyingPullback q ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ↔
      InfinityCat.IsEquivalence (X := (QCoh A' : SSet.{u + 1})) (Y := (QCoh B' : SSet.{u + 1}))
        (underlyingPullback q' ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) := by
  obtain ⟨e, he⟩ := LanglandsSpectral.RK1.exists_edge_of_sheafClass_eq hq
    (x := (underlyingPullback c).app (op ⦋0⦌) K) (y := K')
    ((pullbackClass_sheafClass _ _).symm.trans hK.symm)
  refine isEquivalence_kernel_transport_iff (A := qcohMonoidal hq A) (B := qcohMonoidal hq B)
    (M := qcohMonoidal hq N) (A' := qcohMonoidal hq A') (B' := qcohMonoidal hq B')
    (M' := qcohMonoidal hq N')
    (q := ObjectProperty.homMk (underlyingPullback q))
    (q' := ObjectProperty.homMk (underlyingPullback q'))
    (a := ObjectProperty.homMk (underlyingPullback a))
    (b := ObjectProperty.homMk (underlyingPullback b))
    (isSymMonFunctor_pullback hq c) hc ha hb adj adj' ?_ ?_ hT hT' e he
  · change AreNaturallyEquivalent (underlyingPullback q ≫ underlyingPullback c)
      (underlyingPullback a ≫ underlyingPullback q')
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hqc]
    exact areNaturallyEquivalent_refl _
  · change AreNaturallyEquivalent (underlyingPullback p ≫ underlyingPullback c)
      (underlyingPullback b ≫ underlyingPullback p')
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hpc]
    exact areNaturallyEquivalent_refl _

end LanglandsTheory

end
