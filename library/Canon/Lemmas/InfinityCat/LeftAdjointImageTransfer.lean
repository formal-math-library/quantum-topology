import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Fully faithful left adjoints carried along equivalences

A functor that is a functor with fully faithful left adjoint between equivalences has a fully
faithful left adjoint, whose essential image corresponds to that of the given one.

## Main results

* `InfinityCat.exists_isLeftAdjoint_isFullyFaithful_of_equivalence`.
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- Membership of a vertex in an essential image. -/
theorem vertex_mem_essentialImage_iff {C D : SSet.{u}} (F : C ⟶ D) (d : D _⦋0⦌) :
    d ∈ (essentialImage F).obj (Opposite.op ⦋0⦌) ↔
      ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e :=
  vertex_mem_fullSubcomplex_iff _

/-- Objects joined by an invertible edge are joined by one the other way round. -/
theorem exists_isInvertibleEdge_symm {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌}
    {e : Edge a b} (he : IsInvertibleEdge e) : ∃ f : Edge b a, IsInvertibleEdge f := by
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (inv (Truncated.HomotopyCategory.homMk e.toTruncated))
  exact ⟨f, (isInvertibleEdge_iff_isIso_class f).2 (hf ▸ inferInstance)⟩

/-- Invertible edges can be composed. -/
theorem exists_invertible_composite_edge {X : SSet.{u}} [Quasicategory X] {a b c : X _⦋0⦌}
    {e : Edge a b} {f : Edge b c} (he : IsInvertibleEdge e) (hf : IsInvertibleEdge f) :
    ∃ g : Edge a c, IsInvertibleEdge g := by
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  have := (isInvertibleEdge_iff_isIso_class f).1 hf
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk e.toTruncated ≫
    Truncated.HomotopyCategory.homMk f.toTruncated)
  exact ⟨g, (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ inferInstance)⟩

/-- Isomorphic functors in the homotopy 2-category are naturally equivalent. -/
theorem areNaturallyEquivalent_hom_of_iso {C D : SSet.QCat.{u}} {f g : C ⟶ D} (i : f ≅ g) :
    AreNaturallyEquivalent f.hom g.hom := by
  obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
  have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
  exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩

variable {A B A' B' : SSet.{u}}

/-- **Transport of a fully faithful left adjoint.** -/
theorem exists_isLeftAdjoint_isFullyFaithful_of_equivalence {φ : B ⟶ B'} (hφ : IsEquivalence φ)
    {ψ : A' ⟶ A} (hψ : IsEquivalence ψ) {R : B' ⟶ A'} {L' : A' ⟶ B'} (hadj : IsLeftAdjoint L' R)
    (hff : IsFullyFaithful L') {G : B ⟶ A} (hG : φ ≫ R ≫ ψ = G) :
    ∃ L : A ⟶ B, IsLeftAdjoint L G ∧ IsFullyFaithful L ∧
      essentialImage L = fullSubcomplex B {b | φ.app _ b ∈
        (essentialImage L').obj (Opposite.op ⦋0⦌)} := by
  obtain ⟨hB, hB', -⟩ := id hφ
  obtain ⟨hA', hA, -⟩ := id hψ
  let B₁ : SSet.QCat.{u} := ⟨B, hB⟩
  let B₂ : SSet.QCat.{u} := ⟨B', hB'⟩
  let A₁ : SSet.QCat.{u} := ⟨A, hA⟩
  let A₂ : SSet.QCat.{u} := ⟨A', hA'⟩
  let Φ : B₁ ⟶ B₂ := ObjectProperty.homMk φ
  let Ψ : A₂ ⟶ A₁ := ObjectProperty.homMk ψ
  obtain ⟨Φ', -, ⟨a₁⟩, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (Φ := Φ) hφ
  obtain ⟨Ψ', -, ⟨a₂⟩, ⟨η'⟩, ⟨ε'⟩⟩ := exists_adjoints_of_isEquivalence (Φ := Ψ) hψ
  let R₁ : B₂ ⟶ A₂ := ObjectProperty.homMk R
  let L₁ : A₂ ⟶ B₂ := ObjectProperty.homMk L'
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := L₁) (G := R₁) hadj
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory L₁ R₁).1 ⟨adj⟩
  obtain ⟨c⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨(a₂.comp b).comp a₁⟩
  have hη := areNaturallyEquivalent_hom_of_iso η
  have hε := areNaturallyEquivalent_hom_of_iso ε
  have hη' := areNaturallyEquivalent_hom_of_iso η'
  have hε' := areNaturallyEquivalent_hom_of_iso ε'
  have hΦ' : IsEquivalence Φ'.hom := ⟨hB', hB, φ, hε.symm, hη.symm⟩
  have hΨ' : IsEquivalence Ψ'.hom := ⟨hA, hA', ψ, hε'.symm, hη'.symm⟩
  refine ⟨(Ψ'.hom ≫ L') ≫ Φ'.hom, ?_, ?_, ?_⟩
  · have h := c.isLeftAdjoint
    rwa [← hG]
  · exact isFullyFaithful_comp_of_quasicategory
      (isFullyFaithful_comp_of_quasicategory hΨ'.isFullyFaithful_mapSpace hff)
      hΦ'.isFullyFaithful_mapSpace
  · refine congrArg (fullSubcomplex B) (Set.ext fun d => ?_)
    constructor
    · rintro ⟨a, e, he⟩
      obtain ⟨g, hg⟩ := hε.exists_edge (L'.app _ (Ψ'.hom.app _ a))
      obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm hg
      exact (vertex_mem_essentialImage_iff L' _).2 ⟨Ψ'.hom.app _ a,
        exists_invertible_composite_edge he' (he.map φ)⟩
    · intro hd
      obtain ⟨a', e, he⟩ := (vertex_mem_essentialImage_iff L' _).1 hd
      obtain ⟨g, hg⟩ := hη'.exists_edge a'
      obtain ⟨g', hg'⟩ := exists_isInvertibleEdge_symm hg
      obtain ⟨t, ht⟩ := exists_invertible_composite_edge ((hg'.map L').map Φ'.hom) (he.map Φ'.hom)
      obtain ⟨u₀, hu₀⟩ := hη.exists_edge d
      obtain ⟨u₁, hu₁⟩ := exists_isInvertibleEdge_symm hu₀
      exact ⟨ψ.app _ a', exists_invertible_composite_edge ht hu₁⟩

end InfinityCat

end
