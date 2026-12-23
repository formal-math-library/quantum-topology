import Canon.Lemmas.LanglandsTheory.Sections.FinalBijections
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.PositionClasses

/-!
# Counits over one tuple as sections of constant level

An edge of a family on correspondences over an identity, from a pulled-back object, is a section
over a constant chain of one step, and its source a section over the tuple.  If the edge factors
every arrow from a pulled-back object once, so does the step class of that section.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `LanglandsTheory.Sections.exists_sideSections`: the sections and the factorisations.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk mapHomotopyCategory)
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

/-- Factorisations through an edge read from an equal source. -/
theorem bijective_map_comp_eqToHom {M S : SSet.{w}} [Quasicategory M] [Quasicategory S]
    (F : M ⟶ S) {m : M _⦋0⦌} {x y : S _⦋0⦌} (e : Edge x y) (hx : F.app _ m = x)
    {v : ((truncation 2).obj M).HomotopyCategory}
    (hb : ∀ e' : Edge (F.app _ m) y, e'.edge = e.edge →
      Function.Bijective fun t : v ⟶ HomotopyCategory.mk m =>
        (mapHomotopyCategory ((truncation 2).map F)).map t ≫
          HomotopyCategory.homMk e'.toTruncated)
    (h : (mapHomotopyCategory ((truncation 2).map F)).obj (HomotopyCategory.mk m) =
      HomotopyCategory.mk x) :
    Function.Bijective fun t : v ⟶ HomotopyCategory.mk m =>
      (mapHomotopyCategory ((truncation 2).map F)).map t ≫ eqToHom h ≫
        HomotopyCategory.homMk e.toTruncated := by
  subst hx
  exact (congrArg Function.Bijective
    (funext fun t => congrArg (_ ≫ ·) (Category.id_comp _))).mpr (hb e rfl)

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hp : IsCoCartesianFibration p) (g : W ⟶ W') (hgω : g ≫ ω' = ω)
  (hgβ : g ≫ β' = β) [Quasicategory (correspondenceFamily ω β p)]
  [Quasicategory (correspondenceFamily ω' β' p)]
  [InnerFibration (correspondenceFamily.proj ω β p)]
  [InnerFibration (correspondenceFamily.proj ω' β' p)]

include hp in
/-- **An edge over an identity from a pulled-back object, final among such, is a counit on the
sections over its tuple.** -/
theorem exists_sideSections {σ₀ : ComposableArrows O 0}
    (η₀ : (correspondenceFamily ω β p) _⦋1⦌) (hη₀ : η₀.1 = constantChain σ₀ 1)
    (m₀ : (correspondenceFamily ω' β' p) _⦋0⦌)
    (hm₀ : (correspondenceFamily.pullback p g hgω hgβ).app _ m₀ =
      (correspondenceFamily ω β p).δ 1 η₀)
    (hfin : ∀ (d) (η : Edge ((correspondenceFamily.pullback p g hgω hgβ).app _ m₀) d),
      η.edge = η₀ → ∀ x, Function.Bijective fun t :
          HomotopyCategory.mk (V := (truncation 2).obj (correspondenceFamily ω' β' p)) x ⟶
            HomotopyCategory.mk m₀ =>
        (mapHomotopyCategory ((truncation 2).map
          (correspondenceFamily.pullback p g hgω hgβ))).map t ≫
            HomotopyCategory.homMk η.toTruncated) :
    have := quasicategory_tensor_NFin B; have := hp.1;
    ∃ (s : partPoints ω (constantChain σ₀ 1) ⟶ E)
      (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 1) s)
      (t : partPoints ω' (constantChain σ₀ 0) ⟶ E)
      (ht : IsCorrespondenceSection ω' β' p (constantChain σ₀ 0) t)
      (hm : (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).obj
          ((LanglandsSpectral.valueFunctor ht).obj (mkTriple 0 0 0)) =
        (LanglandsSpectral.valueFunctor hs).obj (mkTriple 0 0 0)),
      η₀ = ⟨_, s, hs⟩ ∧ m₀ = ⟨_, t, ht⟩ ∧
      ∀ v, Function.Bijective fun x : v ⟶
          (LanglandsSpectral.valueFunctor ht).obj (mkTriple 0 0 0) =>
        (mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hgω hgβ))).map x ≫
          eqToHom hm ≫ stepClass hs := by
  have := quasicategory_tensor_NFin B
  have := hp.1
  obtain ⟨τ₁, s, hs⟩ := η₀
  obtain rfl : τ₁ = constantChain σ₀ 1 := hη₀
  obtain ⟨τ₀, t, ht⟩ := m₀
  obtain rfl : τ₀ = constantChain σ₀ 0 :=
    (congrArg Sigma.fst hm₀).trans (ComposableArrows.ext₀ rfl)
  have : Quasicategory (tupleFibre ω β p σ₀) :=
    quasicategory_fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)
  have : Quasicategory (tupleFibre ω' β' p σ₀) :=
    quasicategory_fibre (correspondenceFamily.proj ω' β' p) (σ₀ : (nerve O) _⦋0⦌)
  let F := fibreMap (correspondenceFamily.pullback p g hgω hgβ)
    (correspondenceFamily.pullback_proj p g hgω hgβ) (σ₀ : (nerve O) _⦋0⦌)
  have hz : F.app _ (sectionSimplex ht) =
      (toFibre ω β p σ₀).app _ (valueVertex hs (mkTriple 0 0 0)) :=
    (Subtype.ext hm₀).trans (δ_one_sectionSimplex hs)
  obtain ⟨m, hm, hval⟩ := exists_pullbackSections_eq g hgω hgβ hs hz
  obtain rfl := eq_valueVertex ht hm
  refine ⟨s, hs, t, ht, congrArg HomotopyCategory.mk hval, rfl, rfl, fun v => ?_⟩
  suffices key : ∀ z, z = sectionSimplex ht →
      ∀ (x : ((truncation 2).obj (tupleFibre ω' β' p σ₀)).HomotopyCategory) h,
        Function.Bijective fun x' : x ⟶ HomotopyCategory.mk z =>
          (mapHomotopyCategory ((truncation 2).map F)).map x' ≫ eqToHom h ≫
            HomotopyCategory.homMk (sectionEdge hs).toTruncated from
    bijective_sections_of_fibre g hgω hgβ hs hp _ (key _ hm) _ v
  rintro z rfl x h
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  exact bijective_map_comp_eqToHom (M := tupleFibre ω' β' p σ₀) (S := tupleFibre ω β p σ₀) F
    (sectionEdge hs) hz (fun η hη =>
      bijective_fibre_comp (correspondenceFamily.proj ω' β' p) (correspondenceFamily.proj ω β p)
        (correspondenceFamily.pullback_proj p g hgω hgβ) (σ₀ : (nerve O) _⦋0⦌) η
        (hfin _ (η.map (fibre _ _).ι) (congrArg Subtype.val hη)) x) h

end LanglandsTheory.Sections

end
