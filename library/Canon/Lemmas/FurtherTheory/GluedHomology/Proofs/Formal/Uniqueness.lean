/-
Families of symmetric monoidal left Kan extensions are determined by their restriction.
-/
import Canon.HomologyTheories.Proofs.Parametrised.Uniqueness
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Extension

/-!
# Uniqueness of families of symmetric monoidal left Kan extensions

Two families, with a parameter, of symmetric monoidal functors that are left Kan extensions from a
full part are equivalent over pointed finite sets as soon as their restrictions to the part are.

## Main results

* `HasMonoidalExtensions.areNaturallyEquivalentOver_of_restrict`

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {X V C : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {P : X _⦋0⦌ → Prop} (h : HasMonoidalExtensions π q P)

include h

namespace HasMonoidalExtensions

/-- Every object over `⟨m⟩` has, over each projection to one point, a coCartesian edge to an object
of the underlying infinity-category. -/
theorem exists_isCoCartesianEdge_member (x : X _⦋0⦌) :
    ∃ m, π.app _ x = NFin.pt m ∧ ∀ i : Fin m, ∃ r : X _⦋1⦌, X.δ 1 r = x ∧
      π.app _ r = (NFin.rho m i).edge ∧ IsCoCartesianEdge π r ∧
        ∃ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌, X.δ 0 r = x₀.1 := by
  obtain ⟨⟨m⟩, hm⟩ := nerveEquiv.symm.surjective (π.app _ x)
  refine ⟨m, hm.symm, fun i => ?_⟩
  obtain ⟨r, h₁, h₂, h₃⟩ := h.isCoCartesianFibration.2 x (NFin.rho m i).edge
    ((NFin.rho m i).src_eq.trans hm)
  refine ⟨r, h₁, h₂, h₃, ⟨X.δ 0 r, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, rfl⟩
  rw [δ_naturality_apply, h₂]
  exact (NFin.rho m i).tgt_eq

variable [hq : IsSymmetricMonoidal q]

/-- A map into the simplices with slice sections that is equivalent to a left Kan extension from
the part has colimit cocones at the objects of the underlying infinity-category. -/
theorem hasSectionColimit_of_isExtendedFrom {F : X ⟶ V} (hF : IsExtendedFrom π q P F)
    (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (e : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F)
    (x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌) : HasSectionColimit P b hb x₀.1 := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  exact (h.isExtendedFrom_iff b hb).1 (hF.of_areNaturallyEquivalentOver e.symm_of_nerve) x₀

/-- The functor of a section with colimit cocones at all vertices is symmetric monoidal at a
parameter as soon as, on the part, it is equivalent to a family that is symmetric monoidal
there. -/
theorem isSymMonFunctor_atVertex_of_restrict (g : X ⊗ C ⟶ elements q)
    (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = fst _ C ≫ π)
    (hcol : ∀ z, HasSectionColimit (prodVertices P C) g hg z) {G : X ⊗ C ⟶ V} (c : C _⦋0⦌)
    (hG : IsSymMonFunctor π q (atVertex c ≫ G))
    (e : AreNaturallyEquivalentOver q
      (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ g ≫ elementsToTotal q)
      (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ G)) :
    IsSymMonFunctor π q (atVertex c ≫ g ≫ elementsToTotal q) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let j : (X.fullSubcomplex_o P : SSet.{u + 1}) ⟶
      ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u + 1}) :=
    Subfunctor.lift ((X.fullSubcomplex_o P).ι ≫ atVertex c) (by
      rintro m - ⟨σ, rfl⟩
      exact σ.2)
  have hj : j ≫ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι =
      (X.fullSubcomplex_o P).ι ≫ atVertex c := rfl
  have hb : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = π := by
    rw [Category.assoc, Category.assoc, ← Category.assoc g, hg]
    exact atVertex_fst_comp c
  have e' := e.precomp_of_quasicategory j
  rw [← Category.assoc, hj, ← Category.assoc j, hj] at e'
  simp only [Category.assoc] at e'
  have hd : IsSymMonFunctor ((X.fullSubcomplex_o P).ι ≫ π) q
      ((X.fullSubcomplex_o P).ι ≫ atVertex c ≫ G) :=
    ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG.1), fun a ha =>
      hG.2 _ (h.isCoCartesianEdge_ι a ha)⟩
  rw [← Category.assoc]
  refine h.isSymMonFunctor _ hb
    (fun x => (hasSectionColimit_atVertex_iff g hg c hb x).2 (hcol _)) ?_
  rw [Category.assoc]
  exact isSymMonFunctor_of_areNaturallyEquivalentOver hin hd e'.symm_of_nerve

/-- **Uniqueness.**  Two families, with a parameter, of symmetric monoidal left Kan extensions from
the part that are equivalent over pointed finite sets on the part are equivalent over pointed
finite sets. -/
theorem areNaturallyEquivalentOver_of_restrict [Quasicategory C] {D : SSet.{u + 1}} {j : D ⟶ X}
    (e : (X.fullSubcomplex_o P : SSet.{u + 1}) ≅ D) (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι)
    {G₁ G₂ : X ⊗ C ⟶ V} (hG₁ : G₁ ≫ q = fst _ C ≫ π) (hG₂ : G₂ ≫ q = fst _ C ≫ π)
    (h₁s : ∀ c, IsSymMonFunctor π q (atVertex c ≫ G₁))
    (h₂s : ∀ c, IsSymMonFunctor π q (atVertex c ≫ G₂))
    (h₁k : ∀ c, IsExtendedFrom π q P (atVertex c ≫ G₁))
    (h₂k : ∀ c, IsExtendedFrom π q P (atVertex c ≫ G₂))
    (α : AreNaturallyEquivalentOver q (j ▷ C ≫ G₁) (j ▷ C ≫ G₂)) :
    AreNaturallyEquivalentOver q G₁ G₂ := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have := h.quasicategory
  let W := (X ⊗ C).fullSubcomplex_o (prodVertices P C)
  obtain ⟨l, hl, Φ, g, hgb, hΦ, hΦc, hgΦ, -, hcol, hgG, hlG⟩ :=
    exists_parametrised_extension (P := P) hq h.isCompatible h.exists_small (W.ι ≫ G₁)
      (by rw [Category.assoc, hG₁])
  -- the inclusion of the part in the disks times the parameters
  let k : (W : SSet.{u + 1}) ⟶ D ⊗ C := (fullSubcomplexProdIso P).hom ≫ e.hom ▷ C
  have hk : k ≫ j ▷ C = W.ι := by
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, he,
      ← fullSubcomplexProdIso_inv_ι, Iso.hom_inv_id_assoc]
  have hgs : ∀ c, IsSymMonFunctor π q (atVertex c ≫ g ≫ elementsToTotal q) := fun c =>
    h.isSymMonFunctor_atVertex_of_restrict g hgb hcol c (h₁s c) hgG
  have hx : ∀ (F : X ⟶ V), IsExtendedFrom π q P F → ∀ (b : X ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
      AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F →
        ∀ x, (∃ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌, x = x₀.1) → ¬ P x →
          HasSectionColimit P b hb x := by
    rintro F hF b hb e _ ⟨x₀, rfl⟩ -
    exact h.hasSectionColimit_of_isExtendedFrom hF b hb e x₀
  have hα := α.precomp_of_quasicategory k
  rw [← Category.assoc, hk, ← Category.assoc k, hk] at hα
  exact (AreNaturallyEquivalentOver.symm_of_nerve
    (areNaturallyEquivalentOver_extension h.exists_isCoCartesianEdge_member hl Φ hΦ hΦc hgΦ hgs hG₁
      h₁s (fun c => hx _ (h₁k c)) hlG.symm_of_nerve)).trans_of_nerve
    (areNaturallyEquivalentOver_extension h.exists_isCoCartesianEdge_member hl Φ hΦ hΦc hgΦ hgs hG₂
      h₂s (fun c => hx _ (h₂k c)) (hlG.trans_of_nerve hα).symm_of_nerve)

end HasMonoidalExtensions

end FurtherTheory.GluedHomology

end
