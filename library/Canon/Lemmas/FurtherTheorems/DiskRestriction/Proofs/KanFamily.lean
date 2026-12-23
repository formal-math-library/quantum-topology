/-
Families of symmetric monoidal left Kan extensions from a part, with their universal property.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Parametrised
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.Bridge.Proofs.InfinityCat.Rectification.TransformationComposite
import Canon.ChainFactorization.DefectTriple.Proofs.KanMembers

/-!
# The universal property of a family of left Kan extensions

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration with a part on the vertices with a property,
such as manifolds under disjoint union with the part of disks, whose slices split into shapes that
have colimits in `V`.  A family, with a parameter, of maps on the part that keep coCartesian edges
extends to a family of symmetric monoidal left Kan extensions.  The extended family has a
transformation to every family with an equivalent restriction.  This is invertible on the part,
and everywhere at the parameters where the second family is a left Kan extension too.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main results

* `FurtherTheorems.DiskRestriction.exists_kanFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories
open FactorizationHomology.Bridge (exists_transformation_of_extension)
open FieldTheoryResults.DefectTriple (IsExtendedFrom hasSectionColimit_of_member)

noncomputable section

namespace FurtherTheorems.DiskRestriction

variable {X C D V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- **Families of left Kan extensions.**  A family of symmetric monoidal functors on the part `D`
of `X` on the vertices with a property extends to a family of symmetric monoidal left Kan
extensions.  This has a transformation to every family with an equivalent restriction to the part,
invertible on the part and at the parameters where that family is a left Kan extension. -/
theorem exists_kanFamily [Quasicategory C] [hq : IsSymmetricMonoidal q]
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {j : D ⟶ X} (e : (X.fullSubcomplex_o P : SSet.{u}) ≅ D)
    (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι)
    (A : D ⊗ C ⟶ V) (hA : A ≫ q = fst D C ≫ j ≫ π)
    (hAs : ∀ (c : C _⦋0⦌) (a : D _⦋1⦌), IsCoCartesianEdge π (j.app _ a) →
      IsCoCartesianEdge q ((atVertex c ≫ A).app _ a)) :
    ∃ G : X ⊗ C ⟶ V, G ≫ q = fst X C ≫ π ∧ j ▷ C ≫ G = A ∧
      (∀ c : C _⦋0⦌, IsSymMonFunctor π q (atVertex c ≫ G) ∧
        (∀ x₀, IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (atVertex c ≫ G) x₀) ∧
        IsExtendedFrom π P q (atVertex c ≫ G)) ∧
      ∀ G' : X ⊗ C ⟶ V, G' ≫ q = fst X C ≫ π → AreNaturallyEquivalentOver q (j ▷ C ≫ G') A →
        ∃ h : (X ⊗ C) ⊗ Δ[1] ⟶ V, ι₀ ≫ h = G ∧ ι₁ ≫ h = G' ∧ h ≫ q = fst _ _ ≫ fst X C ≫ π ∧
          ∀ (x : X _⦋0⦌) (c : C _⦋0⦌), (P x ∨ IsExtendedFrom π P q (atVertex c ≫ G')) →
            IsEquivalenceEdge_o (Edge.mk' (track h ((x, c) : (X ⊗ C) _⦋0⦌))) := by
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have : Quasicategory (X ⊗ C) := SSet.quasicategory_tensor
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  let W' := (X ⊗ C).fullSubcomplex_o (prodVertices P C)
  -- the part with the parameter, read in the given form
  let i : (W' : SSet.{u}) ⟶ D ⊗ C := (fullSubcomplexProdIso P).hom ≫ e.hom ▷ C
  let k : D ⊗ C ⟶ (W' : SSet.{u}) := e.inv ▷ C ≫ (fullSubcomplexProdIso P).inv
  have hi : i ≫ j ▷ C = W'.ι := by
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, he, ← fullSubcomplexProdIso_inv_ι,
      Iso.hom_inv_id_assoc]
  have hk : k ≫ i = 𝟙 (D ⊗ C) := by
    simp only [k, i, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  have hiA : (i ≫ A) ≫ q = W'.ι ≫ fst _ C ≫ π :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hA.trans
      (whiskerRight_fst_assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi)))
  have hpart : ∀ c : C _⦋0⦌, partAt P c ≫ i = e.hom ≫ atVertex c := fun c ↦ by
    rw [partAt, Category.assoc, Iso.inv_hom_id_assoc, lift_whiskerRight, Category.id_comp,
      comp_lift, Category.comp_id, SSet.comp_const]
  have hAc : ∀ (c : C _⦋0⦌) (a : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌),
      IsCoCartesianEdge π a.1 → IsCoCartesianEdge q ((partAt P c ≫ i ≫ A).app _ a) :=
    fun c a ha ↦ by
      rw [← Category.assoc, hpart, Category.assoc]
      refine hAs c _ ((congrArg (IsCoCartesianEdge π) ?_).mpr ha)
      exact congrArg (fun f : (X.fullSubcomplex_o P : SSet.{u}) ⟶ X ↦ f.app _ a) he
  -- the extension, and the strict one
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hres⟩ :=
    exists_parametrised_extension hq hπ hP hQ hQc hsplit (i ≫ A) hiA hAc
  obtain ⟨G, hG, hGA⟩ := hres.exists_extension
  have hGq : G ≫ q = fst X C ≫ π := by
    obtain ⟨-, H, -, h₁, hH, -⟩ := id hG
    exact (congrArg (· ≫ q) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_fst_assoc _ _).trans hgq)))
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst X C ≫ π := by
    rw [Category.assoc, elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)]
    exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).symm.trans
      ((Category.assoc _ _ _).symm.trans hgq)
  refine ⟨G, hGq, ?_, fun c ↦ ⟨?_, fun x₀ ↦ ?_, ?_⟩, fun G' hG' α ↦ ?_⟩
  · rw [← Category.id_comp (j ▷ C), ← hk, Category.assoc k i, hi, Category.assoc, hGA,
      ← Category.assoc, hk, Category.id_comp]
  · refine HomologyTheories.isSymMonFunctor_of_areNaturallyEquivalentOver hin
      (isSymMonFunctor_atVertex_of_extension hΦc hg hq hπ hgq c (fun a ha ↦ ?_) hcyl)
      (hG.precomp_of_quasicategory (atVertex c))
    exact AreNaturallyEquivalentOver.isCoCartesianEdge hin
      (AreNaturallyEquivalentOver.precomp_of_quasicategory hres.symm_of_nerve (partAt P c))
      (hAc c a ha)
  · refine IsLeftKanExtendedAt.of_areNaturallyEquivalentOver ?_
      (hG.precomp_of_quasicategory (atVertex c))
      (isLeftKanExtendedAt_atVertex_of_extension hΦc hg hπ hP c x₀)
    rw [Category.assoc, hgq, atVertex_fst_comp]
  · have hbc : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
        relativeNerveBase (straighten q) = π := by
      refine Eq.trans ?_ (atVertex_fst_comp c)
      exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hb))
    refine ⟨atVertex c ≫ g, hbc, ?_, fun x _ ↦
      (@hasSectionColimit_atVertex_iff _ _ _ _ _ _ hq g hb c hbc x).2
        (hasSectionColimit_of_extension hq Φ hΦc hb hg _)⟩
    rw [Category.assoc]
    exact hG.precomp_of_quasicategory (atVertex c)
  · have hα : AreNaturallyEquivalentOver q (W'.ι ≫ G') (l ≫ elementsToTotal q) := by
      have h := α.precomp_of_quasicategory i
      rw [← Category.assoc, hi] at h
      exact h.trans_of_nerve ((AreNaturallyEquivalentOver.symm_of_nerve hres).trans_of_nerve
        (areNaturallyEquivalentOver_restrict_extension hq hl Φ hΦ hg))
    obtain ⟨h, h₀, h₁, hhq, b, hb', hbG, hi'⟩ :=
      exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG' hα
    obtain ⟨K, K₀, K₁, hK, hKi⟩ := hG.symm_of_nerve.exists_invertibleTransformation
    obtain ⟨L, L₀, L₁, hL, hLi⟩ := exists_composite_transformation (π := q) K h K₀
      (K₁.trans h₀.symm) hK (hhq.trans (congrArg (_ ≫ ·) hGq.symm))
    refine ⟨L, L₀, L₁.trans h₁, hL.trans (congrArg (_ ≫ ·) hGq), fun x c hxc ↦
      hLi _ ((isInvertibleTransformation_iff_edges K).1 hKi _) (hi' _ fun hx ↦ ?_)⟩
    exact hasSectionColimit_of_member hq hb' hbG c (hxc.resolve_left hx) hx

end FurtherTheorems.DiskRestriction

end
