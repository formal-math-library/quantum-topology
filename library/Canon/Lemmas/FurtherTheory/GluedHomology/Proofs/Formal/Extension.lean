/-
Symmetric monoidal left Kan extensions from a full part, all algebras at once.
-/
import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.HomologyTheories.Proofs.Parametrised.Extension
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Currying
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian

/-!
# Symmetric monoidal left Kan extensions from a full part

Let `π : X ⟶ N(Fin_*)` be a symmetric monoidal infinity-category, such as one of manifolds under
disjoint union, and `P` a property of its objects that disjoint unions keep, such as being a
disjoint union of disks.  This file treats the symmetric monoidal functors on `X` that are left Kan
extensions of their restriction to the part on `P`.

## Main definitions and results

* `IsExtendedFrom π q P F`: the functor `F` is a left Kan extension of its restriction to the part.
* `HasMonoidalExtensions π q P`: the conditions on the part and on the values under which left Kan
  extensions exist and are symmetric monoidal.
* `HasMonoidalExtensions.exists_extension`: all the symmetric monoidal functors on the part extend
  at once, by a map of two variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)
open Canon.RelativeExtension (slice)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {X V : SSet.{u + 1}} (π : X ⟶ NFin.{u + 1}) (q : V ⟶ NFin.{u + 1})
  (P : X _⦋0⦌ → Prop)

/-- A map `F` over pointed finite sets is a left Kan extension of its restriction to the full part
on the vertices with the property `P`: it is one at every object of the underlying
infinity-category. -/
def IsExtendedFrom (F : X ⟶ V) : Prop :=
  F ≫ q = π ∧ ∀ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌,
    IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) F x₀

/-- The conditions under which the symmetric monoidal functors on the part of `X` on the vertices
with the property `P` have symmetric monoidal left Kan extensions with values in `V`. -/
structure HasMonoidalExtensions : Prop where
  /-- The infinity-category is a coCartesian fibration over pointed finite sets. -/
  isCoCartesianFibration : IsCoCartesianFibration π
  /-- The part is closed under coCartesian transport. -/
  exists_lift (v : X _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌) (hf : NFin.δ 1 f = π.app _ v) (hv : P v) :
    ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e)
  /-- The slices of the part have small sifted right anodyne parts. -/
  exists_small (x : X _⦋0⦌) (hx : ¬ P x) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice P x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧ SSet.rightAnodyne i
  /-- The values are compatible with small sifted colimits. -/
  isCompatible (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m)) (hK' : InfinityCat.IsSifted K) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q
  /-- A map with colimit cocones over the part is symmetric monoidal as soon as it is on the
  part. -/
  isSymMonFunctor (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (hcol : ∀ x, HasSectionColimit P b hb x)
    (hs : IsSymMonFunctor ((X.fullSubcomplex_o P).ι ≫ π) q
      ((X.fullSubcomplex_o P).ι ≫ b ≫ elementsToTotal q)) :
    IsSymMonFunctor π q (b ≫ elementsToTotal q)

variable {π q P}

/-- A map equivalent over pointed finite sets to a left Kan extension from the part is one. -/
theorem IsExtendedFrom.of_areNaturallyEquivalentOver [IsSymmetricMonoidal q] {F G : X ⟶ V}
    (hF : IsExtendedFrom π q P F) (e : AreNaturallyEquivalentOver q F G) :
    IsExtendedFrom π q P G := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := e.exists_invertibleTransformation
  refine ⟨?_, fun x₀ => (hF.2 x₀).of_areNaturallyEquivalentOver hF.1 e⟩
  rw [← h₁, Category.assoc, hH, ι₁_fst_assoc, hF.1]

namespace HasMonoidalExtensions

variable (h : HasMonoidalExtensions π q P)

include h

theorem quasicategory : Quasicategory X :=
  have := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  quasicategory_of_innerFibration π

/-- The inclusion of the part preserves coCartesian edges. -/
theorem isCoCartesianEdge_ι (e : (X.fullSubcomplex_o P : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge ((X.fullSubcomplex_o P).ι ≫ π) e) : IsCoCartesianEdge π e.1 := by
  have := h.quasicategory
  revert e
  rw [FullPart.fullSubcomplex_o_eq P]
  intro e he
  obtain ⟨e₀, h₁, h₂, h₃, h₄⟩ := h.exists_lift (X.δ 1 e.1) (π.app _ e.1)
    (δ_naturality_apply π 1 _).symm
    ((vertex_mem_fullSubcomplex_iff _).1
      ((InfinityCat.fullSubcomplex X {v | P v}).map (SimplexCategory.δ 1).op e.2))
  exact isCoCartesianEdge_app_ι_of_lift (p := π) he h₁ h₂ h₃ h₄

/-- The inclusion of the part is a symmetric monoidal functor. -/
theorem isSymMonFunctor_ι :
    IsSymMonFunctor ((X.fullSubcomplex_o P).ι ≫ π) π (X.fullSubcomplex_o P).ι :=
  ⟨rfl, h.isCoCartesianEdge_ι⟩

/-- Left Kan extensions from the part are the maps whose sections have colimit cocones over the
objects of the underlying infinity-category. -/
theorem isExtendedFrom_iff [hq : IsSymmetricMonoidal q] (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π) :
    IsExtendedFrom π q P (b ≫ elementsToTotal q) ↔
      ∀ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌, HasSectionColimit P b hb x₀.1 := by
  have := h.quasicategory
  have hbase : (b ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  refine (and_iff_right hbase).trans (forall_congr' fun x₀ =>
    isLeftKanExtendedAt_iff_hasSectionColimit b hb x₀ ?_)
  exact rightAnodyne_fibre_slicePart h.isCoCartesianFibration
    (fun v => isCoCartesianEdge_σ_zero h.isCoCartesianFibration.1 v) h.exists_lift

variable [hq : IsSymmetricMonoidal q] {C : SSet.{u + 1}} [Quasicategory C]

/-- **All algebras at once.**  A family of symmetric monoidal functors on the part, with parameters
in an infinity-category `C`, extends to a family of symmetric monoidal left Kan extensions. -/
theorem exists_extension {D : SSet.{u + 1}} {j : D ⟶ X}
    (e : (X.fullSubcomplex_o P : SSet.{u + 1}) ≅ D) (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι)
    (A : D ⊗ C ⟶ V) (hA : A ≫ q = fst _ _ ≫ j ≫ π)
    (hAs : ∀ c : C _⦋0⦌, IsSymMonFunctor (j ≫ π) q (atVertex c ≫ A)) :
    ∃ G : X ⊗ C ⟶ V, G ≫ q = fst _ _ ≫ π ∧ j ▷ C ≫ G = A ∧
      ∀ c : C _⦋0⦌, IsSymMonFunctor π q (atVertex c ≫ G) ∧
        IsExtendedFrom π q P (atVertex c ≫ G) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have := h.quasicategory
  let W := X.fullSubcomplex_o P
  let W' := (X ⊗ C).fullSubcomplex_o (prodVertices P C)
  let i : (W' : SSet.{u + 1}) ⟶ D ⊗ C := (fullSubcomplexProdIso P).hom ≫ e.hom ▷ C
  have hi : i ≫ j ▷ C = W'.ι := by
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, he,
      ← fullSubcomplexProdIso_inv_ι, Iso.hom_inv_id_assoc]
  have hg₀ : (i ≫ A) ≫ q = W'.ι ≫ fst _ C ≫ π :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hA.trans
      (whiskerRight_fst_assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi)))
  obtain ⟨-, -, -, g, hg, -, -, -, hgq, hcol, hres, -⟩ :=
    exists_parametrised_extension (C := C) hq h.isCompatible h.exists_small (i ≫ A) hg₀
  obtain ⟨G, hG, hGE⟩ := hres.exists_extension
  let k := e.inv ▷ C ≫ (fullSubcomplexProdIso P).inv
  have hk : k ≫ i = 𝟙 (D ⊗ C) := by
    simp only [k, i, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  have hres' : j ▷ C ≫ G = A := by
    rw [← Category.id_comp (j ▷ C), ← hk, Category.assoc k i, hi, Category.assoc,
      hGE, ← Category.assoc, hk, Category.id_comp]
  have hGq : G ≫ q = fst _ C ≫ π := by
    obtain ⟨-, H, -, h₁, hH, -⟩ := id hG
    exact (congrArg (· ≫ q) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_fst_assoc _ _).trans hgq)))
  refine ⟨G, hGq, hres', fun c => ?_⟩
  -- the restriction at a parameter has colimit cocones
  have hb : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      π := by
    refine Eq.trans ?_ (atVertex_fst_comp c)
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hg))
  have hcolc : ∀ x, HasSectionColimit P (atVertex c ≫ g) hb x := fun x =>
    (hasSectionColimit_atVertex_iff g hg c hb x).2 (hcol _)
  have ec := hG.precomp_of_quasicategory (atVertex c)
  rw [← Category.assoc] at ec
  -- it is symmetric monoidal on the part
  have hpart : W.ι ≫ atVertex c ≫ G = e.hom ≫ atVertex c ≫ A := by
    rw [← hres', ← he]
    rfl
  have hsym : IsSymMonFunctor π q ((atVertex c ≫ g) ≫ elementsToTotal q) := by
    refine h.isSymMonFunctor _ hb hcolc (isSymMonFunctor_of_areNaturallyEquivalentOver hin
      (F := W.ι ≫ atVertex c ≫ G) ?_ (ec.symm_of_nerve.precomp_of_quasicategory W.ι))
    have hs := ChainFactorization.isSymMonFunctor_iso_over e
      (p := W.ι ≫ π) (q := j ≫ π) (by rw [← Category.assoc, he])
    rw [hpart]
    exact ⟨by rw [Category.assoc, (hAs c).1, hs.1], fun a ha => (hAs c).2 _ (hs.2 a ha)⟩
  have hGs := isSymMonFunctor_of_areNaturallyEquivalentOver hin hsym ec
  exact ⟨hGs, ((h.isExtendedFrom_iff _ hb).2 fun x₀ => hcolc _).of_areNaturallyEquivalentOver ec⟩

end HasMonoidalExtensions

end FurtherTheory.GluedHomology

end
