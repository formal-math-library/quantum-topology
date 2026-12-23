/-
Criteria for comparisons of transformations with the actions.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingTransportChain
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Cores
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.MonadSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Comparison

/-!
# Criteria for comparisons with the actions

Let `t` be a transformation between two module 2-functors with a comparison with the actions. The
comparison is natural if it is natural in the object of the module and in the acting 1-morphism. It
is associative if it satisfies a modification law with the associativity cells of the module
2-functors.

* `FurtherProofs.EmergentFermions.comparisonNatural_of_single`: naturality.
* `FurtherProofs.EmergentFermions.comparisonAssoc_of_squareComm`: associativity.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  (t : F.toPseudofunctor ⟶ G.toPseudofunctor)

/-- The comparison of the source with the actions, followed by the transformation. -/
def comparisonSource : ((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act ⟶
    A.act.comp G.toPseudofunctor :=
  F.χ ≫ preHom A.act t

/-- The image of the transformation under the action, followed by the comparison of the target. -/
def comparisonTarget : ((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act ⟶
    A.act.comp G.toPseudofunctor :=
  postHom (Reduction.prodTransformation (𝟙 (Pseudofunctor.id C)) t) B.act ≫ G.χ

theorem comparisonSource_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    (comparisonSource t).naturality (f ×ₘ x : (c, m) ⟶ (c', m')) =
      pasteNat (F.χNat f x) (t.naturality (A.actHom f x)) :=
  naturality_comp_eq_pasteNat F.χ (preHom A.act t) (f ×ₘ x)

theorem comparisonTarget_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    (comparisonTarget t).naturality (f ×ₘ x : (c, m) ⟶ (c', m')) =
      pasteNat (B.actNat (idNat f) (t.naturality x)) (G.χNat f x) := by
  refine (naturality_comp_eq_pasteNat _ G.χ (f ×ₘ x)).trans ?_
  have h : (𝟙 (Pseudofunctor.id C) : Pseudofunctor.id C ⟶ Pseudofunctor.id C).naturality f =
      idNat f := naturality_id_eq_idNat' _ f
  exact congrArg (fun s => pasteNat (B.actNat s (t.naturality x)) (G.χNat f x)) h

variable {t} {κ : ∀ (c : C) (m : M),
  F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m}

/-- **A comparison is natural if it is natural in the object and in the acting 1-morphism.** -/
theorem comparisonNatural_of_single
    (h₁ : ∀ (c : C) {m m' : M} (x : m ⟶ m'), SquareComm
      (pasteNat (F.χNat (𝟙 c) x) (t.naturality (A.actHom (𝟙 c) x)))
      (pasteNat (B.actNat (idNat (𝟙 c)) (t.naturality x)) (G.χNat (𝟙 c) x))
      (κ c m).hom (κ c m').hom)
    (h₂ : ∀ {c c' : C} (f : c ⟶ c') (m : M), SquareComm
      (pasteNat (F.χNat f (𝟙 m)) (t.naturality (A.actHom f (𝟙 m))))
      (pasteNat (B.actNat (idNat f) (t.naturality (𝟙 m))) (G.χNat f (𝟙 m)))
      (κ c m).hom (κ c' m).hom) : ComparisonNatural κ := by
  intro c c' m m' f x
  have h₁' := h₁ c' x
  have h₂' := h₂ f m
  rw [← comparisonSource_naturality, ← comparisonTarget_naturality] at h₁' h₂'
  have h := (comparisonSource t).squareComm_of_retract (comparisonTarget t)
    (f := (f ×ₘ x : (c, m) ⟶ (c', m'))) ((ρ_ f).inv ×ₘ (λ_ x).inv) ((ρ_ f).hom ×ₘ (λ_ x).hom)
    (Prod.ext (ρ_ f).inv_hom_id (λ_ x).inv_hom_id)
    ((comparisonSource t).squareComm_comp (comparisonTarget t) h₂' h₁')
  rw [comparisonSource_naturality, comparisonTarget_naturality] at h
  exact h

/-- **A comparison is associative if it satisfies a modification law with the associativity
cells.** -/
theorem comparisonAssoc_of_squareComm
    (h : ∀ (a b : C) (m : M), SquareComm
      (pasteNat (κ (MC.tensorObj a b) m).symm (t.naturality (A.assocApp a b m)).symm)
      (pasteNat (B.assocIdNat a b (t.app m))
        (pasteNat ((B.actBy a).mapSquare (κ b m).symm) (κ a (A.actObj b m)).symm))
      (F.ω a b m).hom (G.ω a b m).hom) : ComparisonAssoc κ := by
  intro a b m
  have e : (B.actBy a).mapSquare (κ b m).symm =
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)).symm := by
    rw [B.actBy_mapSquare, B.actNat_symm, idNat_id_eq_refl]
    rfl
  have h' := h a b m
  rw [e] at h'
  exact (Reduction.core_assocPrism_iff (F.ω a b m) (G.ω a b m) (t.naturality (A.assocApp a b m))
    (κ (MC.tensorObj a b) m) (κ a (A.actObj b m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)) (B.assocIdNat a b (t.app m))).2 h'

end FurtherProofs.EmergentFermions

end
