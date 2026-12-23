/-
Symplectic varieties with copies of a group as morphisms of the category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FieldTheory.Gather
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FieldTheory.Powers

/-!
# Symplectic varieties as morphisms between powers

## Main definitions

* `HamiltonianAlgebra.toHom`: a holomorphic symplectic variety with incoming and outgoing copies of
  a group, as a morphism between powers of the group.

## Main results

* `HamiltonianAlgebra.toHom_eq_iff`, `HamiltonianAlgebra.toHom_comp_eq_iff`,
  `HamiltonianAlgebra.tensorHom_toHom_eq_iff`, `HamiltonianAlgebra.toHom_reindex`: isomorphisms,
  composites, products and relabellings.
* `HamiltonianAlgebra.toHom_eq_id_iff`, `HamiltonianAlgebra.toHom_eq_id_iff_bijective`: identities.
* `HamiltonianAlgebra.toHom_eq_evaluation_iff`: the evaluation.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open FurtherTheorems.MooreTachikawa FurtherTheorems.MooreTachikawa.HS
open GarsideBaxter.MooreTachikawa (IsHolonomic)

namespace HamiltonianAlgebra

variable {G : HS} {ι κ τ ι' κ' ρ μ : Type} [Finite ι] [Finite κ] [Finite τ] [Finite ι'] [Finite κ']
  [Finite ρ] [Finite μ]

/-- A holomorphic symplectic variety with finitely many symplectic leaves and with incoming and
outgoing copies of `G`, as a morphism between powers of `G`. -/
def toHom (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True) (hX : IsHolonomic X.poisson) :
    G.powers.obj ι ⟶ G.powers.obj κ :=
  homMk (X.toCorrespondence hX)

/-- Isomorphic varieties are equal morphisms. -/
theorem toHom_eq_iff {X Y : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True}
    {hX : IsHolonomic X.poisson} {hY : IsHolonomic Y.poisson} :
    X.toHom hX = Y.toHom hY ↔ X.Isomorphic Y :=
  homMk_eq.trans isomorphic_toCorrespondence

/-- Every morphism between powers is given by the actions of the factors. -/
theorem exists_toHom_eq (f : G.powers.obj ι ⟶ G.powers.obj κ) :
    ∃ (X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True) (hX : IsHolonomic X.poisson),
      X.toHom hX = f := by
  induction f using Quotient.inductionOn with | _ Y
  obtain ⟨X, hX, h⟩ := exists_isomorphic_toCorrespondence Y
  exact ⟨X, hX, homMk_eq.2 h⟩

/-- Morphisms compose by symplectic reduction. -/
theorem toHom_comp_eq_iff {X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True}
    {Y : HamiltonianAlgebra (fun _ : κ ⊕ τ ↦ G.group) True}
    {Z : HamiltonianAlgebra (fun _ : ι ⊕ τ ↦ G.group) True} {hX : IsHolonomic X.poisson}
    {hY : IsHolonomic Y.poisson} {hZ : IsHolonomic Z.poisson} :
    X.toHom hX ≫ Y.toHom hY = Z.toHom hZ ↔ IsSymplecticComposite X.split Y.split Z.split :=
  homMk_comp_eq.trans (isComposite_toCorrespondence G.isReductive)

/-- Morphisms are multiplied as varieties. -/
theorem tensorHom_toHom_eq_iff {X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True}
    {Y : HamiltonianAlgebra (fun _ : ι' ⊕ κ' ↦ G.group) True}
    {Z : HamiltonianAlgebra (fun _ : ρ ⊕ μ ↦ G.group) True} {hX : IsHolonomic X.poisson}
    {hY : IsHolonomic Y.poisson} {hZ : IsHolonomic Z.poisson} (e : ι ⊕ ι' ≃ ρ) (e' : κ ⊕ κ' ≃ μ) :
    (X.toHom hX ⊗ₘ Y.toHom hY) ≫ (G.powers.sum e').hom = (G.powers.sum e).hom ≫ Z.toHom hZ ↔
      IsProduct (p := Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
        (q := Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i)) X Y Z := by
  have h₁ : (X.toHom hX ⊗ₘ Y.toHom hY) ≫ (G.powers.sum e').hom = homMk _ := homMk_ofHom _ _
  have h₂ : (G.powers.sum e).hom ≫ Z.toHom hZ = homMk _ := ofHom_homMk _ _
  rw [h₁, h₂]
  exact homMk_eq.trans (isomorphic_toCorrespondence_prod e e')

/-- Relabelling the incoming factors. -/
theorem toHom_reindex {X : HamiltonianAlgebra (fun _ : ι ⊕ κ ↦ G.group) True}
    {hX : IsHolonomic X.poisson} (σ : ι' ≃ ι) :
    (X.reindex (σ.sumCongr (Equiv.refl κ))).toHom hX = (G.powers.congr σ).hom ≫ X.toHom hX :=
  (homMk_eq.2 (toCorrespondence_reindex X hX σ)).trans (ofHom_homMk _ _).symm

/-- With one factor on each side the identity is the cotangent bundle of the group. -/
theorem toHom_eq_id_iff {X : HamiltonianAlgebra (fun _ : ι ⊕ ι ↦ G.group) True}
    {hX : IsHolonomic X.poisson} (σ : Unit ≃ ι) :
    X.toHom hX = 𝟙 _ ↔ (X.reindex (σ.sumCongr σ)).split.IsCotangentValue := by
  let e : G ≅ G.powers.obj ι :=
    ofIso (powerUnique G.group (σ ()) fun j ↦ (σ.apply_symm_apply j).symm)
  let C := (X.reindex (σ.sumCongr σ)).split.asCorrespondence hX
  have h₁ : homMk C ≫ e.hom = e.hom ≫ X.toHom hX :=
    (homMk_ofHom _ _).trans ((homMk_eq.2 (toCorrespondence_unique X hX σ σ)).trans
      (ofHom_homMk _ _).symm)
  rw [← isCotangent_asCorrespondence (hV := hX), ← homMk_eq_id, ← cancel_epi e.hom, ← h₁,
    Category.comp_id, ← cancel_mono e.hom, Category.id_comp]

/-- Without factors the identity is the point. -/
theorem toHom_eq_id_iff_bijective [IsEmpty ι]
    {X : HamiltonianAlgebra (fun _ : ι ⊕ ι ↦ G.group) True} {hX : IsHolonomic X.poisson} :
    X.toHom hX = 𝟙 _ ↔ Function.Bijective (algebraMap ℂ X.carrier) := by
  let e := G.powers.empty ι
  have h₁ : (e.hom ≫ X.toHom hX) ≫ e.inv = homMk _ :=
    (congrArg (· ≫ e.inv) (ofHom_homMk _ _)).trans (homMk_ofHom _ _)
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.comp_id, e.hom_inv_id, h₁]
  exact homMk_eq_id_unit

/-- With two incoming factors and no outgoing one the evaluation is the cotangent bundle of the
group. -/
theorem toHom_eq_evaluation_iff [IsEmpty ρ]
    {X : HamiltonianAlgebra (fun _ : τ ⊕ ρ ↦ G.group) True} {hX : IsHolonomic X.poisson}
    (σ : Unit ≃ ι) (e : ι ⊕ ι ≃ τ) :
    (G.powers.sum e).hom ≫ X.toHom hX ≫ (G.powers.empty ρ).inv = evaluation (G.powers.obj ι) ↔
      (X.reindex (((σ.sumCongr σ).trans e).trans
        (Equiv.sumEmpty τ ρ).symm)).split.IsCotangentValue := by
  have h₁ : (G.powers.sum e).hom ≫ X.toHom hX ≫ (G.powers.empty ρ).inv = homMk _ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (G.powers.empty ρ).inv) (ofHom_homMk _ _)).trans (homMk_ofHom _ _))
  have h₂ : (X.reindex (e.trans (Equiv.sumEmpty τ ρ).symm)).toHom hX = 𝟙 _ ↔ _ := toHom_eq_id_iff σ
  rw [h₁]
  refine Iff.trans (iff_of_eq (congrArg (· = _) (homMk_eq.2 (toSource_toCorrespondence X hX e)))) ?_
  exact homMk_toSource_eq_evaluation.trans h₂

end HamiltonianAlgebra
