/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Expand
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Weight

/-!
# A strand in front of a face that is split

A strand is in front of a face, between vectors at its two sides.  When a new vertex comes into the
edge of the face, the face is the product of two faces, and there are tetrahedra at both sides of
the strand.  The sum over the labels and states of the new face is the strand in front of both
faces, one after the other.

## Main definitions

* `FurtherTheory.GraphHQFT.frontOf`: a strand in front of a face, between vectors at both sides.

## Main results

* `FurtherTheory.GraphHQFT.sum_behind_coupon`, `FurtherTheory.GraphHQFT.sum_behind_arc`: the sums
  for the new vertices behind a coupon and behind an arc. -/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open _root_.FurtherTheorems.GraphHQFT (coneWeight)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Front

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B J L L' M M' V D E Z : C}

/-- A strand is in front of the face `B` between the vectors `l` and `r` at its two sides. -/
def frontOf (l : D ⟶ L ⊗ B) (y : L ⟶ V ⊗ M) (r : M ⊗ B ⟶ E) : D ⟶ V ⊗ E :=
  l ≫ y ▷ B ≫ (α_ V M B).hom ≫ V ◁ r

/-- A strand in front of two faces. -/
theorem frontOf_frontOf (l : D ⟶ L ⊗ J) (l' : L ⟶ L' ⊗ B) (y : L' ⟶ V ⊗ M') (r' : M' ⊗ B ⟶ M)
    (r : M ⊗ J ⟶ E) : frontOf (l ≫ l' ▷ J ≫ (α_ L' B J).hom) y ((α_ M' B J).inv ≫ r' ▷ J ≫ r) =
      frontOf l (frontOf l' y r') r := by
  simp only [frontOf]
  monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The sum over the faces behind a strand** that make up the face `Z`. -/
theorem sum_frontOf {ι : Type*} (Λ : Finset ι) {S : ι → C} (w : ι → k) (N : ι → Finset ℕ)
    (b : ∀ j, ℕ → (S j ⟶ Z)) (c : ∀ j, ℕ → (Z ⟶ S j))
    (h : ∑ j ∈ Λ, w j • ∑ i ∈ N j, c j i ≫ b j i = 𝟙 Z) (l : D ⟶ L ⊗ Z) (y : L ⟶ V ⊗ M)
    (r : M ⊗ Z ⟶ E) : ∑ j ∈ Λ, w j • ∑ i ∈ N j, frontOf (l ≫ L ◁ c j i) y (M ◁ b j i ≫ r) =
      frontOf l y r := by
  have key : ∀ j i, frontOf (l ≫ L ◁ c j i) y (M ◁ b j i ≫ r) =
      l ≫ L ◁ (c j i ≫ b j i) ≫ y ▷ Z ≫ (α_ V M Z).hom ≫ V ◁ r := fun j i => by
    have h₁ : L ◁ b j i ≫ y ▷ Z = y ▷ S j ≫ (V ⊗ M) ◁ b j i := whisker_exchange _ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₁, frontOf]
    simp
  have h' := congrArg (fun z => l ≫ L ◁ z ≫ y ▷ Z ≫ (α_ V M Z).hom ≫ V ◁ r) h
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h'
  simp only [key]
  exact h'

end Front

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {V : C} {e x : R.Label}

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
/-- A linear combination of the strands in front of a face, for all vectors at its two sides. -/
theorem sum_smul_frontOf {B L M D E : C} (y : L ⟶ V ⊗ M) (P Q : Finset ℕ) (p q : ℕ → k)
    (l : ℕ → (D ⟶ L ⊗ B)) (r : ℕ → (M ⊗ B ⟶ E)) :
    ∑ i ∈ P, ∑ j ∈ Q, (p i * q j) • frontOf (l i) y (r j) =
      frontOf (∑ i ∈ P, p i • l i) y (∑ j ∈ Q, q j • r j) := by
  simp only [frontOf, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- **The sum over the label behind a strand** and over the states of the triangles there, for a new
vertex behind a coupon. -/
theorem sum_behind_coupon {dL dR L L' M M' : R.Label} {t t' sL sR : ℕ}
    (Y : R.obj dL ⟶ V ⊗ R.obj dR) :
    ∑ j ∈ R.labelsOfDegree (x.1 * e.1), R.weight j • ∑ u ∈ Finset.range (R.rank x j e),
      ∑ p ∈ Finset.range (R.rank dL L' j), ∑ q ∈ Finset.range (R.rank dR M' j),
        (coneWeight R.gn 0 false e dL L x L' j t u sL p *
          coneWeight R.gp 0 false e dR M x M' j t' u sR q) •
            frontOf (R.B dL L' j p) Y (R.B' dR M' j q) =
      frontOf (R.B L L' e t) (frontOf (R.B dL L x sL) Y (R.B' dR M x sR)) (R.B' M M' e t') := by
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
    (sum_smul_frontOf Y _ _ _ _ _ _).trans (congrArg₂ (frontOf · Y ·)
      (R.sum_gn_smul_B e j x dL L L' sL t u) (R.sum_gp_smul_B' e j x dR M M' sR t' u)))).trans ?_
  have key := sum_frontOf (R.labelsOfDegree (x.1 * e.1)) R.weight
    (fun j => Finset.range (R.rank x j e)) (fun j => R.B x j e) (fun j => R.B' x j e)
    (R.sum_smul_sum_comp x e)
    (R.B L L' e t ≫ R.B dL L x sL ▷ R.obj e ≫ (α_ (R.obj dL) (R.obj x) (R.obj e)).hom) Y
    ((α_ (R.obj dR) (R.obj x) (R.obj e)).inv ≫ R.B' dR M x sR ▷ R.obj e ≫ R.B' M M' e t')
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
    congrArg (frontOf · Y _) ?_)) (key.trans (frontOf_frontOf _ _ _ _ _))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- **The sum over the label behind a strand** and over the states of the triangles there, for a new
vertex behind an arc. -/
theorem sum_behind_arc {dL dR L L' M M' : R.Label} {t t' sL sR : ℕ}
    (Y : R.obj L' ⟶ V ⊗ R.obj M') :
    ∑ j ∈ R.labelsOfDegree (e.1 * x.1), R.weight j • ∑ u ∈ Finset.range (R.rank e j x),
      ∑ p ∈ Finset.range (R.rank L' dL j), ∑ q ∈ Finset.range (R.rank M' dR j),
        (coneWeight R.gn 1 true e dL L x L' j t u sL p *
          coneWeight R.gp 1 true e dR M x M' j t' u sR q) •
            frontOf (R.B L' dL j p) Y (R.B' M' dR j q) =
      frontOf (R.B L dL x sL) (frontOf (R.B L' L e t) Y (R.B' M' M e t')) (R.B' M dR x sR) := by
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
    (sum_smul_frontOf Y _ _ _ _ _ _).trans (congrArg₂ (frontOf · Y ·)
      (R.sum_gn_smul_B x j e L' L dL t sL u) (R.sum_gp_smul_B' x j e M' M dR t' sR u)))).trans ?_
  have key := sum_frontOf (R.labelsOfDegree (e.1 * x.1)) R.weight
    (fun j => Finset.range (R.rank e j x)) (fun j => R.B e j x) (fun j => R.B' e j x)
    (R.sum_smul_sum_comp e x)
    (R.B L dL x sL ≫ R.B L' L e t ▷ R.obj x ≫ (α_ (R.obj L') (R.obj e) (R.obj x)).hom) Y
    ((α_ (R.obj M') (R.obj e) (R.obj x)).inv ≫ R.B' M' M e t' ▷ R.obj x ≫ R.B' M dR x sR)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
    congrArg (frontOf · Y _) ?_)) (key.trans (frontOf_frontOf _ _ _ _ _))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end FurtherTheory.GraphHQFT

end
