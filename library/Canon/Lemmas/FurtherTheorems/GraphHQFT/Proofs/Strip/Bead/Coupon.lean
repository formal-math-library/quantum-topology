/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Contract
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StandardBasis
import Canon.Lemmas.StateSum.Bend
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.SphericalTraceDual

/-!
# A coupon with the identity between two strands

A strand ends in a coupon with the identity, and another one starts there.  The sum over the states
of both at the coupon is the trace of the composite of their vectors.

## Main results

* `FurtherTheory.GraphHQFT.finsum_asOutput`: the sum over the states.
* `FurtherTheory.GraphHQFT.sphericalTrace_comp_asOutput`: the coupon may be turned upside down.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open StateSum (TraceDual scalarTraceForm sphericalTrace traceDualOfIso)

universe w v v' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

section Coordinates

variable (hC : IsNonDegenerate C)

include hC

/-- A linear function of a morphism by the coordinates of the morphism. -/
theorem finsum_coord {X Y : C} (x : X ⟶ Y) {Θ : (X ⟶ Y) → k} (hΘ : IsLinearMap k Θ) :
    ∑ᶠ n : ℕ, sphericalTrace k X (x ≫ covec k X Y n) * Θ (vec k X Y n) = Θ x := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (Module.finrank k (X ⟶ Y))) _
    fun n hn => ?_]
  · conv_rhs => rw [← sum_vec (k := k) hC x]
    exact ((map_sum hΘ.mk' _ _).trans (Finset.sum_congr rfl fun n _ => hΘ.map_smul _ _)).symm
  · refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hn ?_))
    simp only [vec_eq_zero h, hΘ.map_zero, mul_zero]

/-- A bilinear function of two morphisms by their coordinates. -/
theorem finsum_coord₂ {X Y X' Y' : C} (x : X ⟶ Y) (y : X' ⟶ Y') {T : (X ⟶ Y) → (X' ⟶ Y') → k}
    (hT : ∀ y, IsLinearMap k fun x => T x y) (hT' : ∀ x, IsLinearMap k (T x)) (c : k) :
    ∑ᶠ (n : ℕ) (n' : ℕ), sphericalTrace k X (x ≫ covec k X Y n) *
        sphericalTrace k X' (y ≫ covec k X' Y' n') * c * T (vec k X Y n) (vec k X' Y' n') =
      c * T x y := by
  have h : ∀ {X Y : C} {Θ : (X ⟶ Y) → k} (a : k), IsLinearMap k Θ →
      IsLinearMap k fun x => a * Θ x := fun a hΘ =>
    ⟨fun x y => by rw [hΘ.map_add, mul_add],
      fun c x => by rw [hΘ.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
  refine Eq.trans (finsum_congr fun n => ?_) (finsum_coord hC x (h c (hT y)))
  refine Eq.trans (finsum_congr fun n' => ?_) (finsum_coord hC y (h _ (h c (hT' _))))
  ring

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

/-- **A coupon with the identity**: the sum over the states of both strands at the coupon. -/
theorem finsum_asOutput (U : D) {X Y : C} (x : X ⟶ F.obj U ⊗ Y)
    (y : Y ⟶ F.obj (signed false U) ⊗ X) (c : k) :
    ∑ᶠ (n : ℕ) (n' : ℕ), sphericalTrace k X (x ≫ covec k X (F.obj U ⊗ Y) n) *
        sphericalTrace k Y (y ≫ covec k Y (F.obj (signed false U) ⊗ X) n') * c *
          sphericalTrace k X (vec k X (F.obj U ⊗ Y) n ≫ asOutput F U false (vec k Y _ n')) =
      c * sphericalTrace k X (x ≫ asOutput F U false y) := by
  have h := isLinearMap_asOutput (k := k) (F := F) U false Y X
  refine finsum_coord₂ hC x y (T := fun x y => sphericalTrace k X (x ≫ asOutput F U false y))
    (fun y => ⟨fun x x' => ?_, fun a x => ?_⟩) (fun x => ⟨fun y y' => ?_, fun a y => ?_⟩) c
  · exact (congrArg _ (Preadditive.add_comp _ _ _ x x' _)).trans (map_add _ _ _)
  · exact (congrArg _ (Linear.smul_comp _ _ _ a x _)).trans (map_smul _ _ _)
  · exact (congrArg (fun f => sphericalTrace k X (x ≫ f)) (h.map_add y y')).trans
      ((congrArg _ (Preadditive.comp_add _ _ _ x _ _)).trans (map_add _ _ _))
  · exact (congrArg (fun f => sphericalTrace k X (x ≫ f)) (h.map_smul a y)).trans
      ((congrArg _ (Linear.comp_smul _ _ _ x a _)).trans (map_smul _ _ _))

end Coordinates

variable {G : Type*} [Group G] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre]

/-- **A coupon with the identity may be turned upside down.** -/
theorem sphericalTrace_comp_asOutput (hF : IsPivotalFunctor (Grading.GCentre.forget γ))
    (U : γ.GCentre) {L R : C} (x : L ⟶ (signed (true != false) U).1 ⊗ R)
    (y : R ⟶ (signed (false != false) U).1 ⊗ L) :
    sphericalTrace k R (y ≫ asOutput (Grading.GCentre.forget γ) U true x) =
      sphericalTrace k L (x ≫ asOutput (Grading.GCentre.forget γ) U false y) := by
  obtain ⟨φ, h₁, h₂⟩ := hF U
  have key : ∀ {A A' P : C} (D : TraceDual (scalarTraceForm k) A A') (φ : P ⟶ A') (x : L ⟶ A ⊗ R)
      (y : R ⟶ P ⊗ L), scalarTraceForm k R
          (y ≫ P ◁ x ≫ (α_ P A R).inv ≫ (φ ▷ A ≫ D.ε) ▷ R ≫ (λ_ R).hom) =
        scalarTraceForm k L (x ≫ A ◁ y ≫ (α_ A P L).inv ≫ (A ◁ φ ≫ D.ε') ▷ L ≫ (λ_ L).hom) := by
    intro A A' P D φ x y
    refine Eq.trans (congrArg _ ?_) ((D.tr_comp_bendL
      (fun _ _ => StateSum.scalarTraceForm_comp_comm k) x (y ≫ φ ▷ L)).symm.trans
        (congrArg (fun f => scalarTraceForm k L (x ≫ f)) ?_))
    · simp only [TraceDual.bendL, TraceDual.symm, Category.assoc]
      rw [← whisker_exchange_assoc]
      simp
    · simp [TraceDual.bendL]
  have h := key (traceDualOfIso k (Iso.refl (U.1ᘁ : C))) φ x y
  simp only [StateSum.traceDualOfIso_ε, StateSum.traceDualOfIso_ε', Iso.refl_hom, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [StateSum.sphericalTrace_eq_scalarTraceForm]
  exact ((congrArg (fun f => scalarTraceForm k R (y ≫ _ ≫ _ ≫ f ▷ R ≫ _)) h₁.symm).trans h).trans
    (congrArg (fun f => scalarTraceForm k L (x ≫ _ ≫ _ ≫ f ▷ L ≫ _)) h₂)

end FurtherTheory.GraphHQFT

end
