/-
The exchange of two vertices in the state sum: the pairings of the state spaces and the maps that
bend one strand of a morphism.
-/
import Canon.Lemmas.Links.StateSum.VertexExchange
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.StateSum.PivotalSwap

/-!
# The exchange of two neighbouring vertices in the state sum

In the state sum of Barrett and Westbury the state space of a triangle consists of morphisms
`Q ⟶ P ⊗ R`, its vectors. The morphisms `P ⊗ R ⟶ Q` are its covectors: the trace of a composite
pairs them with the vectors. When two neighbouring vertices of the triangle are exchanged, the new
vectors become linear forms on the old ones. There are two descriptions of this symmetry. One is the
pairing `Published.StateSum.exchangePairing` of the old and the new vectors. The other one,
`StateSum.categoryLabelModel_swapData`, consists of maps that bend a strand of a morphism: they take
new vectors to old covectors and new covectors to old vectors. These are the adjoint maps of the
pairing.

## Main result

* `Published.Links.SwapData.swapData_eq_iff`: the pairings determine the maps.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB StateSum TensorNetwork
open Published.StateSum (exchangePairing exchangePairing_zero_apply exchangePairing_two_apply)

universe w v u x y

noncomputable section

namespace Published.Links.SwapData

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- In a closed diagram the strand `A` between `x` and `z` can be bent at either end. -/
theorem leftTrace_turn {A Q R : C} (x : Q ⟶ A ⊗ R) (z : R ⟶ (Aᘁ : C) ⊗ Q) :
    leftTrace (x ≫ A ◁ z ≫ (α_ A (Aᘁ : C) Q).inv ≫
        ((pivotalIso A).hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ▷ Q ≫ (λ_ Q).hom) =
      leftTrace (z ≫ (Aᘁ : C) ◁ x ≫ (α_ (Aᘁ : C) A R).inv ≫ ε_ A (Aᘁ : C) ▷ R ≫ (λ_ R).hom) := by
  let := leftDualPairing A
  rw [leftTrace_comp_comm, leftTrace_tensor]
  congr 1
  dsimp only [Pivotal.leftPartialTrace]
  rw [← leftDualPairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) A ▷ R ≫ ((Aᘁ : C) ⊗ A) ◁ z) ⊗≫ (Aᘁ : C) ◁ ε_ (Aᘁ : C) A ▷ Q ⊗≫
          (Aᘁ : C) ◁ x ⊗≫ ε_ A (Aᘁ : C) ▷ R ⊗≫ 𝟙 _ := by
      monoidal
    _ = z ⊗≫ (η_ (Aᘁ : C) A ▷ (Aᘁ : C) ⊗≫ (Aᘁ : C) ◁ ε_ (Aᘁ : C) A) ▷ Q ⊗≫
          (Aᘁ : C) ◁ x ⊗≫ ε_ A (Aᘁ : C) ▷ R ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

end Turn

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

section Nondegenerate

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Two scalars that agree on the unit object agree on every morphism. -/
theorem smul_congr {a b : k} (h : a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    a • f = b • f := by
  have e (c : k) : c • f = (λ_ X).inv ≫ (c • 𝟙 (𝟙_ C)) ▷ X ≫ (λ_ X).hom ≫ f := by simp
  rw [e, h, ← e]

/-- Let `p` be the pairing `(x, x') ↦ tr (x ≫ φ x')`, where the trace pairing is non-degenerate and
`φ` is surjective. The pairing determines `φ`, and it determines the map `ψ` adjoint to `φ`. -/
theorem eq_iff_of_isDualPair {X Y : C} {ι : Type y} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing tr X Y) b b') {X' Y' : Type*}
    {φ : X' → (Y ⟶ X)} (hφ : Function.Surjective φ) {ψ : Y' → (X ⟶ Y)} {t : X' → Y' → k}
    (ht : ∀ x' y', tr X (ψ y' ≫ φ x') = t x' y') {p : (X ⟶ Y) → X' → End (𝟙_ C)}
    (hp : ∀ x x', p x x' = tr X (x ≫ φ x') • 𝟙 (𝟙_ C)) :
    (∀ x' y, φ x' = y ↔ ∀ x, p x x' = tr X (x ≫ y) • 𝟙 (𝟙_ C)) ∧
      ∀ y' x, ψ y' = x ↔ ∀ x', p x x' = t x' y' • 𝟙 (𝟙_ C) := by
  refine ⟨fun x' y => ⟨fun e x => e ▸ hp x x', fun e => ?_⟩, fun y' x => ⟨?_, fun e => ?_⟩⟩
  · rw [← h.2 (φ x'), ← h.2 y]
    exact Finset.sum_congr rfl fun i _ => smul_congr ((hp _ _).symm.trans (e (b i))) _
  · rintro rfl x'
    rw [hp, ht]
  · rw [← h.1 (ψ y'), ← h.1 x]
    refine Finset.sum_congr rfl fun i _ => smul_congr ?_ _
    obtain ⟨x', hx'⟩ := hφ (b' i)
    rw [tracePairing_apply, tracePairing_apply, ← hx', ht, ← e, hp]

end Nondegenerate

variable [RightRigidCategory C]

/-- The dual object of `A` in duality data, identified with the right dual. -/
def dualIso {A A' : C} (D : TraceDual tr A A') : A' ≅ (Aᘁ : C) :=
  rightDualIso D.exactPairing HasRightDual.exact

/-- The evaluation of duality data is that of the right dual. -/
theorem dualIso_whiskerRight_evaluation {A A' : C} (D : TraceDual tr A A') :
    (dualIso D).hom ▷ A ≫ ε_ A (Aᘁ : C) = D.ε :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation D.exactPairing HasRightDual.exact

variable [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Pairings

variable {A A' : C} (D : TraceDual tr A A')

/-- The pairing of the state spaces for the exchange of the first two vertices of a triangle, on the
morphisms `Q ⟶ P ⊗ A` and `P ⟶ Q ⊗ A'`. Here `A'` is identified with the dual of `A`, and `P` and
`Q` with their double duals. -/
def pairing₁ (P Q : C) : (Q ⟶ P ⊗ A) →ₗ[k] (P ⟶ Q ⊗ A') →ₗ[k] End (𝟙_ C) :=
  (exchangePairing k 2 P (Qᘁ : C) A).compl₁₂
    (Linear.homCongr k (pivotalIso Q) (Iso.refl (P ⊗ A))).toLinearMap
    (Linear.homCongr k (pivotalIso P) (pivotalIso Q ⊗ᵢ dualIso D)).toLinearMap

/-- The pairing of the state spaces for the exchange of the last two vertices of a triangle, on the
morphisms `Q ⟶ A ⊗ R` and `R ⟶ A' ⊗ Q`. Here `A'` is identified with the dual of `A`, and `Q` and
`R` with their double duals. -/
def pairing₂ (Q R : C) : (Q ⟶ A ⊗ R) →ₗ[k] (R ⟶ A' ⊗ Q) →ₗ[k] End (𝟙_ C) :=
  (exchangePairing k 0 A (Qᘁ : C) R).compl₁₂
    (Linear.homCongr k (pivotalIso Q) (Iso.refl (A ⊗ R))).toLinearMap
    (Linear.homCongr k (pivotalIso R) (dualIso D ⊗ᵢ pivotalIso Q)).toLinearMap

variable {P Q R : C}

/-- The pairing for the exchange of the first two vertices is the trace after bending the last
strand. -/
theorem pairing₁_apply (x : Q ⟶ P ⊗ A) (x' : P ⟶ Q ⊗ A') :
    pairing₁ D P Q x x' = leftTrace (x ≫ D.bendR x') := by
  refine (exchangePairing_two_apply k (((pivotalIso Q).inv ≫ x) ≫ 𝟙 _)
    (((pivotalIso P).inv ≫ x') ≫ ((pivotalIso Q).hom ⊗ₘ (dualIso D).hom))).trans ?_
  rw [TraceDual.bendR, ← dualIso_whiskerRight_evaluation]
  trans leftTrace ((pivotalIso Q).inv ≫ (x ≫ x' ▷ A ≫ (α_ Q A' A).hom ≫
    Q ◁ ((dualIso D).hom ▷ A ≫ ε_ A (Aᘁ : C)) ≫ (ρ_ Q).hom) ≫ (pivotalIso Q).hom)
  · congr 1
    simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_def',
      comp_whiskerRight, associator_naturality_left_assoc, associator_naturality_middle_assoc,
      MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, rightUnitor_naturality]
  · rw [leftTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The pairing for the exchange of the last two vertices is the trace after bending the first
strand. -/
theorem pairing₂_apply (x : Q ⟶ A ⊗ R) (x' : R ⟶ A' ⊗ Q) :
    pairing₂ D Q R x x' = leftTrace (x' ≫ D.symm.bendL x) := by
  refine (exchangePairing_zero_apply k (((pivotalIso Q).inv ≫ x) ≫ 𝟙 _)
    (((pivotalIso R).inv ≫ x') ≫ ((dualIso D).hom ⊗ₘ (pivotalIso Q).hom))).trans ?_
  trans leftTrace ((pivotalIso Q).inv ≫ (x ≫ A ◁ (x' ≫ (dualIso D).hom ▷ Q) ≫
    (α_ A (Aᘁ : C) Q).inv ≫ ((pivotalIso A).hom ▷ (Aᘁ : C) ≫
      ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ▷ Q ≫ (λ_ Q).hom) ≫ (pivotalIso Q).hom)
  · congr 1
    simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_def,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, leftUnitor_naturality]
  · rw [leftTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id, leftTrace_turn]
    congr 1
    simp only [TraceDual.bendL, TraceDual.symm, ← dualIso_whiskerRight_evaluation, Category.assoc,
      comp_whiskerRight, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

end Pairings

/-- **The two versions of the exchange of two vertices agree.** Let `tr` be the trace of a pivotal
category, with scalar values. The maps of `StateSum.categoryLabelModel_swapData` are the adjoint
maps of the pairings `Published.StateSum.exchangePairing`: `Φ₁` and `Ψ₁` belong to the exchange of
the first two vertices of a triangle, and `Φ₂` and `Ψ₂` to the exchange of the last two. -/
theorem swapData_eq_iff (htr : ∀ (X : C) (f : X ⟶ X), tr X f • 𝟙 (𝟙_ C) = leftTrace f)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {J : Type x} {I₀ : Type y} [Fintype I₀] (S : J → C) (star : J ≃ J)
    (D : ∀ j, TraceDual tr (S j) (S (star j)))
    (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (p q r : J) :
    let W := categoryLabelModel_swapData hcyc S star D B B' hB
    ((∀ (x' : S p ⟶ S q ⊗ S (star r)) (y : S p ⊗ S r ⟶ S q), W.Φ₁ p q r x' = y ↔
        ∀ x, pairing₁ (D r) (S p) (S q) x x' = tr (S q) (x ≫ y) • 𝟙 (𝟙_ C)) ∧
      ∀ (y' : S q ⊗ S (star r) ⟶ S p) (x : S q ⟶ S p ⊗ S r), W.Ψ₁ p q r y' = x ↔
        ∀ x', pairing₁ (D r) (S p) (S q) x x' = tr (S p) (x' ≫ y') • 𝟙 (𝟙_ C)) ∧
    (∀ (x' : S r ⟶ S (star p) ⊗ S q) (y : S p ⊗ S r ⟶ S q), W.Φ₂ p q r x' = y ↔
        ∀ x, pairing₂ (D p) (S q) (S r) x x' = tr (S q) (x ≫ y) • 𝟙 (𝟙_ C)) ∧
      ∀ (y' : S (star p) ⊗ S q ⟶ S r) (x : S q ⟶ S p ⊗ S r), W.Ψ₂ p q r y' = x ↔
        ∀ x', pairing₂ (D p) (S q) (S r) x x' = tr (S r) (x' ≫ y') • 𝟙 (𝟙_ C) := by
  refine ⟨eq_iff_of_isDualPair (hB p q r) (φ := (D r).bendR) (ψ := (D r).unbendR)
      (t := fun x' y' => tr (S p) (x' ≫ y')) (p := fun x x' => pairing₁ (D r) (S p) (S q) x x')
      (fun y => ⟨_, (D r).bendR_symm_unbendR y⟩) (fun x' y' => ?_) fun x x' => ?_,
    eq_iff_of_isDualPair (hB p q r) (φ := (D p).bendL) (ψ := (D p).unbendL)
      (t := fun x' y' => tr (S r) (x' ≫ y')) (p := fun x x' => pairing₂ (D p) (S q) (S r) x x')
      (fun y => ⟨_, (D p).bendL_symm_unbendL y⟩) (fun x' y' => ?_) fun x x' => ?_⟩
  · rw [(D r).tr_unbendR_comp hcyc, TraceDual.symm_unbendR_bendR]
  · rw [pairing₁_apply, htr]
  · rw [(D p).tr_unbendL_comp hcyc, TraceDual.symm_unbendL_bendL]
  · rw [pairing₂_apply, (D p).tr_comp_bendL hcyc, htr]

end Published.Links.SwapData
