/-
The exchange of the handles at one vertex by crossings of pairs of strands.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.CompositeCrossing
import Canon.Lemmas.FurtherTheory.FockRosly.HandleCrossing

/-!
# Exchange of handles

The sorting braids in the exchange relation of two handles at one vertex combine to one crossing of
the pairs of their legs, at the levels of their half-edges and for the inverse braiding: it is the
crossing by which the algebra of a gluing pattern exchanges two factors. For a handle that arrives
before it leaves, the product of two entries is an entry of the tensor product after the braid of
the product of the coend algebra.

## Main results

* `FurtherTheory.FockRosly.legProduct_exchange`: the exchange of two handles.
* `FurtherTheory.FockRosly.legProduct_self`: the product of two entries of one handle.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

section Slots

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

theorem slot21_mul (k k' : Module.End R (D ⊗[R] A)) :
    slot21 (X₁ := C) (Y₂ := B) (k * k') = slot21 k * slot21 k' :=
  LinearMap.ext fun z => by
    simp [slot21, Module.End.mul_eq_comp, LinearMap.rTensor_comp, -tensorTensorTensorComm_symm]

theorem slot12_mul (k k' : Module.End R (C ⊗[R] B)) :
    slot12 (X₂ := D) (Y₁ := A) (k * k') = slot12 k * slot12 k' :=
  LinearMap.ext fun z => by
    simp [slot12, Module.End.mul_eq_comp, LinearMap.lTensor_comp, -tensorTensorTensorComm_symm]

theorem slot11_mul (k k' : Module.End R (C ⊗[R] A)) :
    slot11 (X₂ := D) (Y₂ := B) (k * k') = slot11 k * slot11 k' :=
  LinearMap.ext fun z => by
    simp [slot11, Module.End.mul_eq_comp, LinearMap.rTensor_comp, -tensorTensorTensorComm_symm]

theorem slot22_mul (k k' : Module.End R (D ⊗[R] B)) :
    slot22 (X₁ := C) (Y₁ := A) (k * k') = slot22 k * slot22 k' :=
  LinearMap.ext fun z => by
    simp [slot22, Module.End.mul_eq_comp, LinearMap.lTensor_comp, -tensorTensorTensorComm_symm]

variable {a₁₁ p₁₁ : Module.End R (A ⊗[R] C)} {a₁₂ p₁₂ : Module.End R (B ⊗[R] C)}
  {a₂₁ p₂₁ : Module.End R (A ⊗[R] D)} {a₂₂ p₂₂ : Module.End R (B ⊗[R] D)}
  {n₁₁ : Module.End R (C ⊗[R] A)} {n₁₂ : Module.End R (C ⊗[R] B)}
  {n₂₁ : Module.End R (D ⊗[R] A)} {n₂₂ : Module.End R (D ⊗[R] B)}

/-- A map that exchanges two pairs by maps of their slots, after maps of the slots: the maps
compose slot by slot, if no slot that is changed afterwards stands in the way. -/
theorem comp_slots {K : (C ⊗[R] D) ⊗[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) ⊗[R] (C ⊗[R] D)}
    (hK : K ∘ₗ (TensorProduct.comm R (A ⊗[R] B) (C ⊗[R] D)).toLinearMap =
      slot21 a₁₂ * slot11 a₁₁ * slot22 a₂₂ * slot12 a₂₁)
    (h₂₁ : a₂₁ * slotFlip n₂₁ = p₂₁) (h₁₁ : a₁₁ * slotFlip n₁₁ = p₁₁)
    (h₂₂ : a₂₂ * slotFlip n₂₂ = p₂₂) (h₁₂ : a₁₂ * slotFlip n₁₂ = p₁₂)
    (c₁ : p₂₁ = LinearMap.id ∨ n₁₁ = LinearMap.id) (c₂ : p₂₁ = LinearMap.id ∨ n₂₂ = LinearMap.id)
    (c₃ : p₁₁ = LinearMap.id ∨ n₁₂ = LinearMap.id) (c₄ : p₂₂ = LinearMap.id ∨ n₁₂ = LinearMap.id) :
    K ∘ₗ (slot21 n₂₁ * slot11 n₁₁ * slot22 n₂₂ * slot12 n₁₂) =
      (slot21 p₁₂ * slot11 p₁₁ * slot22 p₂₂ * slot12 p₂₁) ∘ₗ
        (TensorProduct.comm R (C ⊗[R] D) (A ⊗[R] B)).toLinearMap := by
  let E := Module.End R ((A ⊗[R] B) ⊗[R] (C ⊗[R] D))
  have e₁ : slot12 p₂₁ * slot11 (slotFlip n₁₁) = (slot11 (slotFlip n₁₁) * slot12 p₂₁ : E) := by
    rcases c₁ with rfl | rfl <;> simp [slotFlip_id, slot12_id, slot11_id]
  have e₂ : slot12 p₂₁ * slot22 (slotFlip n₂₂) = (slot22 (slotFlip n₂₂) * slot12 p₂₁ : E) := by
    rcases c₂ with rfl | rfl <;> simp [slotFlip_id, slot12_id, slot22_id]
  have e₃ : slot11 p₁₁ * slot21 (slotFlip n₁₂) = (slot21 (slotFlip n₁₂) * slot11 p₁₁ : E) := by
    rcases c₃ with rfl | rfl <;> simp [slotFlip_id, slot11_id, slot21_id]
  have e₄ : slot22 p₂₂ * slot21 (slotFlip n₁₂) = (slot21 (slotFlip n₁₂) * slot22 p₂₂ : E) := by
    rcases c₄ with rfl | rfl <;> simp [slotFlip_id, slot22_id, slot21_id]
  have key : (slot21 a₁₂ * slot11 a₁₁ * slot22 a₂₂ * slot12 a₂₁) *
        (slot12 (slotFlip n₂₁) * slot11 (slotFlip n₁₁) * slot22 (slotFlip n₂₂) *
          slot21 (slotFlip n₁₂)) =
      (slot21 p₁₂ * slot11 p₁₁ * slot22 p₂₂ * slot12 p₂₁ : E) :=
    calc _ = slot21 a₁₂ * slot11 a₁₁ * slot22 a₂₂ * (slot12 a₂₁ * slot12 (slotFlip n₂₁)) *
          slot11 (slotFlip n₁₁) * slot22 (slotFlip n₂₂) * slot21 (slotFlip n₁₂) := by
          simp only [mul_assoc]
      _ = slot21 a₁₂ * slot11 a₁₁ * slot22 a₂₂ * (slot12 p₂₁ * slot11 (slotFlip n₁₁)) *
          slot22 (slotFlip n₂₂) * slot21 (slotFlip n₁₂) := by
        rw [← slot12_mul, h₂₁]; simp only [mul_assoc]
      _ = slot21 a₁₂ * slot11 a₁₁ * (slot22 a₂₂ * slot11 (slotFlip n₁₁)) *
          (slot12 p₂₁ * slot22 (slotFlip n₂₂)) * slot21 (slotFlip n₁₂) := by
        rw [e₁]; simp only [mul_assoc]
      _ = slot21 a₁₂ * (slot11 a₁₁ * slot11 (slotFlip n₁₁)) *
          (slot22 a₂₂ * slot22 (slotFlip n₂₂)) * (slot12 p₂₁ * slot21 (slotFlip n₁₂)) := by
        rw [e₂, ← slot11_slot22_comm]; simp only [mul_assoc]
      _ = slot21 a₁₂ * slot11 p₁₁ * (slot22 p₂₂ * slot21 (slotFlip n₁₂)) * slot12 p₂₁ := by
        rw [← slot11_mul, ← slot22_mul, h₁₁, h₂₂, ← slot21_slot12_comm]; simp only [mul_assoc]
      _ = slot21 a₁₂ * (slot11 p₁₁ * slot21 (slotFlip n₁₂)) * slot22 p₂₂ * slot12 p₂₁ := by
        rw [e₄]; simp only [mul_assoc]
      _ = _ := by rw [e₃, ← mul_assoc, ← slot21_mul, h₁₂]
  rw [← hK, Module.End.mul_eq_comp, LinearMap.comp_assoc, comm_comp_slots n₂₁ n₁₁ n₂₂ n₁₂] at key
  rw [← key, LinearMap.comp_assoc, LinearMap.comp_assoc, TensorProduct.comm_comp_comm,
    LinearMap.comp_id]

theorem surjective_conj (e : C ≃ₗ[R] D) {f : Module.End R D} (hf : Function.Surjective f) :
    Function.Surjective (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) :=
  e.symm.surjective.comp (hf.comp e.surjective)

theorem surjective_front {f : Module.End R (C ⊗[R] A)} (hf : Function.Surjective f) :
    Function.Surjective (front B f) :=
  (TensorProduct.assoc R C A B).surjective.comp ((LinearMap.rTensor_surjective B hf).comp
    (TensorProduct.assoc R C A B).symm.surjective)

theorem surjective_onSecond {f : Module.End R (D ⊗[R] A)} (hf : Function.Surjective f) :
    Function.Surjective (onSecond (C := C) f) :=
  surjective_conj (TensorProduct.assoc R C D A) (LinearMap.lTensor_surjective C hf)

/-- A composite of surjective maps of the slots is surjective. -/
theorem surjective_slots {k₂₁ : Module.End R (D ⊗[R] A)} {k₁₁ : Module.End R (C ⊗[R] A)}
    {k₂₂ : Module.End R (D ⊗[R] B)} {k₁₂ : Module.End R (C ⊗[R] B)}
    (h₂₁ : Function.Surjective k₂₁) (h₁₁ : Function.Surjective k₁₁)
    (h₂₂ : Function.Surjective k₂₂) (h₁₂ : Function.Surjective k₁₂) :
    Function.Surjective (slot21 k₂₁ * slot11 k₁₁ * slot22 k₂₂ * slot12 k₁₂ :
      Module.End R ((C ⊗[R] D) ⊗[R] (A ⊗[R] B))) := by
  let E := Module.End R ((C ⊗[R] D) ⊗[R] (A ⊗[R] B))
  have e₂₁ : Function.Surjective (slot21 k₂₁ : E) :=
    surjective_conj _ (LinearMap.rTensor_surjective _ h₂₁)
  have e₁₁ : Function.Surjective (slot11 k₁₁ : E) :=
    surjective_conj _ (LinearMap.rTensor_surjective _ h₁₁)
  have e₂₂ : Function.Surjective (slot22 k₂₂ : E) :=
    surjective_conj _ (LinearMap.lTensor_surjective _ h₂₂)
  have e₁₂ : Function.Surjective (slot12 k₁₂ : E) :=
    surjective_conj _ (LinearMap.lTensor_surjective _ h₁₂)
  simp only [Module.End.mul_eq_comp, LinearMap.coe_comp]
  exact ((e₂₁.comp e₁₁).comp e₂₂).comp e₁₂

end Slots

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {X X' Y Y' : HadicWeightRep Λ B α}

/-- The operator on `Y ⊗ X` of a crossing of `X` with `Y`. -/
def passOp (c : X ⊗ Y ≅ Y ⊗ X) : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) :=
  c.hom.hom ∘ₗ (TensorProduct.comm ℂ⟦X⟧ Y.M X.M).toLinearMap

theorem passOp_crossLeft (f : X ⊗ Y ≅ Y ⊗ X) (f' : X' ⊗ Y ≅ Y ⊗ X') :
    passOp (crossLeft f f') = front X'.M (passOp f) ∘ₗ past X.M (passOp f') := by
  refine TensorProduct.ext_threefold' fun y x x' => ?_
  have h := LinearMap.congr_fun
    (f := front X'.M (passOp f) ∘ₗ (TensorProduct.leftComm ℂ⟦X⟧ X.M Y.M X'.M).toLinearMap ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ X.M (Y.M ⊗[ℂ⟦X⟧] X'.M) x)
    (g := ((α_ X Y X').inv ≫ f.hom ▷ X' ≫ (α_ Y X X').hom).hom ∘ₗ
      TensorProduct.mk ℂ⟦X⟧ X.M (Y.M ⊗[ℂ⟦X⟧] X'.M) x)
    (TensorProduct.ext' fun _ _ => rfl)
  exact (h (f'.hom.hom (x' ⊗ₜ y))).symm

theorem passOp_crossRight (g : X ⊗ Y ≅ Y ⊗ X) (g' : X ⊗ Y' ≅ Y' ⊗ X) :
    passOp (crossRight g g') = onSecond (passOp g') ∘ₗ onFirst (passOp g) := by
  refine TensorProduct.ext_threefold fun y y' x => ?_
  have h := LinearMap.congr_fun
    (f := onSecond (passOp g') ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M X.M).symm.toLinearMap ∘ₗ
      (TensorProduct.leftComm ℂ⟦X⟧ Y'.M Y.M X.M).toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ Y'.M (Y.M ⊗[ℂ⟦X⟧] X.M) y')
    (g := ((α_ Y X Y').hom ≫ Y ◁ g'.hom ≫ (α_ Y Y' X).inv).hom ∘ₗ
      (TensorProduct.mk ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) Y'.M).flip y')
    (TensorProduct.ext' fun _ _ => rfl)
  exact (h (g.hom.hom (x ⊗ₜ y))).symm

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The crossing of two pairs on the slots. -/
theorem passOp_pairCrossing {L : Type*} [LinearOrder L] (p q : L × L) :
    passOp (pairCrossing p q X X' Y Y') =
      slot21 (passOp (levelBraiding p.1 q.2 X Y')) * slot11 (passOp (levelBraiding p.1 q.1 X Y)) *
        slot22 (passOp (levelBraiding p.2 q.2 X' Y')) *
          slot12 (passOp (levelBraiding p.2 q.1 X' Y)) := by
  rw [pairCrossing, passOp_crossLeft, passOp_crossRight, passOp_crossRight]
  refine (congrArg₂ (· ∘ₗ ·) ?_ ?_).trans (mul_assoc _ _ _).symm
  · exact (front_comp_front (B := X'.M) (onSecond (C := Y.M) _) (onFirst (D := Y'.M) _)).symm.trans
      (congrArg₂ (· ∘ₗ ·) (front_onSecond _) (front_onFirst _))
  · exact (past_comp_past (X := X.M) (onSecond (C := Y.M) _) (onFirst (D := Y'.M) _)).symm.trans
      (congrArg₂ (· ∘ₗ ·) (past_onSecond _) (past_onFirst _))

variable {L : Type*} [LinearOrder L]

theorem passOp_mul_slotFlip {p q : L} (h : p ≠ q) :
    passOp (@levelBraiding (HadicWeightRep Λ B α) _ _ (reverseBraiding _) L _ p q X Y) *
      slotFlip (crossIf (q < p) Y X) = crossIf (p < q) X Y := by
  rcases h.lt_or_gt with h | h
  · rw [crossIf_neg h.not_gt, crossIf_pos h, slotFlip_id,
      @levelBraiding_of_gt (HadicWeightRep Λ B α) _ _ (reverseBraiding _) L _ p q h]
    rfl
  · rw [crossIf_neg h.not_gt, crossIf_pos h,
      @levelBraiding_of_lt (HadicWeightRep Λ B α) _ _ (reverseBraiding _) L _ p q h]
    refine LinearMap.ext fun z => ?_
    exact (congrArg (fun u => (β_ Y X).inv.hom u) (TensorProduct.comm_comm _ _ _ _)).trans
      ((LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (β_ Y X).hom_inv_id) _).trans
        (TensorProduct.comm_comm _ _ _ z))

/-- The crossings of a pair at the levels `q` over a pair at the levels `p` on its left. -/
def levelSorting (p q : L × L) (X X' Y Y' : HadicWeightRep Λ B α) :
    Module.End ℂ⟦X⟧ ((X.M ⊗[ℂ⟦X⟧] X'.M) ⊗[ℂ⟦X⟧] (Y.M ⊗[ℂ⟦X⟧] Y'.M)) :=
  slot21 (crossIf (q.1 < p.2) Y X') * slot11 (crossIf (q.1 < p.1) Y X) *
    slot22 (crossIf (q.2 < p.2) Y' X') * slot12 (crossIf (q.2 < p.1) Y' X)

/-- The crossing of two pairs for the inverse braiding, as a map of modules. -/
def exchangeMap (p q : L × L) (X X' Y Y' : HadicWeightRep Λ B α) :
    (X.M ⊗[ℂ⟦X⟧] X'.M) ⊗[ℂ⟦X⟧] (Y.M ⊗[ℂ⟦X⟧] Y'.M) →ₗ[ℂ⟦X⟧]
      (Y.M ⊗[ℂ⟦X⟧] Y'.M) ⊗[ℂ⟦X⟧] (X.M ⊗[ℂ⟦X⟧] X'.M) :=
  (inversePairCrossing X X' Y Y' p q).hom.hom

theorem exchangeMap_comp_levelSorting {p q : L × L} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h : IsApart p q) :
    exchangeMap p q X X' Y Y' ∘ₗ levelSorting p q X X' Y Y' =
      levelSorting q p Y Y' X X' ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (X.M ⊗[ℂ⟦X⟧] X'.M) (Y.M ⊗[ℂ⟦X⟧] Y'.M)).toLinearMap := by
  have hK : exchangeMap p q X X' Y Y' ∘ₗ
      (TensorProduct.comm ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] Y'.M) (X.M ⊗[ℂ⟦X⟧] X'.M)).toLinearMap = _ :=
    @passOp_pairCrossing _ _ _ _ _ _ _ _ _ _ X X' Y Y' (reverseBraiding _) L _ p q
  have c {a b c d : L} (h : a < b → ¬c < d) (X Y Z T : HadicWeightRep Λ B α) :
      crossIf (a < b) X Y = LinearMap.id ∨ crossIf (c < d) Z T = LinearMap.id := by
    by_cases k : a < b
    · exact .inr (crossIf_neg (h k) Z T)
    · exact .inl (crossIf_neg k X Y)
  exact comp_slots hK (passOp_mul_slotFlip h.2.2.1) (passOp_mul_slotFlip h.1)
    (passOp_mul_slotFlip h.2.2.2) (passOp_mul_slotFlip h.2.1)
    (c (fun k => (hp.trans k).not_gt) ..) (c (fun k => (k.trans hq).not_gt) ..)
    (c (fun k => (k.trans hq).not_gt) ..) (c (fun k => (hp.trans k).not_gt) ..)

theorem surjective_crossIf (k : Prop) (X Y : HadicWeightRep Λ B α) :
    Function.Surjective (crossIf k X Y) := by
  by_cases hk : k
  · rw [crossIf_pos hk]
    exact fun z => ⟨_, crossingOp_crossInv X Y z⟩
  · rw [crossIf_neg hk]
    exact Function.surjective_id

theorem surjective_levelSorting (p q : L × L) (X X' Y Y' : HadicWeightRep Λ B α) :
    Function.Surjective (levelSorting p q X X' Y Y') :=
  surjective_slots (surjective_crossIf _ _ _) (surjective_crossIf _ _ _) (surjective_crossIf _ _ _)
    (surjective_crossIf _ _ _)

/-- The braid of the coend algebra for the inverse braiding undoes the crossing of the first leg of
the second pair over both legs of the first. -/
theorem inverseCoendBraid_front (x : X.M) (x' : X'.M) (y : Y.M) (y' : Y'.M) :
    (inverseCoendBraid X X' Y Y').hom
        (front Y'.M (crossingOp Y (X ⊗ X')) ((x ⊗ₜ[ℂ⟦X⟧] x') ⊗ₜ[ℂ⟦X⟧] (y ⊗ₜ[ℂ⟦X⟧] y'))) =
      (y ⊗ₜ[ℂ⟦X⟧] x) ⊗ₜ[ℂ⟦X⟧] (x' ⊗ₜ[ℂ⟦X⟧] y') := by
  let r := (α_ Y (X ⊗ X') Y').hom ≫ Y ◁ (α_ X X' Y').hom ≫ (α_ Y X (X' ⊗ Y')).inv
  have h := congrArg (fun u => ((β_ Y (X ⊗ X')).inv ▷ Y' ≫ r).hom u)
    ((TensorProduct.assoc ℂ⟦X⟧ (X.M ⊗[ℂ⟦X⟧] X'.M) Y.M Y'.M).symm_apply_apply
      ((β_ Y (X ⊗ X')).hom.hom (y ⊗ₜ (x ⊗ₜ x')) ⊗ₜ[ℂ⟦X⟧] y'))
  have h' := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (β_ Y (X ⊗ X')).hom_inv_id)
    (y ⊗ₜ (x ⊗ₜ x'))
  exact h.trans (congrArg (fun u => r.hom (u ⊗ₜ[ℂ⟦X⟧] y')) h')

/-- The braid of a loop that leaves first undoes the crossing of both legs of the second pair over
the second leg of the first. -/
theorem loopCrossing_onSecond (x : X.M) (x' : X'.M) (y : Y.M) (y' : Y'.M) :
    (loopCrossing X X' Y Y').hom (onSecond (crossingOp (Y ⊗ Y') X')
        ((x ⊗ₜ[ℂ⟦X⟧] x') ⊗ₜ[ℂ⟦X⟧] (y ⊗ₜ[ℂ⟦X⟧] y'))) =
      (x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] (y' ⊗ₜ[ℂ⟦X⟧] x') := by
  rw [loopCrossing_eq]
  let r := X ◁ (α_ Y Y' X').hom ≫ (α_ X Y (Y' ⊗ X')).inv
  have h := congrArg (fun u => (X ◁ (β_ (Y ⊗ Y') X').inv ≫ r).hom u)
    ((TensorProduct.assoc ℂ⟦X⟧ X.M X'.M (Y.M ⊗[ℂ⟦X⟧] Y'.M)).apply_symm_apply
      (x ⊗ₜ[ℂ⟦X⟧] (β_ (Y ⊗ Y') X').hom.hom ((y ⊗ₜ y') ⊗ₜ x')))
  have h' := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (β_ (Y ⊗ Y') X').hom_inv_id)
    ((y ⊗ₜ y') ⊗ₜ x')
  exact h.trans (congrArg (fun u => r.hom (x ⊗ₜ[ℂ⟦X⟧] u)) h')

section Graph

variable {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}

variable (Γ) in
/-- The products of an entry of `e` and one of `f`, on the legs of the two edges, those with the
sides `a` and `b` first. -/
def legProduct (a b : Bool) (e f : S) (W W' : HadicWeightRep Λ B α) :
    ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
        ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M) →ₗ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e f W W' ∘ₗ
    TensorProduct.map (edgePair a W) (edgePair b W')

/-- The order of the half-edges of `e` and `f` at one vertex, through levels in a linear order. -/
def IsLevel (Γ : CiliatedGraph V H) (e f : H) (s t : Bool → L) : Prop :=
  ∀ x y, Γ.Before (Γ.edgeEnd e x) (Γ.edgeEnd f y) ∧ s x < t y ∨
    Γ.Before (Γ.edgeEnd f y) (Γ.edgeEnd e x) ∧ t y < s x

theorem IsLevel.symm {e f : H} {s t : Bool → L} (h : IsLevel Γ e f s t) : IsLevel Γ f e t s :=
  fun x y => (h y x).symm

theorem IsLevel.crosses_iff {e f : H} {s t : Bool → L} (h : IsLevel Γ e f s t) (x y : Bool) :
    Crosses Γ e f x y ↔ t y < s x := by
  rcases h x y with ⟨hb, hl⟩ | ⟨hb, hl⟩
  · refine iff_of_false ?_ hl.not_gt
    rintro (h' | ⟨-, h'⟩)
    · exact before_asymm Γ hb h'
    · exact before_asymm Γ (h' ▸ hb) (h' ▸ hb)
  · exact iff_of_true (.inl hb) hl

theorem IsLevel.reorder {e f : H} {s t : Bool → L} (h : IsLevel Γ e f s t) {a b : Bool}
    (ha : firstSide Γ e = a) (hb : firstSide Γ f = b) (W W' : HadicWeightRep Λ B α) :
    Γ.reorder e f W W' ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        levelSorting (s a, s (!a)) (t b, t (!b)) (legExt a W) (legExt (!a) W) (legExt b W')
          (legExt (!b) W') := by
  rw [reorder_edgePair W W' a b Γ ha hb]
  simp only [h.crosses_iff]
  rfl

theorem isApart_of_isLevel {e f : H} {s t : Bool → L} (h : IsLevel Γ e f s t) (a b : Bool) :
    IsApart (s a, s (!a)) (t b, t (!b)) :=
  have k x y : s x ≠ t y := (h x y).elim (fun h => h.2.ne) fun h => h.2.ne'
  ⟨k _ _, k _ _, k _ _, k _ _⟩

/-- The exchange relation of two edges. -/
theorem mk_freeProduct_reorder {e f : S} (hne : e ≠ f) (W W' : HadicWeightRep Λ B α)
    (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    RelationAlgebra.mk Γ S (freeProduct S e f W W' (Γ.reorder e.1 f.1 W W' z)) =
      RelationAlgebra.mk Γ S (freeProduct S f e W' W (Γ.reorder f.1 e.1 W' W
        (TensorProduct.comm ℂ⟦X⟧ (EntrySpace W) (EntrySpace W') z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    exact RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inr (.inr (.inr ⟨e, f, hne, W, W', p, q, rfl, rfl⟩)))

theorem legProduct_comp_levelSorting {e f : S} {s t : Bool → L} (h : IsLevel Γ e.1 f.1 s t)
    {a b : Bool} (ha : firstSide Γ e.1 = a) (hb : firstSide Γ f.1 = b)
    (W W' : HadicWeightRep Λ B α) :
    legProduct Γ a b e f W W' ∘ₗ levelSorting (s a, s (!a)) (t b, t (!b)) (legExt a W)
        (legExt (!a) W) (legExt b W') (legExt (!b) W') =
      legProduct Γ b a f e W' W ∘ₗ levelSorting (t b, t (!b)) (s a, s (!a)) (legExt b W')
        (legExt (!b) W') (legExt a W) (legExt (!a) W) ∘ₗ
          (TensorProduct.comm ℂ⟦X⟧ _ _).toLinearMap := by
  have hne : e ≠ f := by
    rintro rfl
    exact (h a a).elim (fun h => before_asymm Γ h.1 h.1) fun h => before_asymm Γ h.1 h.1
  refine LinearMap.ext fun u => ?_
  have h₁ := LinearMap.congr_fun (h.reorder ha hb W W') u
  have h₂ := LinearMap.congr_fun (h.symm.reorder hb ha W' W) (TensorProduct.comm ℂ⟦X⟧ _ _ u)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, legProduct, AlgHom.toLinearMap_apply]
    at h₁ h₂ ⊢
  rw [← h₁, ← h₂, mk_freeProduct_reorder hne, TensorProduct.map_comm]

theorem legProduct_exchange {e f : S} {s t : Bool → L} (h : IsLevel Γ e.1 f.1 s t) {a b : Bool}
    (ha : firstSide Γ e.1 = a) (hb : firstSide Γ f.1 = b) (hs : s a < s (!a)) (ht : t b < t (!b))
    (W W' : HadicWeightRep Λ B α) :
    legProduct Γ a b e f W W' = legProduct Γ b a f e W' W ∘ₗ
      exchangeMap (s a, s (!a)) (t b, t (!b)) (legExt a W) (legExt (!a) W) (legExt b W')
        (legExt (!b) W') := by
  refine (LinearMap.cancel_right (surjective_levelSorting (s a, s (!a)) (t b, t (!b)) (legExt a W)
    (legExt (!a) W) (legExt b W') (legExt (!b) W'))).1 ?_
  rw [legProduct_comp_levelSorting h ha hb, LinearMap.comp_assoc,
    exchangeMap_comp_levelSorting hs ht (isApart_of_isLevel h a b)]

theorem mk_freeProduct_self (e : S) (W W' : HadicWeightRep Λ B α) (φ : (dual W).M) (v : W.M)
    (ψ : (dual W').M) (w : W'.M) :
    RelationAlgebra.mk Γ S (freeProduct S e e W W'
        (Γ.reorder e.1 e.1 W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)))) =
      RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inr (.inr (.inl ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩)))

/-- The crossings of a loop that arrives first. -/
theorem reorder_arriving {e : H} (h : Γ.Before (Γ.flip e) e) (W W' : HadicWeightRep Λ B α) :
    Γ.reorder e e W W' ∘ₗ TensorProduct.map (edgePair true W) (edgePair true W') =
      TensorProduct.map (edgePair true W) (edgePair true W') ∘ₗ
        front W'.M (crossingOp (dual W') (dual W ⊗ W)) := by
  have ha : firstSide Γ e = true := if_neg (before_asymm Γ h)
  have n (x : H) : ¬Γ.Before x x := fun i => before_asymm Γ i i
  have c (x y : Bool) : Crosses Γ e e x y ↔ y = true := by
    cases x <;> cases y <;> simp [Crosses, edgeEnd, h, n, before_asymm Γ h]
  rw [reorder_edgePair W W' true true Γ ha ha, crossIf_pos ((c _ _).2 rfl),
    crossIf_pos ((c _ _).2 rfl), crossIf_neg (mt (c _ (!true)).1 Bool.false_ne_true),
    crossIf_neg (mt (c _ (!true)).1 Bool.false_ne_true), slot22_id, slot12_id, mul_one, mul_one]
  exact congrArg (TensorProduct.map (edgePair true W) (edgePair true W') ∘ₗ ·)
    (front_crossingOp_tensor (dual W') W' (dual W) W).symm

/-- **A loop that arrives first**: the product of two entries is an entry of the tensor product,
after the braid of the coend algebra for the inverse braiding. -/
theorem legProduct_self {e : S} (h : Γ.Before (Γ.flip e.1) e.1) (W W' : HadicWeightRep Λ B α) :
    legProduct Γ true true e e W W' = (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ
      freeEntry S e (W ⊗ W') ∘ₗ TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        (inverseCoendBraid (dual W) W (dual W') W').hom := by
  have hs := surjective_front (B := W'.M)
    fun z => ⟨_, crossingOp_crossInv (dual W') (dual W ⊗ W) z⟩
  refine (LinearMap.cancel_right hs).1 (TensorProduct.ext_fourfold' fun φ v ψ w => ?_)
  have h₁ := LinearMap.congr_fun (reorder_arriving h W W')
    ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  refine (congrArg (fun x => RelationAlgebra.mk Γ S (freeProduct S e e W W' x)) h₁.symm).trans ?_
  refine (mk_freeProduct_self e W W' φ v ψ w).trans ?_
  exact congrArg (fun x => RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W')
    (TensorProduct.map (tensorForm W' W) LinearMap.id x))) (inverseCoendBraid_front φ v ψ w).symm

/-- The crossings of a loop that leaves first. -/
theorem reorder_leaving {e : H} (h : Γ.Before e (Γ.flip e)) (W W' : HadicWeightRep Λ B α) :
    Γ.reorder e e W W' ∘ₗ TensorProduct.map (edgePair false W) (edgePair false W') =
      TensorProduct.map (edgePair false W) (edgePair false W') ∘ₗ
        onSecond (crossingOp (W' ⊗ dual W') (dual W)) := by
  have ha : firstSide Γ e = false := if_pos h
  have n (x : H) : ¬Γ.Before x x := fun i => before_asymm Γ i i
  have c (x y : Bool) : Crosses Γ e e x y ↔ x = true := by
    cases x <;> cases y <;> simp [Crosses, edgeEnd, h, n, before_asymm Γ h, Γ.flip_ne]
  rw [reorder_edgePair W W' false false Γ ha ha, crossIf_pos ((c (!false) _).2 rfl),
    crossIf_neg (mt (c false _).1 Bool.false_ne_true), crossIf_pos ((c (!false) _).2 rfl),
    crossIf_neg (mt (c false _).1 Bool.false_ne_true), slot11_id, slot12_id, mul_one, mul_one]
  exact congrArg (TensorProduct.map (edgePair false W) (edgePair false W') ∘ₗ ·)
    (onSecond_crossingOp_tensor W' (dual W') W (dual W)).symm

/-- **A loop that leaves first**: the product of two entries is an entry of the tensor product,
after the braid that carries both legs of the second past the target leg of the first. -/
theorem legProduct_self_leaving {e : S} (h : Γ.Before e.1 (Γ.flip e.1))
    (W W' : HadicWeightRep Λ B α) :
    legProduct Γ false false e e W W' = (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ
      freeEntry S e (W ⊗ W') ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (W ⊗ W').M (Module.Dual ℂ⟦X⟧ (W ⊗ W').M)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (tensorForm W' W) ∘ₗ
            (loopCrossing W (dual W) W' (dual W')).hom := by
  have hs := surjective_onSecond (C := W.M)
    fun z => ⟨_, crossingOp_crossInv (W' ⊗ dual W') (dual W) z⟩
  refine (LinearMap.cancel_right hs).1 (TensorProduct.ext_fourfold' fun v φ w ψ => ?_)
  have h₁ := LinearMap.congr_fun (reorder_leaving h W W')
    ((v ⊗ₜ[ℂ⟦X⟧] φ) ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] ψ))
  refine (congrArg (fun x => RelationAlgebra.mk Γ S (freeProduct S e e W W' x)) h₁.symm).trans ?_
  refine (mk_freeProduct_self e W W' φ v ψ w).trans ?_
  exact congrArg (fun x => RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W')
    (TensorProduct.comm ℂ⟦X⟧ (W ⊗ W').M (Module.Dual ℂ⟦X⟧ (W ⊗ W').M)
      (TensorProduct.map LinearMap.id (tensorForm W' W) x)))) (loopCrossing_onSecond v φ w ψ).symm

/-- The exchange of two handles that arrive first, in a graph with one vertex. -/
theorem legProduct_arriving (hS : Γ.IsOrientation S) {l : H → L} (hl : Function.Injective l)
    (hΓ : ∀ h h', Γ.Before h h' ↔ l h < l h') {e f : S} (hne : e ≠ f)
    (he : l (Γ.flip e.1) < l e.1) (hf : l (Γ.flip f.1) < l f.1) (W W' : HadicWeightRep Λ B α) :
    legProduct Γ true true e f W W' = legProduct Γ true true f e W' W ∘ₗ
      (inversePairCrossing (dual W) W (dual W') W' (l (Γ.flip e.1), l e.1)
        (l (Γ.flip f.1), l f.1)).hom.hom := by
  have h : IsLevel Γ e.1 f.1 (fun x => l (Γ.edgeEnd e.1 x)) fun y => l (Γ.edgeEnd f.1 y) :=
    fun x y => (lt_or_gt_of_ne fun k => hne (edgeEnd_injective Γ hS (hl k)).1).imp
      (fun k => ⟨(hΓ _ _).2 k, k⟩) fun k => ⟨(hΓ _ _).2 k, k⟩
  have a {h : H} (k : l (Γ.flip h) < l h) : firstSide Γ h = true :=
    if_neg (before_asymm Γ ((hΓ _ _).2 k))
  exact legProduct_exchange h (a he) (a hf) he hf W W'

end Graph

end FurtherTheory.FockRosly
