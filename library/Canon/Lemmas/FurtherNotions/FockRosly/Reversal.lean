/-
The entries of a reversed edge, and the crossings of their legs.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegMoves
import Canon.Lemmas.FurtherNotions.FockRosly.Pivot

/-!
# The entries of a reversed edge

An entry of an edge in a representation `W` is an entry of the reversed edge in the dual of `W`:
its form becomes the vector, and its vector a form through the pivotal structure. The two legs keep
their half-edges, so the positive braids that sort the legs of two entries are the same.

## Main definitions

* `FurtherNotions.reverseEntry hf W`: an entry in `W` as an entry of the reversed edge.

## Main results

* `FurtherNotions.reorder_reverse_left`, `FurtherNotions.reorder_reverse_right`: the sorting braid of two
  edges, one of them reversed.
* `FurtherNotions.exists_reorder_reverse_self`: the sorting braids of an edge and of the reversed edge
  with themselves differ in the crossing at the target.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Combinatorics
  Combinatorics.CiliatedGraph QuantumGroup QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace FurtherNotions

section Slots

variable {R : Type*} [CommRing R] {M N M' N' X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
  [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup X₁'] [Module R X₁']
  [AddCommGroup X₂'] [Module R X₂'] [AddCommGroup Y₁'] [Module R Y₁'] [AddCommGroup Y₂']
  [Module R Y₂']

/-- A map that carries two operators to each other does so in other coordinates. -/
theorem symm_comp_comp_comp {e : M ≃ₗ[R] N} {e' : M' ≃ₗ[R] N'} {m : M →ₗ[R] M'} {n : N →ₗ[R] N'}
    (he : e'.toLinearMap ∘ₗ m = n ∘ₗ e.toLinearMap) {k : Module.End R N} {k' : Module.End R N'}
    (h : k' ∘ₗ n = n ∘ₗ k) : (e'.symm.toLinearMap ∘ₗ k' ∘ₗ e'.toLinearMap) ∘ₗ m =
      m ∘ₗ e.symm.toLinearMap ∘ₗ k ∘ₗ e.toLinearMap := by
  refine LinearMap.ext fun z => e'.symm_apply_eq.2 ?_
  have h₁ := LinearMap.congr_fun he (e.symm (k (e z)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h₁ ⊢
  exact (congrArg k' (LinearMap.congr_fun he z)).trans ((LinearMap.congr_fun h (e z)).trans h₁.symm)

/-- A map that carries operators to each other does so for their products. -/
theorem comp_mul {m : M →ₗ[R] M'} {k l : Module.End R M} {k' l' : Module.End R M'}
    (hk : k' ∘ₗ m = m ∘ₗ k) (hl : l' ∘ₗ m = m ∘ₗ l) : (k' * l') ∘ₗ m = m ∘ₗ (k * l) := by
  rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, hl, ← LinearMap.comp_assoc, hk,
    LinearMap.comp_assoc, Module.End.mul_eq_comp]

variable {x₁ : X₁ →ₗ[R] X₁'} {x₂ : X₂ →ₗ[R] X₂'} {y₁ : Y₁ →ₗ[R] Y₁'} {y₂ : Y₂ →ₗ[R] Y₂'}

/-- The maps of two slots are natural. -/
theorem slot11_natural {k : Module.End R (X₁ ⊗[R] Y₁)} {k' : Module.End R (X₁' ⊗[R] Y₁')}
    (h : k' ∘ₗ TensorProduct.map x₁ y₁ = TensorProduct.map x₁ y₁ ∘ₗ k) :
    slot11 k' ∘ₗ TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) =
      TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) ∘ₗ slot11 k :=
  symm_comp_comp_comp (n := TensorProduct.map (TensorProduct.map x₁ y₁) (TensorProduct.map x₂ y₂))
    (by exact TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
    (by rw [LinearMap.rTensor_comp_map, h, LinearMap.map_comp_rTensor])

theorem slot22_natural {k : Module.End R (X₂ ⊗[R] Y₂)} {k' : Module.End R (X₂' ⊗[R] Y₂')}
    (h : k' ∘ₗ TensorProduct.map x₂ y₂ = TensorProduct.map x₂ y₂ ∘ₗ k) :
    slot22 k' ∘ₗ TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) =
      TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) ∘ₗ slot22 k :=
  symm_comp_comp_comp (n := TensorProduct.map (TensorProduct.map x₁ y₁) (TensorProduct.map x₂ y₂))
    (by exact TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
    (by rw [LinearMap.lTensor_comp_map, h, LinearMap.map_comp_lTensor])

theorem slot21_natural {k : Module.End R (X₂ ⊗[R] Y₁)} {k' : Module.End R (X₂' ⊗[R] Y₁')}
    (h : k' ∘ₗ TensorProduct.map x₂ y₁ = TensorProduct.map x₂ y₁ ∘ₗ k) :
    slot21 k' ∘ₗ TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) =
      TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) ∘ₗ slot21 k :=
  symm_comp_comp_comp (n := TensorProduct.map (TensorProduct.map x₂ y₁) (TensorProduct.map x₁ y₂))
    (by exact TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
    (by rw [LinearMap.rTensor_comp_map, h, LinearMap.map_comp_rTensor])

theorem slot12_natural {k : Module.End R (X₁ ⊗[R] Y₂)} {k' : Module.End R (X₁' ⊗[R] Y₂')}
    (h : k' ∘ₗ TensorProduct.map x₁ y₂ = TensorProduct.map x₁ y₂ ∘ₗ k) :
    slot12 k' ∘ₗ TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) =
      TensorProduct.map (TensorProduct.map x₁ x₂) (TensorProduct.map y₁ y₂) ∘ₗ slot12 k :=
  symm_comp_comp_comp (n := TensorProduct.map (TensorProduct.map x₂ y₁) (TensorProduct.map x₁ y₂))
    (by exact TensorProduct.ext_fourfold' fun _ _ _ _ => rfl)
    (by rw [LinearMap.lTensor_comp_map, h, LinearMap.map_comp_lTensor])

end Slots

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {f : Module.Dual ℂ (Module.Dual ℂ 𝔥)} (hf : ∀ i, f (α i) = B (α i) (α i))
  (W W' : HadicWeightRep Λ B α)

/-- An entry in `W` as an entry of the reversed edge in the dual of `W`. -/
def reverseEntry : EntrySpace W →ₗ[ℂ⟦X⟧] EntrySpace (dual W) :=
  TensorProduct.map (pivot hf W).hom LinearMap.id ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- Crossings are natural. -/
theorem crossingOp_natural {X X' Y Y' : HadicWeightRep Λ B α} (g : X ⟶ X') (h : Y ⟶ Y') :
    crossingOp X' Y' ∘ₗ TensorProduct.map h.hom g.hom =
      TensorProduct.map h.hom g.hom ∘ₗ crossingOp X Y :=
  LinearMap.ext fun z => by
    have e := crossInv_natural g h (crossingOp X Y z)
    rw [crossInv_crossingOp] at e
    exact (congrArg (crossingOp X' Y') e).symm.trans (crossingOp_crossInv X' Y' _)

/-- The crossings of an entry of a reversed edge. -/
theorem legCrossing_reverse_left (a b : Bool) :
    legCrossing (dual W) W' (!a) b ∘ₗ TensorProduct.map (reverseEntry hf W) LinearMap.id =
      TensorProduct.map (reverseEntry hf W) LinearMap.id ∘ₗ legCrossing W W' a b := by
  let p : W.M →ₗ[ℂ⟦X⟧] (dual (dual W)).M := (pivot hf W).hom
  let m := TensorProduct.map (TensorProduct.map p (LinearMap.id : Module.End ℂ⟦X⟧ (dual W).M))
    (TensorProduct.map (LinearMap.id : Module.End ℂ⟦X⟧ (dual W').M)
      (LinearMap.id : Module.End ℂ⟦X⟧ W'.M))
  have e : TensorProduct.map (reverseEntry hf W) (LinearMap.id : Module.End ℂ⟦X⟧ (EntrySpace W')) =
      m ∘ₗ TensorProduct.map (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap LinearMap.id := by
    rw [← TensorProduct.map_comp, TensorProduct.map_id]
    rfl
  have key {K L N} (h₁ : K ∘ₗ m = m ∘ₗ L)
      (h₂ : L ∘ₗ TensorProduct.map (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap
          LinearMap.id =
        TensorProduct.map (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M).toLinearMap LinearMap.id ∘ₗ N) :
      K ∘ₗ TensorProduct.map (reverseEntry hf W) LinearMap.id =
        TensorProduct.map (reverseEntry hf W) LinearMap.id ∘ₗ N := by
    rw [e, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]
  cases a <;> cases b
  · rw [Bool.not_false, legCrossing_true_false]
    exact key (slot12_natural (crossingOp_natural (𝟙 W') (pivot hf W))) (slot12_map_left _)
  · exact key (slot11_natural (crossingOp_natural (𝟙 (dual W')) (pivot hf W))) (slot11_map_left _)
  · rw [legCrossing_true_false]
    exact key (slot22_natural (crossingOp_natural (𝟙 W') (𝟙 (dual W)))) (slot22_map_left _)
  · exact key (slot21_natural (crossingOp_natural (𝟙 (dual W')) (𝟙 (dual W)))) (slot21_map_left _)

theorem legCrossing_reverse_right (a b : Bool) :
    legCrossing W (dual W') a (!b) ∘ₗ TensorProduct.map LinearMap.id (reverseEntry hf W') =
      TensorProduct.map LinearMap.id (reverseEntry hf W') ∘ₗ legCrossing W W' a b := by
  let p : W'.M →ₗ[ℂ⟦X⟧] (dual (dual W')).M := (pivot hf W').hom
  let m := TensorProduct.map (TensorProduct.map (LinearMap.id : Module.End ℂ⟦X⟧ (dual W).M)
    (LinearMap.id : Module.End ℂ⟦X⟧ W.M))
      (TensorProduct.map p (LinearMap.id : Module.End ℂ⟦X⟧ (dual W').M))
  have e : TensorProduct.map (LinearMap.id : Module.End ℂ⟦X⟧ (EntrySpace W)) (reverseEntry hf W') =
      m ∘ₗ TensorProduct.map LinearMap.id
        (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M).toLinearMap := by
    rw [← TensorProduct.map_comp, TensorProduct.map_id]
    rfl
  have key {K L N} (h₁ : K ∘ₗ m = m ∘ₗ L)
      (h₂ : L ∘ₗ TensorProduct.map LinearMap.id
          (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M).toLinearMap =
        TensorProduct.map LinearMap.id
          (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M).toLinearMap ∘ₗ N) :
      K ∘ₗ TensorProduct.map LinearMap.id (reverseEntry hf W') =
        TensorProduct.map LinearMap.id (reverseEntry hf W') ∘ₗ N := by
    rw [e, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]
  cases a <;> cases b
  · exact key (slot21_natural (crossingOp_natural (pivot hf W') (𝟙 W))) (slot21_map_right _)
  · exact key (slot22_natural (crossingOp_natural (𝟙 (dual W')) (𝟙 W))) (slot22_map_right _)
  · rw [legCrossing_true_false]
    exact key (slot11_natural (crossingOp_natural (pivot hf W') (𝟙 (dual W)))) (slot11_map_right _)
  · rw [Bool.not_true, legCrossing_true_false]
    exact key (slot12_natural (crossingOp_natural (𝟙 (dual W')) (𝟙 (dual W)))) (slot12_map_right _)

/-- Crossings of different legs commute. -/
theorem commute_legCrossing (a b : Bool) :
    Commute (legCrossing W W' a b) (legCrossing W W' (!a) (!b)) := by
  cases a <;> cases b
  · exact (slot11_slot22_comm _ _).symm
  · rw [Bool.not_false, Bool.not_true, legCrossing_true_false]
    exact slot21_slot12_comm _ _
  · rw [Bool.not_false, Bool.not_true, legCrossing_true_false]
    exact (slot21_slot12_comm _ _).symm
  · exact slot11_slot22_comm _ _

section Graph

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

theorem edgeEnd_flip (e : H) (a : Bool) : Γ.edgeEnd (Γ.flip e) a = Γ.edgeEnd e (!a) := by
  cases a
  · rfl
  · exact Γ.flip_flip e

open scoped Classical in
/-- The crossing of two legs, if the second comes first at a common vertex. -/
def optionalCrossing (e f : H) (W W' : HadicWeightRep Λ B α) (a b : Bool) :
    Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :=
  if Crosses Γ e f a b then legCrossing W W' a b else 1

/-- The product of the optional crossings of two entries, when `a` and `b` are the first legs of
their edges. -/
def crossingProduct (e f : H) (W W' : HadicWeightRep Λ B α) (a b : Bool) :
    Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :=
  optionalCrossing Γ e f W W' (!a) b * optionalCrossing Γ e f W W' a b *
    optionalCrossing Γ e f W W' (!a) (!b) * optionalCrossing Γ e f W W' a (!b)

variable {Γ W W'}

/-- Two half-edges of an edge that are not ordered meet different vertices. -/
theorem vert_ne_of_not_before {e : H} {a : Bool}
    (h : ¬Γ.Before (Γ.edgeEnd e a) (Γ.edgeEnd e (!a)))
    (h' : ¬Γ.Before (Γ.edgeEnd e (!a)) (Γ.edgeEnd e a)) :
    Γ.vert (Γ.edgeEnd e a) ≠ Γ.vert (Γ.edgeEnd e (!a)) := fun hv =>
  (before_or_before Γ (by cases a; exacts [(Γ.flip_ne e).symm, Γ.flip_ne e]) hv).elim h h'

theorem vert_eq_of_crosses {e f : H} {a b : Bool} (h : Crosses Γ e f a b) :
    Γ.vert (Γ.edgeEnd f b) = Γ.vert (Γ.edgeEnd e a) :=
  h.elim (fun h => h.1) fun h => congrArg Γ.vert h.2

theorem optionalCrossing_eq_one {e f : H} {a b : Bool}
    (h : Γ.vert (Γ.edgeEnd f b) ≠ Γ.vert (Γ.edgeEnd e a)) : optionalCrossing Γ e f W W' a b = 1 :=
  if_neg fun hc => h (vert_eq_of_crosses hc)

/-- The sorting braid, for any leg of each edge that does not come after the other leg. -/
theorem reorder_eq_crossingProduct {e f : H} {a b : Bool}
    (ha : ¬Γ.Before (Γ.edgeEnd e (!a)) (Γ.edgeEnd e a))
    (hb : ¬Γ.Before (Γ.edgeEnd f (!b)) (Γ.edgeEnd f b)) :
    Γ.reorder e f W W' = crossingProduct Γ e f W W' a b := by
  have h₀ : Γ.reorder e f W W' = crossingProduct Γ e f W W' (firstSide Γ e) (firstSide Γ f) :=
    reorder_eq W W' _ _ Γ rfl rfl
  have h₁ (b) : crossingProduct Γ e f W W' (firstSide Γ e) b = crossingProduct Γ e f W W' a b := by
    by_cases h : firstSide Γ e = a
    · rw [h]
    have h := Bool.eq_not_of_ne h
    have hv := vert_ne_of_not_before (by simpa [h] using not_before_firstSide Γ e) ha
    have hc (b) : Commute (optionalCrossing Γ e f W W' a b)
        (optionalCrossing Γ e f W W' (!a) b) := by
      by_cases hb : Γ.vert (Γ.edgeEnd f b) = Γ.vert (Γ.edgeEnd e a)
      · rw [optionalCrossing_eq_one (a := !a) (hb ▸ hv)]
        exact .one_right _
      · rw [optionalCrossing_eq_one hb]
        exact .one_left _
    rw [h, crossingProduct, Bool.not_not, (hc b).eq, mul_assoc, (hc !b).eq, ← mul_assoc]
    rfl
  have h₂ (a) : crossingProduct Γ e f W W' a (firstSide Γ f) = crossingProduct Γ e f W W' a b := by
    by_cases h : firstSide Γ f = b
    · rw [h]
    have h := Bool.eq_not_of_ne h
    have hv := vert_ne_of_not_before (by simpa [h] using not_before_firstSide Γ f) hb
    have hc (a a') : Commute (optionalCrossing Γ e f W W' a (!b))
        (optionalCrossing Γ e f W W' a' b) := by
      by_cases h₁ : Γ.vert (Γ.edgeEnd f (!b)) = Γ.vert (Γ.edgeEnd e a)
      swap
      · rw [optionalCrossing_eq_one h₁]
        exact .one_left _
      by_cases h₂ : Γ.vert (Γ.edgeEnd f b) = Γ.vert (Γ.edgeEnd e a')
      swap
      · rw [optionalCrossing_eq_one h₂]
        exact .one_right _
      obtain rfl : a = !a' := Bool.eq_not_of_ne fun h => hv (h₂.trans (h ▸ h₁.symm))
      unfold optionalCrossing
      split_ifs
      exacts [(commute_legCrossing W W' a' b).symm, .one_right _, .one_left _, .one_left _]
    rw [h, crossingProduct, Bool.not_not, mul_assoc,
      (((hc _ _).mul_right (hc _ _)).mul_left ((hc _ _).mul_right (hc _ _))).eq, ← mul_assoc]
    rfl
  rw [h₀, h₁, h₂]

variable (Γ W W')

/-- The sorting braid after the first edge is reversed. -/
theorem reorder_reverse_left (e f : H) :
    Γ.reorder (Γ.flip e) f (dual W) W' ∘ₗ TensorProduct.map (reverseEntry hf W) LinearMap.id =
      TensorProduct.map (reverseEntry hf W) LinearMap.id ∘ₗ Γ.reorder e f W W' := by
  have h (a b) : optionalCrossing Γ (Γ.flip e) f (dual W) W' a b ∘ₗ
        TensorProduct.map (reverseEntry hf W) LinearMap.id =
      TensorProduct.map (reverseEntry hf W) LinearMap.id ∘ₗ
        optionalCrossing Γ e f W W' (!a) b := by
    unfold optionalCrossing Crosses
    rw [edgeEnd_flip]
    split_ifs
    · simpa using legCrossing_reverse_left hf W W' (!a) b
    · rfl
  have ha := not_before_firstSide Γ (Γ.flip e)
  rw [reorder_eq_crossingProduct ha (not_before_firstSide Γ f)]
  rw [edgeEnd_flip, edgeEnd_flip] at ha
  rw [reorder_eq_crossingProduct ha (not_before_firstSide Γ f)]
  exact comp_mul (comp_mul (comp_mul (h _ _) (h _ _)) (h _ _)) (h _ _)

/-- The sorting braid after the second edge is reversed, for two edges. -/
theorem reorder_reverse_right {e f : H} (hne : ∀ a b, Γ.edgeEnd f b ≠ Γ.edgeEnd e a) :
    Γ.reorder e (Γ.flip f) W (dual W') ∘ₗ TensorProduct.map LinearMap.id (reverseEntry hf W') =
      TensorProduct.map LinearMap.id (reverseEntry hf W') ∘ₗ Γ.reorder e f W W' := by
  have h (a b) : optionalCrossing Γ e (Γ.flip f) W (dual W') a b ∘ₗ
        TensorProduct.map LinearMap.id (reverseEntry hf W') =
      TensorProduct.map LinearMap.id (reverseEntry hf W') ∘ₗ
        optionalCrossing Γ e f W W' a (!b) := by
    have hc : Crosses Γ e (Γ.flip f) a b ↔ Crosses Γ e f a (!b) := by
      simp only [Crosses, edgeEnd_flip, hne, and_false, or_false]
    by_cases h : Crosses Γ e f a (!b)
    · rw [optionalCrossing, if_pos (hc.2 h), optionalCrossing, if_pos h]
      simpa using legCrossing_reverse_right hf W W' a (!b)
    · rw [optionalCrossing, if_neg (mt hc.1 h), optionalCrossing, if_neg h]
      rfl
  have hb := not_before_firstSide Γ (Γ.flip f)
  rw [reorder_eq_crossingProduct (not_before_firstSide Γ e) hb]
  rw [edgeEnd_flip, edgeEnd_flip] at hb
  rw [reorder_eq_crossingProduct (not_before_firstSide Γ e) hb]
  exact comp_mul (comp_mul (comp_mul (h _ _) (h _ _)) (h _ _)) (h _ _)

variable {Γ W W'} in
/-- The sorting braid of an edge with itself crosses the targets and one source. -/
theorem reorder_self {e : H} {a : Bool} (ha : ¬Γ.Before (Γ.edgeEnd e (!a)) (Γ.edgeEnd e a)) :
    Γ.reorder e e W W' = optionalCrossing Γ e e W W' (!a) a * legCrossing W W' true true := by
  have hne (b : Bool) : Γ.edgeEnd e (!b) ≠ Γ.edgeEnd e b := by
    cases b
    exacts [Γ.flip_ne e, (Γ.flip_ne e).symm]
  have h₁ : optionalCrossing Γ e e W W' a (!a) = 1 :=
    if_neg fun h => h.elim ha fun h => hne a h.2
  have h₂ : optionalCrossing Γ e e W W' true true = legCrossing W W' true true :=
    if_pos (.inr ⟨rfl, rfl⟩)
  have h₃ : optionalCrossing Γ e e W W' false false = 1 :=
    if_neg fun h => h.elim (fun h => before_ne Γ h rfl) fun h => Bool.false_ne_true h.1
  rw [reorder_eq_crossingProduct ha ha, crossingProduct, h₁, mul_one, mul_assoc]
  congr 1
  cases a
  · rw [h₃, one_mul]; exact h₂
  · rw [h₂]; exact (congrArg _ h₃).trans (mul_one _)

/-- The crossings of the entries of two reversed edges. -/
theorem legCrossing_reverse (a b : Bool) : legCrossing (dual W) (dual W') (!a) (!b) ∘ₗ
      TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') =
    TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') ∘ₗ legCrossing W W' a b := by
  have e : TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') =
      TensorProduct.map (reverseEntry hf W) LinearMap.id ∘ₗ
        TensorProduct.map LinearMap.id (reverseEntry hf W') := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [e, ← LinearMap.comp_assoc, legCrossing_reverse_left, LinearMap.comp_assoc,
    legCrossing_reverse_right, LinearMap.comp_assoc]

/-- The sorting braids of an edge with itself and of the reversed edge with itself differ in the
crossing at the target. -/
theorem exists_reorder_reverse_self (e : H) :
    ∃ C : Module.End ℂ⟦X⟧ (EntrySpace (dual W) ⊗[ℂ⟦X⟧] EntrySpace (dual W')),
      Γ.reorder (Γ.flip e) (Γ.flip e) (dual W) (dual W') =
          C * legCrossing (dual W) (dual W') true true ∧
        (C * legCrossing (dual W) (dual W') false false) ∘ₗ
            TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') =
          TensorProduct.map (reverseEntry hf W) (reverseEntry hf W') ∘ₗ Γ.reorder e e W W' := by
  have ha := not_before_firstSide Γ e
  generalize firstSide Γ e = a at ha
  have ha' : ¬Γ.Before (Γ.edgeEnd (Γ.flip e) (!!a)) (Γ.edgeEnd (Γ.flip e) (!a)) := by
    simpa only [edgeEnd_flip, Bool.not_not] using ha
  refine ⟨_, reorder_self ha', ?_⟩
  rw [reorder_self ha]
  refine comp_mul ?_ (legCrossing_reverse hf W W' true true)
  have hne (b : Bool) : Γ.edgeEnd e (!b) ≠ Γ.edgeEnd e b := by
    cases b
    exacts [Γ.flip_ne e, (Γ.flip_ne e).symm]
  have hc : Crosses Γ (Γ.flip e) (Γ.flip e) (!!a) (!a) ↔ Crosses Γ e e (!a) a := by
    simp only [Crosses, edgeEnd_flip, Bool.not_not, (hne _).symm, and_false]
  by_cases h : Crosses Γ e e (!a) a
  · rw [optionalCrossing, if_pos (hc.2 h), optionalCrossing, if_pos h]
    exact legCrossing_reverse hf W W' (!a) a
  · rw [optionalCrossing, if_neg (mt hc.1 h), optionalCrossing, if_neg h]
    rfl

end Graph

end FurtherNotions
