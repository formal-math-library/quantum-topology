import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.Mirror
import Canon.Lemmas.StringNet.SpaceRebase
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.StringNet.Basic

/-!
# Morphisms into products of simple objects in a fusion category

In a fusion category over an algebraically closed field the dimension of the space of morphisms
from the unit object to a product of simple objects does not change when the factors are rotated,
and its sum over all tuples of simple objects is the dimension for a power of an object that
contains every simple object once. No pivotal structure is used.

## Main results

* `FurtherTheory.finrank_unit_hom_listObj_append_comm`: rotation of the factors.
* `FurtherTheory.nonempty_signed_out_iso`: a signed simple object read with another sign.
* `FurtherTheory.finrank_hom_tensorPower_eq_sum`: the power of the sum of the simple objects.
* `FurtherTheory.sum_finrank_hom_word_succ`: the recursion for these sums.
-/

universe w v u t

namespace FurtherTheory

open CategoryTheory MonoidalCategory Autonomous TensorCat Module
open CategoryTheory.Semisimple (tensorLeftHomLinearEquiv tensorRightHomLinearEquiv)
open scoped Classical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

omit [IsAlgClosed k] [IsFusion k C] in
/-- Isomorphic factors give morphism spaces of the same dimension. -/
theorem finrank_hom_listObj_congr {ι : Type t} {f g : ι → C} (P : C) (L : List ι)
    (h : ∀ i ∈ L, Nonempty (f i ≅ g i)) :
    finrank k (P ⟶ listObj f L) = finrank k (P ⟶ listObj g L) := by
  have e : Nonempty (listObj f L ≅ listObj g L) := by
    induction L with
    | nil => exact ⟨Iso.refl _⟩
    | cons a L ih =>
      obtain ⟨e₁⟩ := h a List.mem_cons_self
      obtain ⟨e₂⟩ := ih fun i hi => h i (List.mem_cons_of_mem a hi)
      exact ⟨e₁ ⊗ᵢ e₂⟩
  obtain ⟨e⟩ := e
  exact (Linear.homCongr k (Iso.refl P) e).finrank_eq

omit [IsAlgClosed k] in
/-- In a fusion category a simple first factor may be moved to the end without changing the
dimension of the space of morphisms from the unit object. -/
theorem finrank_unit_hom_tensor_simple_comm (X W : C) [Simple X] :
    finrank k (𝟙_ C ⟶ X ⊗ W) = finrank k (𝟙_ C ⟶ W ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual k X
  obtain ⟨Z, ⟨q⟩⟩ := IsMultitensor.exists_rightDual k X
  have := IsMultitensor.simple_of_exactPairing k X Z
  have := IsMultitensor.simple_of_exactPairing_right k Y X
  obtain ⟨e⟩ := IsMultifusion.nonempty_iso_of_exactPairing k X Z Y
  rw [← (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) X Z W).finrank_eq,
    ← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) Y X W).finrank_eq]
  exact (Linear.homCongr k (ρ_ Z ≪≫ e ≪≫ (λ_ Y).symm) (Iso.refl W)).finrank_eq

omit [IsAlgClosed k] in
/-- **Rotation of the factors.** The dimension of the space of morphisms from the unit object to
a product of simple objects is the same for a list and for each of its rotations. -/
theorem finrank_unit_hom_listObj_append_comm {ι : Type t} (f : ι → C) (hf : ∀ i, Simple (f i)) :
    ∀ L₁ L₂ : List ι, finrank k (𝟙_ C ⟶ listObj f (L₁ ++ L₂)) =
      finrank k (𝟙_ C ⟶ listObj f (L₂ ++ L₁))
  | [], L₂ => by rw [List.nil_append, List.append_nil]
  | a :: L₁, L₂ => by
    have := hf a
    have h : finrank k (𝟙_ C ⟶ listObj f (a :: (L₁ ++ L₂))) =
        finrank k (𝟙_ C ⟶ listObj f ((L₁ ++ L₂) ++ [a])) :=
      (finrank_unit_hom_tensor_simple_comm k (f a) (listObj f (L₁ ++ L₂))).trans
        (Linear.homCongr k (Iso.refl (𝟙_ C))
          ((appIso f (L₁ ++ L₂) [a]) ≪≫ whiskerLeftIso _ (ρ_ (f a)))).finrank_eq.symm
    rw [List.cons_append, h, List.append_assoc,
      finrank_unit_hom_listObj_append_comm f hf L₁ (L₂ ++ [a]), List.append_assoc]
    rfl

omit [IsAlgClosed k] in
/-- Around a face the dimension does not depend on the side from which the face is read. -/
theorem finrank_unit_hom_listObj_walk {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (f : D → C) (hf : ∀ d, Simple (f d)) {d d' : D}
    (h : M.face d = M.face d') :
    finrank k (𝟙_ C ⟶ listObj f (StringNet.walk M d)) =
      finrank k (𝟙_ C ⟶ listObj f (StringNet.walk M d')) := by
  rw [StringNet.walk_eq_append h, StringNet.walk_eq_append' h]
  exact finrank_unit_hom_listObj_append_comm k f hf _ _

section Signed

variable [RightRigidCategory C]

omit [IsAlgClosed k] in
include k in
/-- A signed simple object is simple. -/
theorem simple_signed_out (b : Bool) (a : SimpleClass C) :
    Simple (StringNet.signed b a.out) := by
  cases b
  · exact IsMultitensor.simple_of_exactPairing k a.out (a.outᘁ : C)
  · exact SimpleClass.simple_out a

omit [IsAlgClosed k] in
/-- A simple object with one sign is the representative, with another sign, of its class or of
the dual class, as the signs agree or differ. -/
theorem nonempty_signed_out_iso (b b' : Bool) (a : SimpleClass C) :
    Nonempty (StringNet.signed b a.out ≅
      StringNet.signed b' (if b = b' then a else SimpleClass.dual k a).out) := by
  cases b <;> cases b'
  · exact ⟨Iso.refl _⟩
  · obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
    have q : ExactPairing a.out (a.outᘁ : C) := inferInstance
    exact ⟨rightDualIso q p⟩
  · obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.dual k a)
    rw [SimpleClass.dual_dual] at p
    have q : ExactPairing (SimpleClass.dual k a).out ((SimpleClass.dual k a).outᘁ : C) :=
      inferInstance
    exact ⟨rightDualIso p q⟩
  · exact ⟨Iso.refl _⟩

end Signed

section Sums

variable [Fintype (SimpleClass C)]

/-- The second factor of a product may be decomposed into simple objects. -/
theorem finrank_hom_tensor_eq_sum (P X W : C) :
    finrank k (P ⟶ X ⊗ W) =
      ∑ i : SimpleClass C, finrank k (P ⟶ X ⊗ i.out) * finrank k (i.out ⟶ W) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_rightDual k X
  have h : ∀ W, finrank k (P ⟶ X ⊗ W) = finrank k (Y ⊗ P ⟶ W) := fun W =>
    (tensorLeftHomLinearEquiv (k := k) P X Y W).finrank_eq.symm
  rw [h, finrank_hom_eq_sum_simpleClass k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C))]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- The first factor of a product may be decomposed into simple objects. -/
theorem finrank_hom_tensor_eq_sum_left (P U W : C) :
    finrank k (P ⟶ U ⊗ W) =
      ∑ m : SimpleClass C, finrank k (P ⟶ m.out ⊗ W) * finrank k (m.out ⟶ U) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual k W
  have h : ∀ U, finrank k (P ⟶ U ⊗ W) = finrank k (P ⊗ Y ⟶ U) := fun U =>
    (tensorRightHomLinearEquiv (k := k) P Y W U).finrank_eq.symm
  rw [h, finrank_hom_eq_sum_simpleClass k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C))]
  exact Finset.sum_congr rfl fun m _ => by rw [h]

omit [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)] in
/-- The product of the objects of a tuple with one more entry in front. -/
theorem finrank_hom_word_cons (P : C) {n : ℕ} (f : Fin (n + 1) → C) :
    finrank k (P ⟶ listObj f (List.finRange (n + 1))) =
      finrank k (P ⟶ f 0 ⊗ listObj (fun j => f j.succ) (List.finRange n)) := by
  rw [List.finRange_succ, listObj, StringNet.listObj_map]

/-- **Recursion.** The sum over the tuples of length `n + 1` of the dimensions of morphisms from
`P` to their products, by those for the tuples of length `n`. -/
theorem sum_finrank_hom_word_succ (P : C) (n : ℕ) :
    ∑ x : Fin (n + 1) → SimpleClass C,
        finrank k (P ⟶ listObj (fun i => (x i).out) (List.finRange (n + 1))) =
      ∑ i : SimpleClass C, (∑ m : SimpleClass C, finrank k (P ⟶ m.out ⊗ i.out)) *
        ∑ y : Fin n → SimpleClass C,
          finrank k (i.out ⟶ listObj (fun j => (y j).out) (List.finRange n)) := by
  rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (m : SimpleClass C) (y : Fin n → SimpleClass C),
      finrank k (P ⟶ listObj (fun i => ((Fin.consEquiv fun _ => SimpleClass C) (m, y) i).out)
        (List.finRange (n + 1))) =
      ∑ i : SimpleClass C, finrank k (P ⟶ m.out ⊗ i.out) *
        finrank k (i.out ⟶ listObj (fun j => (y j).out) (List.finRange n)) := fun m y => by
    rw [finrank_hom_word_cons, ← finrank_hom_tensor_eq_sum]
    rfl
  simp only [h]
  calc _ = ∑ m : SimpleClass C, ∑ i : SimpleClass C, finrank k (P ⟶ m.out ⊗ i.out) *
        ∑ y : Fin n → SimpleClass C,
          finrank k (i.out ⟶ listObj (fun j => (y j).out) (List.finRange n)) :=
        Finset.sum_congr rfl fun m _ => by simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

/-- **Powers of the sum of the simple objects.** For an object `U` with every simple object once,
the morphisms from `P` to `U ⊗ ⋯ ⊗ U` are the morphisms to the products of all tuples. -/
theorem finrank_hom_tensorPower_eq_sum {U : C}
    (hU : ∀ m : SimpleClass C, finrank k (m.out ⟶ U) = 1) :
    ∀ (n : ℕ) (P : C), finrank k (P ⟶ listObj (fun _ : Fin n => U) (List.finRange n)) =
      ∑ x : Fin n → SimpleClass C,
        finrank k (P ⟶ listObj (fun i => (x i).out) (List.finRange n))
  | 0, P => by rw [Fintype.sum_unique]; rfl
  | n + 1, P => by
    rw [finrank_hom_word_cons, finrank_hom_tensor_eq_sum_left, sum_finrank_hom_word_succ]
    simp only [hU, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [finrank_hom_tensor_eq_sum]
    simp only [finrank_hom_tensorPower_eq_sum hU n]

omit [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)] in
/-- A power of an object along any list of the length `n`. -/
theorem finrank_hom_listObj_const {ι : Type t} (P U : C) (L : List ι) {n : ℕ}
    (hn : L.length = n) :
    finrank k (P ⟶ listObj (fun _ : ι => U) L) =
      finrank k (P ⟶ listObj (fun _ : Fin n => U) (List.finRange n)) := by
  subst hn
  conv_lhs => rw [← List.map_get_finRange L, StringNet.listObj_map]

/-- Some object contains every simple object exactly once. -/
theorem exists_finrank_hom_out_eq_one :
    ∃ U : C, ∀ m : SimpleClass C, finrank k (m.out ⟶ U) = 1 := by
  let := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine ⟨⨁ fun a : SimpleClass C => a.out, fun m => ?_⟩
  let e : (m.out ⟶ ⨁ fun a : SimpleClass C => a.out) ≃ₗ[k]
      ∀ a : SimpleClass C, m.out ⟶ a.out :=
    { toFun := fun f a => f ≫ Limits.biproduct.π _ a
      map_add' := fun f g => funext fun a => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => funext fun a => Linear.smul_comp _ _ _ _ _ _
      invFun := fun g => Limits.biproduct.lift g
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [SimpleClass.finrank_hom_out k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C))]

variable [RightRigidCategory C]

omit [IsAlgClosed k] in
/-- A sum over the labellings of a set that is listed once, with signs, is the sum over tuples. -/
theorem sum_finrank_hom_signed {ι α : Type t} [Fintype α] (P : C) (L : List ι)
    (e : Fin L.length ≃ α) (b : Fin L.length → Bool) (f : (α → SimpleClass C) → ι → C)
    (hf : ∀ x j, Nonempty (f x (L.get j) ≅ StringNet.signed (b j) (x (e j)).out)) :
    ∑ x : α → SimpleClass C, finrank k (P ⟶ listObj (f x) L) =
      ∑ y : Fin L.length → SimpleClass C,
        finrank k (P ⟶ listObj (fun i => (y i).out) (List.finRange L.length)) := by
  let T : (α → SimpleClass C) → Fin L.length → SimpleClass C := fun x j =>
    if b j = true then x (e j) else SimpleClass.dual k (x (e j))
  have hT : Function.Bijective T := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun y a =>
      if b (e.symm a) = true then y (e.symm a) else SimpleClass.dual k (y (e.symm a)),
      fun x => funext fun a => ?_, fun y => funext fun j => ?_⟩
    · cases hb : b (e.symm a) <;> simp [T, hb, SimpleClass.dual_dual]
    · cases hb : b j <;> simp [T, hb, SimpleClass.dual_dual]
  refine Fintype.sum_bijective T hT _ _ fun x => ?_
  conv_lhs => rw [← List.map_get_finRange L, StringNet.listObj_map]
  refine finrank_hom_listObj_congr k P _ fun j _ => ?_
  obtain ⟨e₁⟩ := hf x j
  obtain ⟨e₂⟩ := nonempty_signed_out_iso k (b j) true (x (e j))
  exact ⟨e₁ ≪≫ e₂⟩

end Sums

end FurtherTheory
