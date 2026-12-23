import Canon.Lemmas.FurtherTheory.AGS.ModuliStates

/-!
# The order of the marked points

The moduli algebra does not depend on the order in which its labels are given, up to isomorphism.

## Main results

* `FurtherTheory.AGS.isModuliAlgebra_comp_perm`: the order of the marked points does not matter.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

section Order

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Isomorphic objects stay isomorphic when the same objects are multiplied on, in any order. -/
theorem nonempty_foldl_iso {l l' : List C} (h : l.Perm l') :
    ∀ {X Y : C}, Nonempty (X ≅ Y) →
      Nonempty (l.foldl (fun X a => X ⊗ a) X ≅ l'.foldl (fun X a => X ⊗ a) Y) := by
  have hl : ∀ (l : List C) {X Y : C}, Nonempty (X ≅ Y) →
      Nonempty (l.foldl (fun X a => X ⊗ a) X ≅ l.foldl (fun X a => X ⊗ a) Y) := by
    intro l
    induction l with
    | nil => exact id
    | cons a l ih => exact fun ⟨e⟩ => ih ⟨whiskerRightIso e a⟩
  induction h with
  | nil => exact id
  | cons a _ ih => exact fun ⟨e⟩ => ih ⟨whiskerRightIso e a⟩
  | swap a b l =>
    exact fun ⟨e⟩ => hl l ⟨whiskerRightIso (whiskerRightIso e b) a ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (β_ b a) ≪≫ (α_ _ _ _).symm⟩
  | trans _ _ ih ih' =>
    intro X Y e
    obtain ⟨i⟩ := ih e
    obtain ⟨j⟩ := ih' (Nonempty.intro (Iso.refl Y))
    exact ⟨i ≪≫ j⟩

variable (F : CoendAlgebra C) (g : ℕ)

/-- The object `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m` as a product over a list. -/
theorem markedSpace_eq_foldl : ∀ {m : ℕ} (X : Fin m → C),
    markedSpace F g X = (List.ofFn X).foldl (fun X a => X ⊗ a) (GluingPattern.tensorPow F.X g)
  | 0, _ => rfl
  | m + 1, X => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, ← markedSpace_eq_foldl]
    rfl

/-- The objects `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m` for two orders of the labels are isomorphic. -/
theorem nonempty_labelSpace_iso [Preadditive C] {m : ℕ} (K : Fin m → TensorCat.SimpleClass C)
    (σ : Equiv.Perm (Fin m)) : Nonempty (labelSpace F g (K ∘ σ) ≅ labelSpace F g K) := by
  rw [labelSpace, labelSpace, markedSpace_eq_foldl, markedSpace_eq_foldl]
  exact nonempty_foldl_iso (σ.ofFn_comp_perm fun j => (K j).out) ⟨Iso.refl _⟩

end Order

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include h in
/-- **The order of the marked points does not matter** for the moduli algebra. -/
theorem isModuliAlgebra_comp_perm (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    (K : Fin m → TensorCat.SimpleClass C) (σ : Equiv.Perm (Fin m)) {𝔸 : Type*} [Ring 𝔸]
    [Algebra k 𝔸] : IsModuliAlgebra k κ F g (K ∘ σ) 𝔸 ↔ IsModuliAlgebra k κ F g K 𝔸 := by
  obtain ⟨i⟩ := nonempty_labelSpace_iso F g K σ
  let e := (Linear.homCongr k (Iso.refl (𝟙_ C)) i).conjAlgEquiv k
  rw [isModuliAlgebra_iff h F hκ, isModuliAlgebra_iff h F hκ]
  exact ⟨fun ⟨φ⟩ => ⟨e.symm.trans φ⟩, fun ⟨φ⟩ => ⟨e.trans φ⟩⟩

end FurtherTheory.AGS
