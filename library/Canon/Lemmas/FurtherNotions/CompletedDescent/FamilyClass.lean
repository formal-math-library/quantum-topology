/-
Classes of families in convenient vector spaces that bounded linear maps keep.
-/
import Canon.FieldTheory.ConvenientSpace

/-!
# Classes of families

A family of elements of a convenient vector space is bounded when its values under the linear forms
are, and smooth when these are smooth functions of the parameter.  In both cases the values lie in a
fixed space of functions of the parameter, and bounded linear maps keep such families.  Descent for
such families is proved once, for every space of functions with this property.

## Main definitions

* `FamilyClass.IsStable`: spaces of bounded functions whose families bounded linear maps keep.
* `FamilyClass.bounded`: all bounded functions.
-/

universe u v w

namespace FamilyClass

variable {β : Type v}

/-- The space `K` of functions on `β` consists of bounded functions, and bounded linear forms on
convenient vector spaces keep the families whose values under the given forms lie in `K`. -/
def IsStable (K : Submodule ℝ (β → ℝ)) : Prop :=
  (∀ f ∈ K, ∃ C, ∀ t, |f t| ≤ C) ∧
    ∀ (V ι : Type u) [AddCommGroup V] [Module ℝ V] (φ : ι → V → ℝ) (S : Set V),
      IsConvenientOn φ S → ∀ f : V → ℝ,
        (∀ (r : ℝ), ∀ x ∈ S, ∀ y ∈ S, f (r • x + y) = r * f x + f y) →
        (∀ B ⊆ S, IsScalarlyBounded φ B → ∃ C, ∀ x ∈ B, |f x| ≤ C) →
          ∀ x : β → V, (∀ t, x t ∈ S) → (∀ i, (fun t => φ i (x t)) ∈ K) → (fun t => f (x t)) ∈ K

variable (β) in
/-- The bounded functions. -/
def bounded : Submodule ℝ (β → ℝ) where
  carrier := {f | ∃ C, ∀ t, |f t| ≤ C}
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun t => (abs_add_le _ _).trans (add_le_add (ha t) (hb t))⟩
  zero_mem' := ⟨0, fun _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨a, ha⟩
    refine ⟨|c| * a, fun t => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (ha t) (abs_nonneg c)

/-- The values of a family are bounded when they are bounded functions of the parameter. -/
theorem isScalarlyBounded_range_iff {V : Type u} {ι : Type w} {φ : ι → V → ℝ} {x : β → V} :
    IsScalarlyBounded φ (Set.range x) ↔ ∀ i, (fun t => φ i (x t)) ∈ bounded β :=
  forall_congr' fun _ => exists_congr fun _ => Set.forall_mem_range

/-- **Bounded linear maps keep bounded families.** -/
theorem isStable_bounded : IsStable.{u} (bounded β) := by
  refine ⟨fun _ h => h, fun V ι _ _ φ S _ f _ hf x hx hxb => ?_⟩
  obtain ⟨C, hC⟩ := hf _ (Set.range_subset_iff.2 hx) (isScalarlyBounded_range_iff.2 hxb)
  exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩

namespace IsStable

variable {K : Submodule ℝ (β → ℝ)} (hK : IsStable.{u} K)
include hK

/-- The families of the class are bounded. -/
theorem isScalarlyBounded {V : Type w} {ι : Type*} {φ : ι → V → ℝ} {x : β → V}
    (hx : ∀ i, (fun t => φ i (x t)) ∈ K) : IsScalarlyBounded φ (Set.range x) := fun i =>
  (hK.1 _ (hx i)).imp fun _ hC => Set.forall_mem_range.2 hC

/-- **Bounded linear maps keep the families of the class.** -/
theorem map {V ι : Type u} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ} {S : Set V}
    (hS : IsConvenientOn φ S) {W κ : Type*} {ψ : κ → W → ℝ} {f : V → W}
    (hf : ∀ k (r : ℝ), ∀ x ∈ S, ∀ y ∈ S, ψ k (f (r • x + y)) = r * ψ k (f x) + ψ k (f y))
    (hfb : IsScalarlyBoundedMap φ ψ S f) {x : β → V} (hx : ∀ t, x t ∈ S)
    (hxK : ∀ i, (fun t => φ i (x t)) ∈ K) (k : κ) : (fun t => ψ k (f (x t))) ∈ K :=
  hK.2 V ι φ S hS (fun x => ψ k (f x)) (hf k)
    (fun B hB hBb => (hfb B hB hBb k).imp fun _ hC y hy => hC _ ⟨y, hy, rfl⟩) x hx hxK

end IsStable

end FamilyClass
