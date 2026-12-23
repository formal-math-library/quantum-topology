/-
The operations of a prefactorization algebra made of elements of one module.
-/
import Canon.FieldTheory.WeissDescent

/-!
# Operations on the elements of a prefactorization algebra

In a prefactorization algebra made of elements of one module the elements of an open and a degree
form a submodule, the differential keeps the elements, is linear on them and squares to zero, and
products of elements on disjoint opens are elements.

* `PrefactorizationAlgebra.IsAlgebraOfElements.add_mem`, `.smul_mem`.
* `PrefactorizationAlgebra.IsAlgebraOfElements.d_mem`, `.d_add`, `.d_smul`, `.d_d`, `.mul_mem`.
-/

open TopologicalSpace

namespace PrefactorizationAlgebra.IsAlgebraOfElements

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  (hF : F.IsAlgebraOfElements e S one mul d) {U W : Opens X} {p q : ℤ} {x y : V}

include hF

/-- Sums of elements are elements. -/
theorem add_mem (hx : x ∈ S U p) (hy : y ∈ S U p) : x + y ∈ S U p := by
  rw [← hF.range_eq] at hx hy ⊢
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, map_add _ a b⟩

/-- Multiples of elements are elements. -/
theorem smul_mem (r : R) (hx : x ∈ S U p) : r • x ∈ S U p := by
  rw [← hF.range_eq] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨r • a, map_smul _ r a⟩

/-- The differential raises the degree by one. -/
theorem d_mem (hx : x ∈ S U p) : d x ∈ S U (p + 1) := by
  rw [← hF.range_eq] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, hF.map_d U p a⟩

/-- The differential is additive. -/
theorem d_add (hx : x ∈ S U p) (hy : y ∈ S U p) : d (x + y) = d x + d y := by
  rw [← hF.range_eq] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_add, ← hF.map_d, ← hF.map_d, ← hF.map_d, map_add, map_add]

/-- The differential commutes with scalars. -/
theorem d_smul (r : R) (hx : x ∈ S U p) : d (r • x) = r • d x := by
  rw [← hF.range_eq] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [← map_smul, ← hF.map_d, ← hF.map_d, map_smul, map_smul]

/-- The differential squares to zero. -/
theorem d_d (hx : x ∈ S U p) : d (d x) = 0 := by
  rw [← hF.range_eq] at hx
  obtain ⟨a, rfl⟩ := hx
  have h := congrArg (fun f => f.hom a) ((F.obj U).d_comp_d p (p + 1) (p + 1 + 1))
  rw [← hF.map_d, ← hF.map_d]
  exact (congrArg (e U _) h).trans (map_zero _)

/-- The product of elements on disjoint opens is an element on their union. -/
theorem mul_mem (h : Disjoint U W) (hx : x ∈ S U p) (hy : y ∈ S W q) :
    mul x y ∈ S (U ⊔ W) (p + q) := by
  rw [← hF.range_eq] at hx hy ⊢
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, hF.map_mul le_sup_left le_sup_right h rfl a b⟩

end PrefactorizationAlgebra.IsAlgebraOfElements
