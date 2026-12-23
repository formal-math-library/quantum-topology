/-
Sums of homogeneous cohomology classes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# Sums of homogeneous classes

The classes of one degree form a subspace.

## Main results

* `StableMappingClass.Moduli.IsPureDegree.add`, `IsPureDegree.smul`, `IsPureDegree.sum`.
-/

open AlgebraicTopology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {x y : ComplexCohomology X}

/-- Zero has every degree. -/
theorem isPureDegree_zero : IsPureDegree k (0 : ComplexCohomology X) := ⟨0, (map_zero _).symm⟩

namespace IsPureDegree

/-- A sum of two classes of one degree. -/
theorem add (hx : IsPureDegree k x) (hy : IsPureDegree k y) : IsPureDegree k (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (map_add _ a b).symm⟩

/-- A multiple of a class. -/
theorem smul (c : ℂ) (hx : IsPureDegree k x) : IsPureDegree k (c • x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨c • a, (map_smul _ c a).symm⟩

/-- The negative of a class. -/
theorem neg (hx : IsPureDegree k x) : IsPureDegree k (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, (map_neg _ a).symm⟩

/-- A difference of two classes of one degree. -/
theorem sub (hx : IsPureDegree k x) (hy : IsPureDegree k y) : IsPureDegree k (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- A sum of classes of one degree. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ComplexCohomology X}
    (h : ∀ i ∈ s, IsPureDegree k (f i)) : IsPureDegree k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsPureDegree k) (fun _ _ => add) isPureDegree_zero h

end IsPureDegree

end StableMappingClass.Moduli
