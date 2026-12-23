/-
The product of the entries of an unordered tuple of points of the circle.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Basic
import Canon.Lemmas.Topology.CircleClass

/-!
# Unordered tuples of points of the circle

The product of the entries maps the symmetric product of the circle to the circle.  A tuple of loops
is sent to the pointwise product of the loops, so that the winding numbers add up.

## Main results

* `Published2.SymmetricProduct.entryProd d`: the product of the entries.
* `Published2.SymmetricProduct.fundamentalGroupEquiv_map_entryProd`: its value on tuples of loops.
-/

namespace Published2.SymmetricProduct

/-- The product of the entries, on ordered tuples. -/
theorem prod_ofVector_ofFn {d : ℕ} (x : Fin d → Circle) :
    (Sym.ofVector (List.Vector.ofFn x)).1.prod =
      (∏ i, ContinuousMap.eval i : C(Fin d → Circle, Circle)) x := by
  change ((List.Vector.ofFn x).toList : Multiset Circle).prod = _
  rw [Multiset.prod_coe, List.Vector.toList_ofFn, List.prod_ofFn, ContinuousMap.prod_apply]
  rfl

/-- The product of the entries of an unordered tuple of points of the circle. -/
noncomputable def entryProd (d : ℕ) : C(SymmetricProductSpace Circle d, Circle) :=
  ⟨fun s => (show Sym Circle d from s).1.prod, continuous_coinduced_dom.2 (by
    convert (∏ i, ContinuousMap.eval i : C(Fin d → Circle, Circle)).continuous using 1
    exact funext prod_ofVector_ofFn)⟩

/-- The class of a product of maps to the circle is the sum of their classes. -/
theorem fundamentalGroupEquiv_map_prod {N ι : Type*} [TopologicalSpace N] {x₀ : N} (s : Finset ι)
    (f : ι → C(N, Circle)) (γ : FundamentalGroup N x₀) :
    Circle.fundamentalGroupEquiv ((∏ i ∈ s, f i) x₀) (FundamentalGroup.map (∏ i ∈ s, f i) x₀ γ) =
      ∏ i ∈ s, Circle.fundamentalGroupEquiv (f i x₀) (FundamentalGroup.map (f i) x₀ γ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := Circle.fundamentalGroupEquiv_map_mul 1 1 x₀ γ
    simp only [Finset.prod_empty]
    rw [mul_one] at h
    exact left_eq_mul.1 h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.fundamentalGroupEquiv_map_mul, ih]

/-- The product of the entries of a tuple of loops has the sum of their winding numbers. -/
theorem fundamentalGroupEquiv_map_entryProd {d : ℕ} (x : Fin d → Circle)
    (g : ∀ i, FundamentalGroup Circle (x i)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (entryProd d) _
      (FundamentalGroup.map SymmetricProductSpace.mk x (Path.Homotopic.pi g))) =
        ∏ i, Circle.fundamentalGroupEquiv (x i) (g i) := by
  have key : ∀ F : C(Fin d → Circle, Circle), F = ∏ i, ContinuousMap.eval i →
      Circle.fundamentalGroupEquiv (F x) (FundamentalGroup.map F x (Path.Homotopic.pi g)) =
        ∏ i, Circle.fundamentalGroupEquiv (x i) (g i) := by
    rintro _ rfl
    refine (fundamentalGroupEquiv_map_prod Finset.univ (fun i => ContinuousMap.eval i)
      (x₀ := x) (Path.Homotopic.pi g)).trans (Finset.prod_congr rfl fun i _ => ?_)
    exact congrArg (Circle.fundamentalGroupEquiv (x i)) (Path.Homotopic.proj_pi i g)
  refine Eq.trans ?_ (key ((entryProd d).comp SymmetricProductSpace.mk)
    (ContinuousMap.ext prod_ofVector_ofFn))
  exact congrArg (Circle.fundamentalGroupEquiv _) (FundamentalGroup.map_comp_apply (entryProd d)
    SymmetricProductSpace.mk x (Path.Homotopic.pi g)).symm

end Published2.SymmetricProduct
