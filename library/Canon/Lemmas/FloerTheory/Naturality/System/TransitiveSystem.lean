/-
The Floer module of a based manifold as the limit of a transitive system.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# The Floer module and its canonical isomorphisms

When any two vertices have exactly one composite of edges between them, these composites are the
canonical isomorphisms of a transitive system of modules.  The module of the based manifold is then
isomorphic to the group of every vertex, by the projection, and it is the direct limit of the
system too.

## Main results

* `FloerTheory.NaturalitySystem.bijective_floerModule_apply`: the projections are isomorphisms.
* `FloerTheory.NaturalitySystem.existsUnique_floerModule_lift`: the universal property of the direct
  limit.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- Where composites do not depend on the path, the Floer module of the based manifold is the group
of every vertex. -/
theorem bijective_floerModule_apply
    (h : ∀ n n' : FloerVertex X f s, ∃! m, IsMoveComposite n n' m) (n : FloerVertex X f s) :
    Function.Bijective fun x : floerModule f s => x.1 n := by
  choose c hc hu using h
  refine ⟨fun x y hxy => Subtype.ext (funext fun n' => ?_), fun v =>
    ⟨⟨fun n' => c n n' v, fun a b m hm => ?_⟩, ?_⟩⟩
  · rw [← x.2 n n' _ (hc n n'), ← y.2 n n' _ (hc n n')]
    exact congrArg _ hxy
  · exact LinearEquiv.congr_fun (hu n b _ ((hc n a).trans hm)) v
  · exact LinearEquiv.congr_fun (hu n n _ (.refl n)).symm v

/-- Where composites do not depend on the path, the Floer module of the based manifold is the direct
limit of the groups of the vertices: linear maps out of these that agree along the composites come
from exactly one linear map out of it. -/
theorem existsUnique_floerModule_lift [Nonempty (FloerVertex X f s)]
    (h : ∀ n n' : FloerVertex X f s, ∃! m, IsMoveComposite n n' m)
    {M : Type*} [AddCommGroup M] [Module (ZMod 2)[X] M]
    (g : ∀ n : FloerVertex X f s, n.floerGroup →ₗ[(ZMod 2)[X]] M)
    (hg : ∀ n n' m, IsMoveComposite n n' m → ∀ v, g n' (m v) = g n v) :
    ∃! G : floerModule f s →ₗ[(ZMod 2)[X]] M, ∀ x n, G x = g n (x.1 n) := by
  obtain ⟨n₀⟩ := ‹Nonempty (FloerVertex X f s)›
  refine ⟨(g n₀).comp ((LinearMap.proj n₀).comp (floerModule f s).subtype), fun x n => ?_,
    fun G hG => LinearMap.ext fun x => hG x n₀⟩
  obtain ⟨m, hm, -⟩ := h n₀ n
  exact ((hg n₀ n m hm (x.1 n₀)).symm.trans (congrArg (g n) (x.2 n₀ n m hm)) :)

end FloerTheory.NaturalitySystem
