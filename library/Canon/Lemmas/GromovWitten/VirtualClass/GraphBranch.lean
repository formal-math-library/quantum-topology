/-
The branch points of a stable map that is glued along a graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.VertexBranch

/-!
# The branch points of a map glued along a graph

The branch points of a stable map that is glued along a graph come from its vertices.

## Main results

* `GromovWitten.IsGraphGlued.branchPoints_eq`
-/

open StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped OnePoint

noncomputable section

namespace GromovWitten

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {f : StableMap g 0 d}
  {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i} {R : ℝ}
  {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
  {j : ∀ v, (P v).curve.carrier → f.curve.carrier}

open scoped Classical in
/-- **The branch points of a map glued along a graph** are those of the polar maps at the vertices
over `0` and the inverses of those at the vertices over `∞`, without the poles. -/
theorem IsGraphGlued.branchPoints_eq (h : IsGraphGlued Γ f P R D j) (hR : 1 < R)
    (hD : ∀ v, (P v).IsRoots R (D v)) {B : Fin a ⊕ Fin b → Multiset ℂ}
    (hB : ∀ v, (branchPoints (P v).curve (P v).toFun).filter (· ≠ ∞) =
      (B v).map ((↑) : ℂ → OnePoint ℂ)) :
    branchPoints f.curve f.toFun = (∑ v, B (.inl v)).map ((↑) : ℂ → OnePoint ℂ) +
      (∑ v, B (.inr v)).map fun b : ℂ => sphereInv b := by
  rw [IsGlued.branchPoints_eq hR (PolarMap.isRoots_sum _ fun v => hD (.inl v))
    (PolarMap.isRoots_sum _ fun v => hD (.inr v)) h,
    PolarMap.filter_branchPoints_sum _ _ _ fun v => hB (.inl v),
    PolarMap.filter_branchPoints_sum _ _ _ fun v => hB (.inr v), Multiset.map_map]
  rfl

end GromovWitten
