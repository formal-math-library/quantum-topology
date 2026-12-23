/-
Every graph with stable curves at its vertices gives a fixed map to the toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.Assembly
import Canon.Lemmas.GromovWitten.ToricMaps.StableMap

/-!
# Fixed maps to a toric threefold with given parts

Stable curves at the vertices of the graph of a map give a stable map to the toric threefold, and
the torus fixes it.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.hasClass`: the class of an assembled map is
  that of its graph.
* `GromovWitten.ToricTriangulation.MapGraph.exists_isAssembly`
-/

open Function Set Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps (endPoint)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} {Γ : X.MapGraph V E n}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)}

/-- **The class of an assembled map** is the class of its graph. -/
theorem IsAssembly.hasClass [Fintype V] [Fintype E] {D : NodalCurve n}
    {F : D.carrier → X.ComplexPoints} {i : ∀ v, (C v).carrier → D.carrier}
    {j : E → OnePoint ℂ → D.carrier} (hA : Γ.IsAssembly C D F i j) :
    X.HasClass F Γ.curveClass :=
  have (v : {v // ¬ Γ.IsPoint v}) := (C v).compactSpace
  hasClass_of_parts (fun v : {v // ¬ Γ.IsPoint v} => (hA.curve v v.2).1) (fun k => (hA.cover k).1)
    hA.bijective hA.mdifferentiable.continuous (fun v => hA.apply_curve v v.2) Γ.degree_pos
    hA.apply_cover

/-- An assembled map is not constant on the spheres. -/
theorem IsAssembly.apply_endPoint_ne {D : NodalCurve n} {F : D.carrier → X.ComplexPoints}
    {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
    (hA : Γ.IsAssembly C D F i j) (k : E) :
    F (j k (endPoint false)) ≠ F (j k (endPoint true)) := by
  rw [hA.apply_cover, hA.apply_cover, coverMap_endPoint, coverMap_endPoint]
  exact injective_fixedPoint.ne (Γ.side k).source_ne_target

/-- **Fixed maps with given parts exist**: stable curves at the vertices of a connected graph and
one sphere for every edge are put together to a stable map. -/
theorem exists_isAssembly [Fintype V] [Fintype E] [Nonempty V] (hΓ : Γ.IsConnected)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) {g : ℕ}
    (hg : (∑ v, Γ.genus v) + Fintype.card E + 1 = g + Fintype.card V)
    (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)) :
    ∃ (f : X.StableMap g n Γ.curveClass) (i : ∀ v, (C v).carrier → f.curve.carrier)
      (j : E → OnePoint ℂ → f.curve.carrier), Γ.IsAssembly C f.curve f.toFun i j := by
  obtain ⟨D, i, j, hJ, hc, hD, hs⟩ := CurveGraph.exists_isJoined hΓ hp hg C
  have hA := isAssembly_toMap (Γ := Γ) ⟨C, D, i, j, hJ⟩
  refine ⟨⟨D, _, hc, hD, hA.mdifferentiable, hA.apply_node, hA.hasClass, fun x hx => ?_⟩, i, j, hA⟩
  obtain ⟨v, hv, y, rfl⟩ | ⟨k, z, rfl⟩ := hA.exists_apply_eq x
  · exact hs v hv y
  · have h (w : OnePoint ℂ) := hx (j k w) ((isPreconnected_range
      (hJ.cover k).2.continuous).subset_connectedComponent (mem_range_self z) (mem_range_self w))
    exact absurd ((h _).trans (h _).symm) (hA.apply_endPoint_ne k)

/-- **The torus fixes an assembled stable map.** -/
theorem IsAssembly.toModuli_mem_fixedLocus {g : ℕ} {β : ℤ × ℤ →₀ ℤ} {f : X.StableMap g n β}
    {i : ∀ v, (C v).carrier → f.curve.carrier} {j : E → OnePoint ℂ → f.curve.carrier}
    (hA : Γ.IsAssembly C f.curve f.toFun i j)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    f.toModuli ∈ X.fixedLocus g n β :=
  ToricTriangulation.toModuli_mem_fixedLocus.2 fun s => hA.exists_smul hp s

end GromovWitten.ToricTriangulation.MapGraph
