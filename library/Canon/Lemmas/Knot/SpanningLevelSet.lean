/-
The cut of a spanning surface by a plane transverse to it and to its edge.
-/
import Canon.Lemmas.Knot.LevelArc
import Canon.Lemmas.Knot.LevelCircle
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.TransverseLevelChart

/-!
# The regular levels of a spanning surface

Let `F` be a spanning surface with edge `C` (`Knot.IsSpanning C F`) and let the plane `x₀ = c`
be transverse to `F` and to `C` (`Knot.IsRegularLevel C F c`).  The cut `F ∩ {x₀ = c}` is then a
compact curve in the plane: finitely many arcs between points of the edge and closed curves
without double points.

The arcs and the closed curves are orbits: the cut is locally a piece of an orbit of the flow of
a vector field tangent to `F` and to the planes
(`Knot.IsSpanning.exists_flow_isLocallyOrbit_level`), so its components are orbit segments
between points of the edge and periodic orbits (`Flow.IsLocallyOrbit.exists_arc`,
`Flow.IsLocallyOrbit.exists_period`).

## Main statements

* `Knot.IsSpanning.finite_connectedComponents_level`: the cut has finitely many connected
  components.
* `Knot.IsSpanning.exists_ne_mem_connectedComponentIn_level`: the component of the cut through a
  point of the edge contains a second point of the edge.
* `Knot.IsSpanning.exists_circle_of_isRegularLevel`: a component of the cut that does not meet
  the edge is the image of an injective continuous map of the circle.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

variable {C F : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A regular level of a spanning surface has finitely many components.**  If the plane
`x₀ = c` is transverse to the spanning surface `F` and to its edge `C`, the cut `F ∩ {x₀ = c}`
has, as a subspace, finitely many connected components. -/
theorem IsSpanning.finite_connectedComponents_level (hF : IsSpanning C F) {c : ℝ}
    (hreg : IsRegularLevel C F c) :
    Finite (ConnectedComponents ↥(F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) :=
  finite_connectedComponents_level_of_transverse
    (hF.isCompact.inter_right
      (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const))
    (fun p hp _ => hF.interior p hp) (fun p hp _ => hF.edge p hp)
    (fun p hp hpc => hreg.1 p hp.1 hpc) hreg.2

/-- **The arc of a regular level through a point of the edge.**  If the plane `x₀ = c` is
transverse to the spanning surface `F` and to its edge `C`, the component of the cut
`F ∩ {x₀ = c}` through a point of the edge on the plane contains a second point of the edge. -/
theorem IsSpanning.exists_ne_mem_connectedComponentIn_level (hF : IsSpanning C F) {c : ℝ}
    (hreg : IsRegularLevel C F c) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C) (hqc : q 0 = c) :
    ∃ q' ∈ C, q' ≠ q ∧
      q' ∈ connectedComponentIn (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c}) q := by
  obtain ⟨V, ϕ, -, -, -, -, hloc⟩ := hF.exists_flow_isLocallyOrbit_level hreg
  obtain ⟨σ, -, T, hT, hTB, hinj, -, himg⟩ := hloc.exists_arc (q := q) ⟨hq, hqc⟩
  refine ⟨ϕ (σ * T) q, hTB.1, fun h => ?_, ?_⟩
  · have h0 : ϕ (σ * T) q = ϕ (σ * 0) q := by
      rw [h, mul_zero, ϕ.map_zero_apply]
    have := hinj ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩ h0
    linarith
  · rw [← himg]
    exact ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩

/-- **The closed curves of a regular level.**  If the plane `x₀ = c` is transverse to the
spanning surface `F` and to its edge `C`, a component of the cut `F ∩ {x₀ = c}` that does not
meet the edge is a closed curve without double points: the image of an injective continuous map
of the circle to the plane. -/
theorem IsSpanning.exists_circle_of_isRegularLevel (hF : IsSpanning C F) {c : ℝ}
    (hreg : IsRegularLevel C F c) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ F) (hqc : q 0 = c)
    (hqC : Disjoint (connectedComponentIn (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c}) q) C) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      levelPoint c '' range γ =
        connectedComponentIn (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c}) q := by
  obtain ⟨V, ϕ, hV0, -, -, hϕd, hloc⟩ := hF.exists_flow_isLocallyOrbit_level hreg
  obtain ⟨T, hT, hTq, hper, hrange⟩ := hloc.exists_period (q := q) ⟨hq, hqc⟩
    (hqC.mono_right inter_subset_left)
  -- the orbit stays in the plane
  have hlev : ∀ t, ϕ t q 0 = c := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => ϕ s q 0) 0 s := by
      intro s
      have h1 : HasDerivAt (fun s => ϕ s q 0) (V (ϕ s q) 0) s :=
        (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hϕd s q)
      rwa [hV0] at h1
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hconst, ϕ.map_zero_apply, hqc]
  obtain ⟨γ, hγc, hγi, hγr⟩ := exists_circle_of_periodic (c := c) (T := T)
    (g := fun t => ϕ t q) (ϕ.continuous continuous_id continuous_const) hT
    (fun t => by rw [ϕ.map_add, hTq]) hper hlev
  exact ⟨γ, hγc, hγi, hγr.trans hrange⟩

end Knot
