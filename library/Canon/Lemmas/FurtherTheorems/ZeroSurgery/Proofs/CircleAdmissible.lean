/-
Heegaard diagrams are admissible for the classes with a value on the generating map to the circle.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CircleClasses

/-!
# Admissibility for the classes with a value on the generating map to the circle

Let every map of a three-manifold to the circle be a power of `θ`, up to homotopy.  The value of a
`Spin^c` structure on a periodic domain is a multiple of its value on `θ`.  So if the latter is not
zero, no periodic domain but zero has the value zero, and every Heegaard diagram is admissible.

## Main results

* `FurtherTheorems.ZeroSurgery.IsCircleGenerator.isAdmissibleFor_hat`
-/

open scoped Manifold ContDiff Real
open HeegaardFloer FloerAnalysis

namespace FurtherTheorems.ZeroSurgery

/-- **Every Heegaard diagram is admissible** for the `Spin^c` structures whose value on the
generating map to the circle is not zero. -/
theorem IsCircleGenerator.isAdmissibleFor_hat {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {θ : M → ℂ} (hθ : IsCircleGenerator θ)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ} (hk : HasCircleValue o θ s k) (h0 : k ≠ 0)
    (D : AnalyticDiagram o) : D.IsAdmissibleFor Flavour.hat s := by
  refine ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ φ hφ ⟨y, hy, hy0⟩ hc => ?_⟩
  have h := D.isDiagram.isPointed
  have := h.isHeegaardSplitting.connectedSpace
  obtain ⟨-, -, -, -, η, -, -, -, hη, hη1, hd, -⟩ := id hc
  let η' : C(M, Circle) :=
    ⟨fun x => ⟨η x, mem_sphere_zero_iff_norm.2 (hη1 x)⟩, hη.continuous.subtype_mk _⟩
  obtain ⟨m, v, hv⟩ := hθ.exists_zpow η'
  obtain ⟨l, hl, hml⟩ := exists_hasCircleValue_zpow o hθ.contMDiff hθ.norm_eq_one hη hη1 hv s
  obtain rfl := hk.unique D hθ.contMDiff.continuous hθ.norm_eq_one hl
  obtain rfl :=
    (mul_eq_zero.1 (SpinAdmissible.hasChernPairing_unique h (hml hd) hc)).resolve_right h0
  have hexp : ∀ x, η' x = Circle.exp (2 * π * (v x / (2 * π))) := fun x => Circle.ext <| by
    rw [hv, zpow_zero, one_mul, mul_div_cancel₀ _ (by positivity)]
  have hcont : Continuous fun x => v x / (2 * π) := v.continuous.div_const _
  obtain ⟨n, hn⟩ := Orientation.exists_eq_add_of_isDual h
    (Orientation.isDual_of_surface_lifts o h η' (φ := 0) hcont.continuousOn hcont.continuousOn
      (fun x _ => hexp x) (fun x _ => hexp x) fun x _ => by simp) hd
  exact absurd ((hn y hy).trans ((hn _ (h.basepoint_mem 0)).symm.trans (hφ.2.1 _ rfl))) hy0

end FurtherTheorems.ZeroSurgery
