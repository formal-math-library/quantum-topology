/-
Local cocycles on an open set that tell all loops in it apart.
-/
import Canon.Lemmas.Covering.RetractionHomotopy
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CocyclesOn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Loops in an open set

On an open set of a three-manifold there is a local cocycle whose values tell the classes of loops
apart.

## Main result

* `FurtherProofs.FloerNaturality.exists_injective_cocycle`.
-/

noncomputable section

open Set FloerAnalysis TopologicalSpace

namespace FurtherProofs.FloerNaturality

/-- Some local cocycle on an open set has different values on different classes of loops. -/
theorem exists_injective_cocycle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {O : Set M} (hO : IsOpen O) {w : M} (hw : w ∈ O) :
    ∃ (H : Type) (_ : Group H) (θ : M → M → H) (hθ : IsCocycleOn θ O),
      Function.Injective (IsLocalCocycle.holonomy hθ ⟨w, hw⟩) := by
  classical
  have : LocallyPathConnectedSpace O := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) (⟨O, hO⟩ : Opens M)
  have hs : SemilocallySimplyConnected O := ChartedSpace.semilocallySimplyConnected
    (EuclideanSpace ℝ (Fin 3)) (⟨O, hO⟩ : Opens M)
  obtain ⟨φ, hφ, hu⟩ := Path.Homotopic.exists_universal_cocycle (fun x : O => by
    obtain ⟨N, hN, hNs⟩ := hs x
    exact ⟨N, hN, fun a l hl => hNs l (Path.refl a) (fun t => hl (mem_range_self t))
      fun _ => hl ⟨0, l.source⟩⟩) ⟨w, hw⟩
  -- the cocycle as a function on the manifold
  let θ : M → M → FundamentalGroup O ⟨w, hw⟩ := fun x y =>
    if h : x ∈ O ∧ y ∈ O then φ ⟨x, h.1⟩ ⟨y, h.2⟩ else 1
  have hθφ : ∀ x y : O, θ x y = φ x y := fun x y =>
    dif_pos (⟨x.2, y.2⟩ : (x : M) ∈ O ∧ (y : M) ∈ O)
  have hθ : IsLocalCocycle fun x y : O => θ x y := by simpa only [hθφ] using hφ
  refine ⟨FundamentalGroup O ⟨w, hw⟩, inferInstance, θ, hθ, fun A B hAB => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨b, rfl⟩ := Quotient.exists_rep B
  obtain ⟨g, g0, hg, -⟩ := hu a
  obtain ⟨h, h0, hh, huniq⟩ := hu b
  refine Quotient.sound (huniq a g g0 hg ?_)
  have e₁ := hθ.holonomy_eq a g (by simpa only [hθφ] using hg)
  have e₂ := hθ.holonomy_eq b h (by simpa only [hθφ] using hh)
  rw [g0, mul_one] at e₁
  rw [h0, mul_one] at e₂
  exact inv_injective (e₁.symm.trans (hAB.trans e₂))

end FurtherProofs.FloerNaturality

end
