/-
The pairing with the first Chern class as a function of the lift of a periodic domain.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedFamilies

/-!
# The pairing of a lift

The map to the circle dual to a periodic domain is, on the surface, the class of the coefficients of
the domain on the upper circles, and minus that of those on the lower circles.  So the Chern
function at these classes is the pairing.

## Main results

* `FurtherProofs.FloerNaturality.IsChernFunction.eq_of_lift`: the pairing of a lift.
-/

open scoped Manifold ContDiff
open Set Manifold3 FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {ι : X → M} {κ κ' : Type*}
  [Fintype κ] [Fintype κ'] {F : CutFamily X κ} {G : CutFamily X κ'}

omit [TopologicalSpace M] in
/-- A map with coefficients on a family of cuts has their class. -/
theorem hasSurfaceClass_of_hasCoefficient {θ : M → ℂ} {v : κ → ℤ}
    (h : SpinAdmissible.HasCoefficient ι F θ v) : HasSurfaceClass ι θ (comboClass F v) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x => (hg x).trans ?_⟩
  show _ = ((AddCircle.toCircle ((g x : AddCircle (1 : ℝ)) + (F.combo v x :
    AddCircle (1 : ℝ))) : Circle) : ℂ)
  rw [← AddCircle.coe_add, AddCircle.toCircle_apply_mk, div_one]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}
  {χ : C(X, AddCircle (1 : ℝ)) →+ ℝ}

/-- **The pairing of a lift** in terms of its coefficients on either family. -/
theorem IsChernFunction.eq_of_lift (hχ : IsChernFunction ι o s χ) (hι : Continuous ι)
    {H₁ H₂ : Set M} (hS : range ι = H₁ ∩ H₂) {d : ℕ} {α β : Fin d → Circle → M}
    (hA : ∀ x, ι x ∈ circleSet α ↔ x ∈ F.union) (hB : ∀ x, ι x ∈ circleSet β ↔ x ∈ G.union)
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c) {φ : M → ℤ}
    {k : ℤ} (hk : HasChernPairing o H₁ H₂ α β φ s k) {b : Set X} {v : κ → ℤ} {u : κ' → ℤ}
    {L : C(X, ℝ)} (hL : IsPeriodicLift F G b v u L)
    (hv : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) :
    (k : ℝ) = -χ (comboClass F v) ∧ (k : ℝ) = χ (comboClass G u) := by
  have h := fun {θ : M → ℂ} (h1 : Continuous θ) (h2 : ∀ x, ‖θ x‖ = 1) h3 =>
    SpinAdmissible.hasCoefficient_of_isDual hι (fun x => hS ▸ mem_range_self x) hA hB hX h1 h2 h3
      hL hv
  exact ⟨(hχ.eq hk (u := comboClass F (-v)) fun θ h1 h2 h3 =>
    hasSurfaceClass_of_hasCoefficient (h h1 h2 h3).1).trans (by simp),
    hχ.eq hk fun θ h1 h2 h3 => hasSurfaceClass_of_hasCoefficient (h h1 h2 h3).2⟩

end FurtherProofs.FloerNaturality
