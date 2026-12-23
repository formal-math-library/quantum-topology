/-
The holonomy representation of a flat connection is given by its transport along all loops.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.Transport
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# The holonomy of continuous loops

The holonomy representation of a connection is given by the holonomy of the smooth loops.  For a
flat connection it is given by the transport of all the loops: every class contains a smooth loop,
and the transport depends on the class only.

## Main result

* `Gauge.IsUnitTransport.coe_fromPath_eq_inv`
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **The holonomy of continuous loops.**  The holonomy representation of a flat connection of a
compact group of unitary matrices has on the class of a loop the inverse of the transport of the
loop as its value. -/
theorem IsUnitTransport.coe_fromPath_eq_inv (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) {A : Connection I M G} (hA : A.IsFlat)
    {τ : PathTransport M G.units} (hτ : IsUnitTransport A (τ.map G.units.subtype)) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* G} (hρ : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : Matrix (Fin n) (Fin n) ℂ) =
      (τ.toFun γ)⁻¹.1.1 := by
  obtain ⟨δ, hδ, hδγ⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := I)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have hex : ∀ z : M, ∃ (U : Set M) (h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ),
      IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h := fun z => by
    obtain ⟨U, h, hU, hz, hh⟩ := exists_isUnitPrimitiveOn_units hG hc A hA z
    exact ⟨U, _, hU, hz, hh⟩
  rw [← hδγ, hτ.coe_eq_of_hasHolonomy hex hρ δ hδ,
    ← τ.map_homotopic (Path.Homotopic.Quotient.exact hδγ)]
  rfl

end Gauge

end
