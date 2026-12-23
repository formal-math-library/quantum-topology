/-
The classes of the solutions on an odd covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Uniqueness

/-!
# The classes of the solutions

If no representation of the group of a knot lies on the graph of an odd function, then the equation
given by this function on an odd covering of the closed manifold of the knot has at most two
solutions up to twisted gauge transformations.

## Main results

* `FurtherProofs.PropertyP.IsCoordinates.contMDiff_rect`: the layer of loops is smooth.
* `FurtherProofs.PropertyP.IsLayerSolution.exists_isGaugeEquivalent`: two of three solutions are
  equivalent.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}

/-- The layer of loops is smooth. -/
theorem IsCoordinates.contMDiff_rect (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ fun z => π (φ z) :=
    (contMDiff_layerPoint T).congr fun z => hco.map_rect z.1 z.2
  intro z
  refine ((hπ (φ z)).localInverse_contMDiffAt.comp z (h1 z)).congr_of_eventuallyEq ?_
  filter_upwards [φ.continuous.continuousAt.eventually (hπ (φ z)).localInverse_eventuallyEq_left]
    with y hy
  exact hy.symm

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {C : Set (ℝ × ℝ)} {k : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℕ →₀ ℝ}

/-- **At most two classes.**  If no representation of the group of the knot lies on the graph of the
odd function, two of any three solutions are equivalent. -/
theorem IsLayerSolution.exists_isGaugeEquivalent [ConnectedSpace N] {A : Fin 3 → Form N}
    (hA : ∀ i, IsLayerSolution e q φ C k c (A i)) (hp : IsQuotientCoveringMap π G)
    (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hC : IsCompact C) (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) {κ : ℝ × ℝ → ℝ}
    (hκ : Continuous κ) (hκ1 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, κ (r, s) = 1)
    (hk : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      k (0, !₂[r, s]) * layerJacobian e φ (0, !₂[r, s]) = κ (r, s))
    (H : ¬ ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α)))) :
    ∃ i j, i ≠ j ∧ IsGaugeEquivalent e.toFun q (A i) (A j) := by
  choose z hz hm using fun i => (hA i).layerHolonomy_eq hp hco hq ht hs hC hC' hκ hκ1 hk H
  have hflat := fun i => (hA i).isFlat hco ht hs hC' (hz i) (hm i)
  have h2 : ∀ i, ∃ b : Bool, layerHolonomy e φ (A i) (0, !₂[0, -(1 / 2)]) =
      ((bif b then 1 else -1 : unitary ℍ[ℝ]) : ℍ[ℝ]) := fun i => by
    rcases hz i with h3 | h3
    · exact ⟨true, (hm i 0).trans h3⟩
    · exact ⟨false, ((hm i 0).trans h3).trans (by simp [Unitary.coe_neg])⟩
  choose b hb using h2
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
  refine ⟨i, j, hij, isGaugeEquivalent_of_isFlat hco hp hT hq ht (hA i).isConnection
    (hA j).isConnection (hflat i) (hflat j) hs ?_ (hb i) (hbij ▸ hb j)⟩
  cases b i
  · exact Subgroup.mem_center_iff.2 fun x => by simp
  · exact one_mem _

end FurtherProofs.PropertyP

end
