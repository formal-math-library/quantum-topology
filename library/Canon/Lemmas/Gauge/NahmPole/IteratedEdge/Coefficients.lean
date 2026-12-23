/-
Regularity up to the boundary of the coefficients of the linearisation.
-/
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic

/-!
# The zero order coefficient of the linearisation

The zero order coefficient of `y L` is made of `y A`, `y Φ` and terms smooth up to `y = 0`.  So it
is of class `C^k` on a space over the domain of a chart when `y A` and `y Φ` are.

## Main definition

* `ComparisonTheorems.IteratedEdge.HasExtension`: `y A` and `y Φ` extend to functions of class `C^k`.

## Main result

* `ComparisonTheorems.IteratedEdge.HasExtension.exists_edgeCoefficients`: that regularity.
-/

open Set KapustinWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {i : P.ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {β : E → Coord}

/-- On a space `S` over the domain of the chart `φ`, the components of `y A` and `y Φ` in the chart
and the trivialisation `i` extend to functions of class `C^k`. -/
def HasExtension (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (k : ℕ∞ω) (β : E → Coord) (S : Set E) : Prop :=
  ∃ A Φ : E → Fin 4 → 𝔸, ContDiffOn ℝ k A S ∧ ContDiffOn ℝ k Φ S ∧ ∀ p ∈ S, 0 < β p 3 →
    A p = β p 3 • F.connectionIn φ i (β p) ∧ Φ p = β p 3 • F.higgsIn φ i (β p)

/-- **The coefficients of `y L`** over a space mapped to the domain of a chart, on which `y A` and
`y Φ` extend to functions of class `C^k`: those of the derivatives are smooth and that of order zero
is of class `C^k`. -/
theorem HasExtension.exists_edgeCoefficients {k : ℕ∞ω} (hk : k ≤ ∞)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i) (hβ : ContDiff ℝ ∞ β)
    (hβS : MapsTo β S (domain φ)) (hcl : S ⊆ closure (S ∩ {p | 0 < β p 3}))
    (h : HasExtension F φ i k β S) :
    ∃ (L : (Coord → fieldValues G) → Coord → equationValues G)
      (a : Fin 4 → E → fieldValues G →L[ℝ] equationValues G)
      (b : E → fieldValues G →L[ℝ] equationValues G),
      (∀ μ, ContDiffOn ℝ ∞ (a μ) S) ∧ ContDiffOn ℝ k b S ∧
      ContDiffOn ℝ ∞ b (S ∩ {p | 0 < β p 3}) ∧
      (∀ u : Coord → fieldValues G, ∀ p ∈ S, 0 < β p 3 →
        (L u (β p) : Target 𝔸) = scaledLinearization g F φ i u (β p) ∧
        L u (β p) = ∑ μ, a μ p (β p 3 • fderiv ℝ u (β p) (Pi.single μ 1)) + b p (u (β p))) ∧
      ∀ p ∈ S, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective fun v => ∑ μ, ξ μ • a μ p v := by
  obtain ⟨A, Φ, hA, hΦ, h⟩ := h
  obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := KapustinWitten.exists_edgeCoefficients (g := g)
    (F := F) hlie hφ hi hβ hβS hA.continuousOn hΦ.continuousOn h
  refine ⟨L, a, b, ha, contDiffOn_equationValues fun v => ?_, hb', hL, hbij⟩
  have hk' : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Coord → V},
      ContDiffOn ℝ ∞ f (domain φ) → ContDiffOn ℝ k (fun p => f (β p)) S := fun hf =>
    (hf.comp hβ.contDiffOn hβS).of_le hk
  have hs : ContDiffOn ℝ k (fun p => jetLinearization (gram g φ (β p))
      (β p 3 • divCoeff (gram g φ) (domain φ) (β p)) (A p) (Φ p) ((v.1.1, 0), (v.1.2, 0))) S :=
    contDiffOn_jetLinearization (hk' (contDiffOn_sqrt_det g hφ))
      (fun μ ν => hk' (contDiffOn_gram_inv g hφ μ ν))
      (fun ν => hk' ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.mul (contDiffOn_divCoeff g hφ ν)))
      (contDiffOn_pi.1 hA) (contDiffOn_pi.1 hΦ) _
  refine hs.congr (EqOn.of_subset_closure (s := S ∩ {p | 0 < β p 3}) (fun p hp => ?_)
    (continuous_subtype_val.comp_continuousOn (hb.clm_apply continuousOn_const)) hs.continuousOn
    inter_subset_left hcl)
  obtain ⟨h1, h2⟩ := hL (fun _ => v) p hp.1 hp.2
  have key := smul_linearization (gram g φ (β p)) (divCoeff (gram g φ) (domain φ) (β p))
    (F.connectionIn φ i (β p)) (F.higgsIn φ i (β p)) (β p 3) v.1 0
  have h0 : ∀ ξ : Fin 4 → ℝ, linearisationSymbol (𝔸 := 𝔸) (gram g φ (β p)) ξ 0 = 0 := fun ξ => by
    simpa using linearisationSymbol_smul (𝔸 := 𝔸) (gram g φ (β p)) ξ (0 : ℝ) 0
  rw [(h p hp.1 hp.2).1, (h p hp.1 hp.2).2, ← show L (fun _ => v) (β p) = b p v by simpa using h2,
    h1, scaledLinearization, if_pos (show 0 < β p 3 from hp.2)]
  simpa [linearization, h0] using key

end ComparisonTheorems.IteratedEdge

end
