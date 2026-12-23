/-
Gauge invariant functions of the fields at a Nahm pole, up to the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.CoefficientClass
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.FurtherNotions.NahmPole.GaugeEquivalence

/-!
# Gauge invariant functions up to the boundary

The norm of the one-form `Φ` in a direction does not change under gauge transformations.  So when
`y L`, the linearisation times `y`, has coefficients of class `C^k` up to `y = 0` in some chart and
some gauge, the square of `y |Φ|` is of class `C^k` there, in every chart and every gauge.

## Main results

* `KapustinWitten.exists_contDiffWithinAt_sq_norm_higgsIn`
-/

open Set Filter ComparisonTheorems.IteratedEdge
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F' : Fields P}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι} {k : ℕ∞ω}

/-- The norm of the one-form in a direction is gauge invariant. -/
theorem norm_sum_higgsIn_of_isGaugeEquivalent (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (h : FurtherNotions.NahmPole.IsGaugeEquivalent F F') (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hi : φ.source ⊆ P.baseSet i) {z : Coord} (hz : z ∈ domain φ) (hy : 0 < z 3) (v : Fin 4 → ℝ) :
    ‖∑ μ, v μ • F'.higgsIn φ i z μ‖ = ‖∑ μ, v μ • F.higgsIn φ i z μ‖ := by
  obtain ⟨h, hF, -⟩ := h
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hy
  have hx : (⟨param φ z, hm⟩ : interiorOpens W) ∈ (interiorBundle P).baseSet i :=
    hi (param_mem_source hz)
  have he : ∑ μ, v μ • F'.higgsIn φ i z μ = Ring.inverse (h.toFun i i ⟨param φ z, hm⟩) *
      (∑ μ, v μ • F.higgsIn φ i z μ) * h.toFun i i ⟨param φ z, hm⟩ := by
    simp only [Fields.higgsIn, component, dif_pos hm, (hF i _ hx).2, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  rw [he, UnitaryApprox.frobenius_norm_mul_unitary _
    (hG.mem_unitaryGroup _ (h.mem i i _ ⟨⟨hx, hx⟩, mem_univ _⟩)),
    UnitaryApprox.frobenius_norm_unitary_mul
      (hG.mem_unitaryGroup _ (h.inverse_mem i i _ ⟨⟨hx, hx⟩, mem_univ _⟩))]

/-- **Gauge invariant functions are as regular as the coefficients in any chart and any gauge.**
When the fields `F'` are gauge equivalent to `F = (A, Φ)` and `y L` at `F'` is elliptic uniformly
degenerate with coefficients of class `C^k` up to `y = 0` in a chart `ψ`, then in every chart `φ`
and every constant direction `v` the square of `y |Φ(v)|` is of class `C^k` up to `y = 0` at the
points of `ψ`. -/
theorem exists_contDiffWithinAt_sq_norm_higgsIn (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hk : k ≤ ∞) (h : FurtherNotions.NahmPole.IsGaugeEquivalent F F') (hψ : IsOrientedChart o ψ)
    (hj : ψ.source ⊆ P.baseSet j) {L : (Coord → fieldValues G) → Coord → equationValues G}
    (hL : IsEllipticUniformlyDegenerateOn ψ L k)
    (hLF : ∀ u : Coord → fieldValues G, ∀ z ∈ domain ψ, 0 < z 3 → DifferentiableAt ℝ u z →
      (L u z : Target (Matrix n n ℂ)) = scaledLinearization g F' ψ j u z)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hi : φ.source ⊆ P.baseSet i) {p : W}
    (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) (v : Fin 4 → ℝ) :
    ∃ w : Coord → ℝ, ContDiffWithinAt ℝ k w (domain φ) (coords φ p) ∧
      ∀ᶠ z in 𝓝[domain φ ∩ {z | 0 < z 3}] (coords φ p),
        w z = (z 3 * ‖∑ μ, v μ • F.higgsIn φ i z μ‖) ^ 2 := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  obtain ⟨A, Φ, -, hΦ, he⟩ : HasExtension F' φ i k id (domain φ ∩ param φ ⁻¹' ψ.source) :=
    HasExtension.change (R := domain ψ) (γ := id) hk hφ hψ.1 hi hj contDiff_id
      (fun _ hz => hz.1) (contDiffOn_coords_param hφ hψ.1)
      (fun _ hz => ⟨hz.2, coords_mem_domain hz.2, rfl⟩)
      (hasExtension_of_isEllipticUniformlyDegenerateOn hk (fun X hX hc =>
        Gauge.eq_zero_of_commute_lieAlgebra hG (hspan X hX) fun Y hY =>
          sub_eq_zero.1 (hc Y (Submodule.subset_span hY))) hψ hL hLF)
  have hn : domain φ ∩ param φ ⁻¹' ψ.source ∈ 𝓝[domain φ] (coords φ p) :=
    inter_mem self_mem_nhdsWithin (((contMDiffOn_param hφ).continuousOn _
      (coords_mem_domain hp)).preimage_mem_nhdsWithin
        (ψ.open_source.mem_nhds ((param_coords hp).symm ▸ hp')))
  have hs : ContDiffOn ℝ k (fun z => ∑ μ, v μ • Φ z μ) (domain φ ∩ param φ ⁻¹' ψ.source) :=
    ContDiffOn.sum fun μ _ => (contDiffOn_pi.1 hΦ μ).const_smul (v μ)
  refine ⟨fun z => ‖∑ μ, v μ • Φ z μ‖ ^ 2, ?_, ?_⟩
  · let _ := Gauge.frobeniusInner n
    exact (hs.norm_sq ℝ _ (mem_of_mem_nhdsWithin (coords_mem_domain hp) hn)).mono_of_mem_nhdsWithin
      hn
  · filter_upwards [nhdsWithin_mono _ inter_subset_left hn, self_mem_nhdsWithin] with z hz hz'
    have h1 : Φ z = z 3 • F'.higgsIn φ i z := (he z hz hz'.2).2
    rw [← norm_sum_higgsIn_of_isGaugeEquivalent hG h hφ hi hz.1 hz'.2, h1]
    simp only [Pi.smul_apply, smul_comm _ (z 3), ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg (le_of_lt hz'.2)]

end KapustinWitten
