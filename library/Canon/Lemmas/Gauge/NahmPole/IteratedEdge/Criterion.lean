/-
Ellipticity in the iterated-edge calculus, checked in some charts.
-/
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ChartLift
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Elliptic

/-!
# A criterion for ellipticity in the iterated-edge calculus

The operator `y L` of some fields is elliptic in the iterated-edge calculus of a link, with a zero
order term of class `C^k` up to the faces, when `y A` and `y Φ` are of this class there.  As changes
of charts lift to the blow-ups, this need only be known in one chart around each boundary point.

## Main results

* `ComparisonTheorems.IteratedEdge.isEllipticIteratedEdge_of_extension`: the criterion in all charts.
* `ComparisonTheorems.IteratedEdge.isEllipticIteratedEdge_of_cover`: the criterion in some charts.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {k : ℕ∞ω}
  {o : Manifold.Orientation (𝓡∂ 4) W} {K : Set W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}

/-- **The criterion in all charts.**  If `y A` and `y Φ` extend to functions of class `C^k` on every
oriented chart that misses the link, and on the blow-up of every one that straightens it, `y L` is
elliptic in the iterated-edge calculus, with a zero order term of class `C^k`. -/
theorem isEllipticIteratedEdge_of_extension (hk : k ≤ ∞)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hK : IsClosed K)
    (hKc : ∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧
      (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧ IsStraightAlong φ K)
    (hoff : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → Disjoint φ.source K →
      HasExtension F φ i k id (domain φ))
    (hon : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → IsStraightAlong φ K →
      HasExtension F φ i k knotBlowDown (knotBlowUp φ)) :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) k := by
  refine ⟨hK, hKc, exists_sectionOperator_scaled o g F, fun φ hφ i hi => ⟨fun hdis =>
    (hoff φ hφ i hi hdis).exists_uniformlyDegenerate hk hlie hφ hi, fun _ hstr => ?_⟩⟩
  obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := (hon φ hφ i hi hstr).exists_edgeCoefficients (g := g)
    hk hlie hφ hi KnotElliptic.contDiff_knotBlowDown (fun p hp => hp.2.2.2)
    KnotElliptic.knotBlowUp_subset_closure
  refine ⟨L, ⟨hφ.1, a, b, ha, hb.continuousOn, hb', fun u p hp hy _ => (hL u p hp hy).2, hbij⟩,
    ⟨b, hb, fun v p hp hy => by simpa using (hL (fun _ => v) p hp hy).2⟩, fun u z hz hy _ => ?_⟩
  have hz0 : Fin.tail z ≠ 0 := fun h => hy.ne' (congrFun h 2)
  obtain ⟨hm, e⟩ := mem_knotBlowUp_of_ne_zero (ψ := φ) (R := 1) (x := z 0) hz0 hy.le zero_le_one
    (by rwa [one_smul, Fin.cons_self_tail])
  rw [one_smul, Fin.cons_self_tail] at e
  simpa only [e] using (hL u _ hm (by rwa [e])).1

/-- **The criterion in some charts.**  It is enough that each boundary point lies in an oriented
chart in which the link is the axis and on whose blow-up `y A` and `y Φ` extend. -/
theorem isEllipticIteratedEdge_of_cover (hk : k ≤ ∞)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hK : IsClosed K)
    (hKb : K ⊆ (𝓡∂ 4).boundary W)
    (h : ∀ x ∈ (𝓡∂ 4).boundary W, ∃ ψ, IsOrientedChart o ψ ∧ x ∈ ψ.source ∧ IsStraightAlong ψ K ∧
      ∃ j : P.ι, ψ.source ⊆ P.baseSet j ∧ HasExtension F ψ j k knotBlowDown (knotBlowUp ψ)) :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) k := by
  have hbd : ∀ {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}, IsOrientedChart o φ →
      ∀ {z}, z ∈ domain φ → z 3 = 0 → param φ z ∈ (𝓡∂ 4).boundary W := fun hφ z hz h0 => by
    simp [← ModelWithCorners.compl_interior, param_mem_interior_iff hφ.1 hz, h0]
  refine isEllipticIteratedEdge_of_extension hk hlie hK (fun x hx => ?_)
    (fun φ hφ i hi hdis => hasExtension_of_local hφ.1 hk hi contDiff_id (mapsTo_id _)
      domain_subset_closure fun z hz h0 => ?_)
    fun φ hφ i hi hstr => hasExtension_of_local hφ.1 hk hi KnotElliptic.contDiff_knotBlowDown
      (fun p hp => hp.2.2.2) KnotElliptic.knotBlowUp_subset_closure fun p hp h0 => ?_
  · obtain ⟨ψ, hψ, hx, hs, j, hj, -⟩ := h x (hKb hx)
    exact ⟨ψ, hψ, hx, ⟨j, hj⟩, hs⟩
  · obtain ⟨ψ, hψ, hx, hs, j, hj, hext⟩ := h _ (hbd hφ hz h0)
    obtain ⟨τ, U, hU, hpU, hτ, hmap⟩ := exists_lift_of_tail_ne_zero hφ.1 hψ.1 contDiff_id
      (mapsTo_id _) hz hx fun h' => disjoint_left.1 hdis (param_mem_source hz)
        ((KnotElliptic.mem_iff_tail_eq_zero hs hx).2 h')
    exact ⟨U, hU, hpU, hext.change hk hφ.1 hψ.1 hi hj contDiff_id
      ((mapsTo_id _).mono_left inter_subset_right) (hτ.mono inter_subset_left) hmap⟩
  · obtain ⟨ψ, hψ, hx, hs, j, hj, hext⟩ := h _ (hbd hφ hp.2.2.2 h0)
    obtain ⟨τ, U, hU, hpU, hτ, hmap⟩ := exists_blowUpLift hφ.1 hψ.1 (fun z hz hzψ => by
      rw [← KnotElliptic.mem_iff_tail_eq_zero hs hzψ, KnotElliptic.mem_iff_tail_eq_zero hstr
        (param_mem_source hz), coords_param hz]) hp hx
    exact ⟨U, hU, hpU, hext.change hk hφ.1 hψ.1 hi hj KnotElliptic.contDiff_knotBlowDown
      (fun q hq => hq.2.2.2.2) (hτ.mono inter_subset_left) hmap⟩

end ComparisonTheorems.IteratedEdge

end
