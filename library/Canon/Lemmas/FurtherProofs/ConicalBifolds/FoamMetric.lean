/-
The Riemannian bifold of a foam exists.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamExists
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ProductMetric

/-!
# Riemannian bifolds of foams exist

The bifold of a foam has a metric which is a given product at the ends and flat at the tetrahedral
points.

## Main results

* `FoamBifolds.exists_isIsometryAt`: metrics which are flat at given points.
* `FoamBifolds.exists_isTetrahedralAt`
-/

open scoped ContDiff Topology Manifold Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FoamBifolds

/-- **A metric may be made flat** at finitely many points where a bifold is a cone. -/
theorem exists_isIsometryAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [LindelofSpace M] [T3Space M] {S : Set M} {A : BifoldAtlas 4 I M S}
    (g : BifoldMetric A) {P : Set M} (hP : P.Finite)
    {Q : OpenPartialHomeomorph SpaceTime M → Prop}
    (hψ : ∀ p ∈ P, ∃ ψ, ψ 0 = p ∧ IsCone A ψ ∧ Q ψ) {C : Set M} (hC : IsClosed C)
    (hPC : Disjoint P C) :
    ∃ k : BifoldMetric A, (∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ C → k.gram i x = g.gram i x) ∧
      ∀ p ∈ P, ∃ ψ : OpenPartialHomeomorph SpaceTime M, ψ 0 = p ∧
        TetrahedralCone.metric.IsIsometryAt k ψ 0 ∧ Q ψ := by
  induction P, hP using Set.Finite.induction_on generalizing g C with
  | empty => exact ⟨g, fun _ _ _ _ => rfl, fun _ h => h.elim⟩
  | @insert p P hp hP ih =>
    rw [disjoint_insert_left] at hPC
    obtain ⟨ψ, rfl, ⟨h1, hi⟩, hQ⟩ := hψ p (.inl rfl)
    obtain ⟨k, hk, hkT⟩ := exists_metric_isIsometryAt g TetrahedralCone.metric
      (hi.symm (ψ.eventually_left_inverse h1)) (hC.isOpen_compl.mem_nhds hPC.1)
    obtain ⟨N, hN, hNc, hNP⟩ := exists_mem_nhds_isClosed_subset
      (hP.isClosed.isOpen_compl.mem_nhds hp)
    obtain ⟨m, hm, hmT⟩ := ih k (fun q hq => hψ q (.inr hq)) (hC.union hNc)
      (disjoint_union_right.2 ⟨hPC.2, (disjoint_left.2 fun q hq h => hNP h hq)⟩)
    refine ⟨m, fun i x hx hxC => (hm i x hx (.inl hxC)).trans (hk i x hx (not_not.2 hxC)), ?_⟩
    rintro q (rfl | hq)
    swap
    · exact hmT q hq
    refine ⟨ψ, rfl, ?_, hQ⟩
    have h2 := hkT.symm (ψ.eventually_right_inverse' h1)
    rw [ψ.left_inv h1] at h2
    obtain ⟨i, j, θ, x, hx, hxp, hθx, hθ, hc⟩ := h2
    refine ⟨i, j, θ, x, hx, hxp, hθx, hθ, ?_⟩
    have h3 : A.chart j (θ x) = ψ 0 := hc.self_of_nhds.1.trans (congrArg ψ hxp)
    filter_upwards [hc, hθ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain j).mem_nhds hθx),
      hθ.contMDiffAt.continuousAt.eventually ((BifoldAtlas.continuousAt_chart hθx).eventually
        (h3.symm ▸ hN))] with y h4 h5 h6
    exact ⟨h4.1, by rw [hm j _ h5 (.inr h6), h4.2]⟩

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}
  {A₀ : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K₀ r₀)}
  {A₁ : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K₁ r₁)}

/-- A product end depends only on the metric over its times. -/
private theorem nonempty_productEnd_of_eq {S : Set CylinderSpace} {S₀ : Set ThreeSphere}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S}
    {B : BifoldAtlas 3 (𝓡 3) ThreeSphere S₀} {g k : BifoldMetric A} {m : BifoldMetric B} {J : Set ℝ}
    (h : ∀ i, ∀ x ∈ A.domain i, (A.chart i x).1 ∈ J → k.gram i x = g.gram i x) :
    Nonempty (ProductEnd g m J) → Nonempty (ProductEnd k m J)
  | ⟨e⟩ => ⟨{ e with
      gram_index := fun i t ht x hx => by
        have h1 : timeCons t x ∈ A.domain (e.index i) := by
          rw [e.domain_index]
          exact ⟨ht, (show spacePart (timeCons t x) = x from PiLp.ext fun _ => rfl) ▸ hx⟩
        rw [h _ _ h1 ((e.chart_index i t ht x hx).symm ▸ ht), e.gram_index i t ht x hx] }⟩

/-- **The Riemannian bifold of a foam exists**, with given products at the ends. -/
theorem exists_isTetrahedralAt (hρ : IsBallPath F r₀ r₁ ρ)
    (hc : ∃ ε > 0, ∀ t, (t < ε → ρ t = r₀) ∧ (1 - ε < t → ρ t = r₁))
    (h₀ : ∀ p ∈ sharpSet K₀ r₀, A₀.IsConicalAt p) (h₁ : ∀ p ∈ sharpSet K₁ r₁, A₁.IsConicalAt p)
    (hp₀ : IsPositiveAtlas A₀) (hp₁ : IsPositiveAtlas A₁) (hc₀ : ∀ i, Convex ℝ (A₀.domain i))
    (hc₁ : ∀ i, Convex ℝ (A₁.domain i)) (g₀ : BifoldMetric A₀) (g₁ : BifoldMetric A₁) :
    ∃ (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ))
      (g : BifoldMetric A), A.IsOriented ∧ (∀ i, Convex ℝ (A.domain i)) ∧
        Nonempty (ProductEnd g g₀ (Iio 0)) ∧ Nonempty (ProductEnd g g₁ (Ioi 1)) ∧
          (∀ p ∈ foamSharpSet F ρ, A.IsConicalAt p) ∧
            ∀ q ∈ F.tetrahedralPoints, g.IsTetrahedralAt F q := by
  obtain ⟨B, δ, hδ, hB, hBT, hBe⟩ := exists_foamBifold hρ hc h₀ h₁
  obtain ⟨A, g, hAo, hAc, hg₀, hg₁, hBA⟩ := exists_productEnd B hδ hBe g₀ g₁ hp₀ hp₁ hc₀ hc₁
  have hP := (StandardPosition.finite_tetrahedralPoints F).image toCylinder
  obtain ⟨k, hk, hkT⟩ := exists_isIsometryAt g hP (Q := fun ψ =>
      ∀ q ∈ F.regularTetrahedralPoints, toCylinder q = ψ 0 →
        IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ 0)
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨ψ, h1, h2, h3⟩ := hBT q hq
      exact ⟨ψ, h1, ⟨h2.1, h2.2.trans (hBA _)⟩, fun r hr h =>
        h3 (injective_toCylinder (h.trans h1) ▸ hr)⟩)
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst) :
        IsClosed {p : CylinderSpace | p.1 ≤ 0 ∨ 1 ≤ p.1}) (by
      rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ h
      exact h.elim hq.2.1.1.not_ge hq.2.1.2.not_ge)
  exact ⟨A, k, hAo, hAc,
    nonempty_productEnd_of_eq (fun i x hx h => hk i x hx (.inl (mem_Iio.1 h).le)) hg₀,
    nonempty_productEnd_of_eq (fun i x hx h => hk i x hx (.inr (mem_Ioi.1 h).le)) hg₁,
    fun p hp => (hBA p).isConicalAt ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p) hp (hB p hp),
    fun q hq => (hkT _ ⟨q, hq, rfl⟩).elim fun ψ h => ⟨ψ, h.1, h.2.1, fun h' => h.2.2 q h' h.1.symm⟩⟩

end FoamBifolds
