/-
Bundles over foams near tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.LocalIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ConeMap
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Apex
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FlatChart

/-!
# Tetrahedral points of foams are cones

Near a tetrahedral point the bundles of quaternion algebras over a Riemannian bifold are cones over
the link of this point.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.exists_forall_isConeAt`: small cones, the same ones for
  all bundles.
-/

open scoped Manifold Quaternion Topology
open Set InstantonWeb
open StatementNotions.Berger (S3)
open FurtherProofs.Orbifold.Official (Bifold exists_isBundleMap_near)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action linearAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M] {A : BifoldAtlas 4 I M S} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {p : S3 → X} (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p)
  [MeasurableSpace S3] [BorelSpace S3] {x : Bifold A}
  (hx : FoamBifolds.IsFlatConeAt g (x : M)) {V : Set (Bifold A)} (hV : V ∈ 𝓝 x)
include hx hV

/-- A small cone for one bundle. -/
private theorem exists_isConeAt_foam {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) :
    ∃ (c : OpenPartialHomeomorph (ℝ × (slice h).Slice) (Bifold A)) (r : ℝ) (K : Set (Bifold A)),
      IsCompact K ∧ x ∈ K ∧ c.target ⊆ K ∧ K ⊆ V ∧
        (Official.quaternionBundle g ho hA hB).IsConeAt (slice h) x c r := by
  borelize ℍ[ℝ]
  have : ContinuousConstSMul (ℤˣ × ℤˣ × ℤˣ) ℍ[ℝ] := isFiniteQuotient_orbits.continuousConstSMul
  let _ := isFiniteQuotient_orbits.orbifoldSpace
  obtain ⟨j, U, D, b, hj, hjx, hjT, hb⟩ :=
    exists_isBundleMap_flat g ho hA isFiniteQuotient_orbits hB hx
  let π : ℍ[ℝ] → Quotient (MulAction.orbitRel (ℤˣ × ℤˣ × ℤˣ) ℍ[ℝ]) := Quotient.mk _
  have hπ : Continuous π := continuous_quot_mk
  obtain ⟨s, hs, hsV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hπ.continuousAt.preimage_mem_nhds
    (Filter.inter_mem (j.open_source.mem_nhds hj) (j.continuousAt hj (by rwa [hjx]))) :
      π ⁻¹' (j.source ∩ j ⁻¹' V) ∈ 𝓝 0)
  obtain ⟨c, hcs, hc⟩ := exists_isConeAt isFiniteQuotient_orbits h hs
  have hK : IsCompact (π '' Metric.closedBall 0 s) := (isCompact_closedBall 0 s).image hπ
  have hcK : c.target ⊆ π '' Metric.closedBall 0 s :=
    hcs.trans (image_mono Metric.ball_subset_closedBall)
  have hKj : π '' Metric.closedBall 0 s ⊆ j.source ∩ j ⁻¹' V := image_subset_iff.2 hsV
  have h0K : π 0 ∈ π '' Metric.closedBall 0 s :=
    mem_image_of_mem π (Metric.mem_closedBall_self hs.le)
  exact ⟨c ≫ₕ j, s, j '' (π '' Metric.closedBall 0 s),
    hK.image_of_continuousOn (j.continuousOn.mono (hKj.trans inter_subset_left)), ⟨_, h0K, hjx⟩,
    fun y hy => ⟨_, hcK hy.2, j.right_inv hy.1⟩,
    image_subset_iff.2 (hKj.trans inter_subset_right),
    hjx ▸ hc.map hjT hb hK (hKj.trans inter_subset_left) hcK h0K⟩

/-- **Near a tetrahedral point all bundles over a foam are cones** over its link, in the same
coordinates. -/
theorem exists_forall_isConeAt :
    ∃ (c : OpenPartialHomeomorph (ℝ × (slice h).Slice) (Bifold A)) (r : ℝ), c.target ⊆ V ∧
      ∀ {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
        {T' : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4} {G : QuaternionBundle T'}
        {U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Bifold A → Matrix (Fin 4) (Fin 4) ℝ}
        {b : Bifold A → PropertyP.FormSpace},
        T'.IsIsometry (Official.metricFrame g ho hA) (.refl _) →
          G.IsBundleMap (Official.quaternionBundle g ho hA hB) (.refl _) U C b →
            G.IsConeAt (slice h) x c r := by
  by_cases hP : ∃ (P : BifoldBundle A) (B : FrameOneForm A), P.IsConnection B
  swap
  · exact ⟨{ toFun := fun _ => x
             invFun := fun _ => (0, p 1)
             source := ∅
             target := ∅
             map_source' := fun _ h => h.elim
             map_target' := fun _ h => h.elim
             left_inv' := fun _ h => h.elim
             right_inv' := fun _ h => h.elim
             open_source := isOpen_empty
             open_target := isOpen_empty
             continuousOn_toFun := continuousOn_empty _
             continuousOn_invFun := continuousOn_empty _ }, 1, empty_subset V,
      fun {P B} hB => (hP ⟨P, B, hB⟩).elim⟩
  obtain ⟨P₀, B₀, hB₀⟩ := hP
  -- a neighbourhood over which all bundles are isomorphic to the given one
  obtain ⟨O, hO, hxO, hiso⟩ := (Official.quaternionBundle g ho hA hB₀).exists_isIsoOver x
  obtain ⟨c, r, K, hK, hxK, hcK, hKV, hc⟩ :=
    exists_isConeAt_foam g ho hA h hx (Filter.inter_mem hV (hO.mem_nhds hxO)) hB₀
  refine ⟨c, r, (hcK.trans hKV).trans inter_subset_left, fun {P B} hB {T' G U C b} hT' hG => ?_⟩
  obtain ⟨O', hO', U', b', hxO', hb'⟩ := exists_isBundleMap_near g ho hA hB hB₀ x
  obtain ⟨U₁, hU₁⟩ := hiso _ (Official.quaternionBundle g ho hA hB)
    (Official.quaternionBundle g ho hA hB).toMetricBundle.isIdentification_refl.toIsIdentification
    ⟨O', U', hxO', hO', b', hb'⟩
  obtain ⟨hO₁, b₁, hb₁⟩ := hU₁.symm
  have h1 := hc.map (hb₁.isIsometry fun _ _ => one_mem _) hb₁ hK (hKV.trans inter_subset_right) hcK
    hxK
  have h2 : c ≫ₕ .ofSet O hO = c := by
    rw [OpenPartialHomeomorph.trans_ofSet]
    exact OpenPartialHomeomorph.restr_eq_of_source_subset fun y hy =>
      (hKV (hcK (c.map_source hy))).2
  rw [h2] at h1
  have h3 := h1.map hT'.symm (hG.symm hT'.isPositive) hK (subset_univ K) hcK hxK
  rwa [show c ≫ₕ (OpenPartialHomeomorph.refl (Bifold A)).symm = c from c.trans_refl] at h3

end FurtherProofs.Orbifold.TetrahedralEnd
