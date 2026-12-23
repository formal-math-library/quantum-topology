/-
A web with an embedded bridge has no flat connection.
-/
import Canon.Lemmas.GaugeAnalysis.WebSharpSpace
import Canon.Lemmas.Manifold.BallStretch
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Colourings
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Polar
import Canon.Lemmas.FurtherProofs.Orbifold.Official.NoFlat

/-!
# Webs with an embedded bridge have no flat connection

A sphere that crosses a web once is covered, without the crossing, by one simply connected set that
surrounds the crossing.  So no connection is flat, in every bundle over the web with the link.

## Main results

* `FurtherProofs.EmbeddedBridge.exists_isOpenEmbedding`: the set which surrounds the crossing.
* `FurtherProofs.EmbeddedBridge.exists_curvature_ne_zero`: no connection is flat.
-/

open scoped ContDiff Topology Manifold Quaternion
open Set Filter Metric Topology InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis GaugeAnalysis.WebAtlas FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.EmbeddedBridge

attribute [local instance] fact_four

/-- The coordinates of space are an open embedding. -/
private theorem isOpenEmbedding_toSphere : IsOpenEmbedding toSphere := by
  rw [← signedPoint_true]
  refine .of_continuous_injective_isOpenMap (continuous_signedPoint _) (signedPoint_injective _)
    fun U hU => ?_
  rw [image_signedPoint]
  exact ((contDiffOn_coords _).continuousOn.isOpen_inter_preimage (isOpen_half _) hU).preimage
    continuous_subtype_val

/-- A map of space into a ball, the identity on a smaller ball, for a bounded set. -/
private theorem exists_shrink {r ε M : ℝ} (hr : 0 < r) (hε : 0 < ε) (hrε : r * ε < 1) :
    ∃ φ : E3 → E3, IsOpenEmbedding φ ∧ (∀ v, ‖v‖ ≤ ε → φ v = v) ∧ ∀ v, ‖v‖ ≤ M → r * ‖φ v‖ < 1 := by
  obtain ⟨c, hc, hc1⟩ := exists_between hrε
  have hc0 : 0 < c := (mul_pos hr hε).trans hc
  have hb : ε / c ≤ max M (ε / c) := le_max_right _ _
  have hb0 : 0 < max M (ε / c) := (div_pos hε hc0).trans_le hb
  obtain ⟨R, -, hR, -, hRb, -⟩ := Manifold.exists_radialStretch (E := E3) hε
    (a := c * max M (ε / c)) (by rwa [div_le_iff₀' hc0] at hb) (mul_lt_of_lt_one_left hb0 hc1)
  have ha : 0 < c * max M (ε / c) := mul_pos hc0 hb0
  refine ⟨fun v => (ε / (c * max M (ε / c))) • R v,
    (Homeomorph.smulOfNeZero _ (div_pos hε ha).ne').isOpenEmbedding.comp
      R.toHomeomorph.isOpenEmbedding, fun v hv => ?_, fun v hv => ?_⟩
  · beta_reduce
    rw [hR v hv, smul_smul, div_mul_div_cancel₀ ha.ne', div_self hε.ne', one_smul]
  · beta_reduce
    rw [norm_smul, Real.norm_of_nonneg (div_pos hε ha).le]
    have h := hRb v (hv.trans (le_max_left _ _))
    calc r * (ε / (c * max M (ε / c)) * ‖R v‖)
        ≤ r * (ε / (c * max M (ε / c)) * max M (ε / c)) := by gcongr
      _ = r * ε / c := by field_simp
      _ < 1 := (div_lt_one hc0).2 hc

variable {K : Web} {e : K.Edge} {r : ℝ}

/-- **A sphere that crosses the web once**, without the crossing, lies in an open set off the web
and the link which is homeomorphic to space and surrounds the crossing. -/
theorem exists_isOpenEmbedding (he : K.IsEmbeddedBridge e) (hr : IsBallRadius K r) :
    ∃ f : E3 → ThreeSphere, IsOpenEmbedding f ∧ (∀ z, f z ∉ sharpSet K r) ∧
      ∃ p ∈ sharpSet K r, ∀ᶠ q in 𝓝 p, q ∉ sharpSet K r → q ∈ range f := by
  obtain ⟨f, x, hf, hfK, hxe, v, hv, hcross⟩ := he
  obtain ⟨G, hG, hinj, -, hGK, hbdd, N, hN, hxN, hcover⟩ :=
    exists_chart K.isCompact_carrier.isClosed hf hfK (K.smooth_edge _ (points_subset e hxe)) hv
      hcross
  obtain ⟨hr0, hr1⟩ := (WebSharp.isBallRadius_iff K r).1 hr
  have hxK : f x ∈ K.carrier := (hfK.ge rfl).2
  obtain ⟨k, hk, hkm⟩ := K.isCompact_carrier.exists_isMaxOn ⟨_, hxK⟩ continuous_norm.continuousOn
  obtain ⟨ε, hkε, hε⟩ := exists_between ((lt_div_iff₀' hr0).2 (hr1 k hk))
  have hKε (y : E3) (hy : y ∈ K.carrier) : ‖y‖ < ε := (hkm hy).trans_lt hkε
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  obtain ⟨φ, hφ, hφε, hφM⟩ := exists_shrink (M := M) hr0 ((norm_nonneg k).trans_lt hkε)
    ((lt_div_iff₀' hr0).1 hε)
  have hGo : IsOpenEmbedding G := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun z => (hG z).differentiableAt.continuousAt) hinj
      (isOpenMap_iff_nhds_le.2 fun z => fun s hs => by
        exact mem_of_superset ((hG z).image_mem_nhds hs) (image_preimage_subset G s))
  refine ⟨_, isOpenEmbedding_toSphere.comp (hφ.comp hGo), fun z hz => ?_, _,
    Or.inl (mem_image_of_mem _ hxK), ?_⟩
  · have h1 : φ (G z) ∈ K.carrier := (WebSharp.toSphere_mem_sharpSet_iff K hr0
      (hφM _ (hM _ ⟨z, rfl⟩)).le).1 hz
    exact hGK z (hφ.injective (hφε _ (hKε _ h1).le) ▸ h1)
  · rw [← isOpenEmbedding_toSphere.map_nhds_eq, eventually_map]
    filter_upwards [hN.mem_nhds hxN, continuous_norm.continuousAt.eventually_lt continuousAt_const
      (hKε _ hxK)] with y hy hyε hyS
    obtain ⟨z, rfl⟩ := hcover ⟨hy, fun h => hyS (Or.inl (mem_image_of_mem _ h))⟩
    exact ⟨z, congrArg toSphere (hφε _ hyε.le)⟩

/-- **No connection is flat** over a web with an embedded bridge and the link. -/
theorem exists_curvature_ne_zero {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)}
    (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (he : K.IsEmbeddedBridge e) (hr : IsBallRadius K r)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) :
    ∃ i j q, (quaternionBundle g ho hA hB).curvature b i j q ≠ 0 := by
  obtain ⟨f, hf, hfK, p, hp, h⟩ := exists_isOpenEmbedding he hr
  exact Orbifold.Official.exists_curvature_ne_zero g ho hA hB hb hf hfK hp h

end FurtherProofs.EmbeddedBridge
