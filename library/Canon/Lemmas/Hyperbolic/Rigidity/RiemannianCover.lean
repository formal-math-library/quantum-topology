/-
Hyperbolic space covers every complete manifold of curvature minus one.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.KillingHopf
import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianChart
import Canon.Riemannian.Complete

/-!
# The developing covering of a complete hyperbolic manifold

Let `g` be a complete Riemannian metric of curvature `-1` on a connected manifold `M` and let
`c : X → E` be hyperboloid coordinates of a model of hyperbolic space.

* `Hyperbolic.IsDevelopingCover hm g Φ`: the map `Φ : E → M` is a covering with smooth local
  inverses that pulls `g` back to the metric of the hyperboloid, and whose fibres are the orbits
  of isometries of the model.
* `Hyperbolic.exists_isDevelopingCover`: such a map exists (**Killing–Hopf**).
-/

open Set Filter Metric Manifold
open scoped Topology ContDiff RealInnerProductSpace ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (lift lorentzProd IsModel)

variable {n : ℕ} {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The map `Φ` from the coordinate space of the model to `M` is a covering by a local isometry:
it is smooth with smooth local inverses, pulls the metric back to the metric of the hyperboloid,
and any two points with one image differ by an isometry of the model that it does not see. -/
structure IsDevelopingCover (hm : IsModel c)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (Φ : EuclideanSpace ℝ (Fin n) → M) : Prop where
  isCoveringMap : IsCoveringMap Φ
  surjective : Function.Surjective Φ
  contMDiff : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ
  exists_localInverse : ∀ v, ∃ s : M → EuclideanSpace ℝ (Fin n),
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ s (Φ v) ∧ ∀ᶠ w in 𝓝 v, s (Φ w) = w
  metric_eq : ∀ v a b : EuclideanSpace ℝ (Fin n),
    g.inner (Φ v) (mfderiv (𝓡 n) (𝓡 n) Φ v a) (mfderiv (𝓡 n) (𝓡 n) Φ v b) =
      HyperboloidCoord.metric v a b
  exists_deck : ∀ p q, Φ (c p) = Φ (c q) → ∃ γ : X ≃ᵢ X, γ p = q ∧ ∀ x, Φ (c (γ x)) = Φ (c x)

namespace HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The point of the hyperboloid over a vector is smooth in the vector. -/
theorem contDiff_lift : ContDiff ℝ ∞ (lift : E → ℝ × E) :=
  contDiff_time.prodMk contDiff_id

/-- The spatial part of a linear map of pairs, on the hyperboloid. -/
def linearMotion (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) (v : E) : E :=
  (T (lift v)).2

/-- The spatial part of a linear map is smooth on the hyperboloid. -/
theorem contDiff_linearMotion (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) : ContDiff ℝ ∞ (linearMotion T) :=
  (T.toContinuousLinearEquiv.contDiff.comp contDiff_lift).snd

/-- A linear map that preserves the Lorentz product and keeps the hyperboloid near `v` preserves
the metric of the hyperboloid at `v`. -/
theorem metric_fderiv_linearMotion (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (hT : ∀ x y, lorentzProd (T x) (T y) = lorentzProd x y) {v : E}
    (hv : ∀ᶠ w in 𝓝 v, T (lift w) = lift (linearMotion T w)) (a b : E) :
    metric (linearMotion T v) (fderiv ℝ (linearMotion T) v a) (fderiv ℝ (linearMotion T) v b) =
      metric v a b := by
  have hd : ∀ u w : E, metric u w w = -lorentzProd ((time u)⁻¹ * ⟪u, w⟫, w)
      ((time u)⁻¹ * ⟪u, w⟫, w) := fun u w => by
    rw [metric_apply, lorentzProd_apply, ← time_sq]
    simp only
    have := (time_pos u).ne'
    field_simp
    ring
  have hlift : ∀ u : E, HasFDerivAt lift
      (((time u)⁻¹ • innerSL ℝ u).prod (ContinuousLinearMap.id ℝ E)) u := fun u =>
    (hasFDerivAt_time u).prodMk (hasFDerivAt_id u)
  have hM : HasFDerivAt (linearMotion T) (fderiv ℝ (linearMotion T) v) v :=
    (((contDiff_linearMotion T).differentiable (by simp)) v).hasFDerivAt
  have heq := ((T.toContinuousLinearEquiv.hasFDerivAt.comp v (hlift v)).congr_of_eventuallyEq
    (hv.mono fun w hw => hw.symm)).unique ((hlift _).comp v hM)
  have hdiag : ∀ w, metric (linearMotion T v) (fderiv ℝ (linearMotion T) v w)
      (fderiv ℝ (linearMotion T) v w) = metric v w w := fun w => by
    have h := congrArg (fun L : E →L[ℝ] ℝ × E => L w) heq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv'] at h
    rw [hd, hd, ← h, hT]
  have hsym : ∀ u x y : E, metric u x y = metric u y x := fun u x y => by
    rw [metric_apply, metric_apply, real_inner_comm y x, mul_comm ⟪u, x⟫]
  have h := hdiag (a + b)
  simp only [map_add, add_apply] at h
  rw [hdiag a, hdiag b, hsym _ (fderiv ℝ (linearMotion T) v b) (fderiv ℝ (linearMotion T) v a),
    hsym v b a] at h
  linarith

end HyperboloidCoord

open HyperboloidCoord KillingHopf in
/-- **Killing–Hopf.**  A complete connected manifold of curvature `-1` has a developing cover by
every model of hyperbolic space. -/
theorem exists_isDevelopingCover [T2Space M] [ConnectedSpace M]
    [Nontrivial (EuclideanSpace ℝ (Fin n))] (hm : IsModel c)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (hgc : Riemannian.IsComplete g) (hg : Riemannian.HasConstantCurvature g (-1)) :
    ∃ Φ, IsDevelopingCover hm g Φ := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hfin : ∀ a b : M, edist a b ≠ ⊤ := fun a b => by
    have hstep : ∀ p q : M, edist p q < 1 → (edist a p ≠ ⊤ ↔ edist a q ≠ ⊤) := fun p q h => by
      have h' : edist q p < 1 := by rwa [edist_comm]
      exact ⟨fun hp => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hp, h.ne_top⟩)
          (edist_triangle a p q),
        fun hq => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hq, h'.ne_top⟩)
          (edist_triangle a q p)⟩
    have hclopen : IsClopen {p : M | edist a p ≠ ⊤} := by
      refine ⟨isOpen_compl_iff.1 ?_, ?_⟩ <;>
        refine isOpen_iff_mem_nhds.2 fun p hp => ?_ <;>
          filter_upwards [Metric.eball_mem_nhds p zero_lt_one] with q hq
      · exact fun h => hp ((hstep q p hq).1 h)
      · exact (hstep q p hq).2 hp
    exact Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨a, by simp⟩) b
  let _ : MetricSpace M := EMetricSpace.toMetricSpace hfin
  have hdist : ∀ a b : M, riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b) := fun a b =>
    edist_dist a b
  have : CompleteSpace M := by
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx⟩ := hgc u fun ε hε => by
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
      exact ⟨N, fun m hm k hk => hN m hm k hk⟩
    refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun m hm =>
      (ENNReal.ofReal_lt_ofReal_iff hε).1 ((hdist _ _).symm.trans_lt (hN m hm))⟩
  have hch : ∀ y : M, ∃ (Ξ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (r : ℝ),
      IsMetricChart g Ξ ∧ 0 < r ∧ ball y r ⊆ Ξ.source ∧
      (fun a => hm.toHomeomorph.symm (Ξ a)) '' ball y r = ball (hm.toHomeomorph.symm (Ξ y)) r ∧
      ∀ a ∈ ball y r, ∀ b ∈ ball y r,
        dist (hm.toHomeomorph.symm (Ξ a)) (hm.toHomeomorph.symm (Ξ b)) = dist a b := by
    intro y
    obtain ⟨Ξ, hΞ, hy⟩ := exists_isMetricChart g hg y
    obtain ⟨r, hr, hiff, heq⟩ := hΞ.exists_isometric_ball hm hy
    obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1
      (Ξ.open_target.preimage hm.toHomeomorph.continuous) (hm.toHomeomorph.symm (Ξ y))
      (by simpa using Ξ.map_source hy)
    have hball : ∀ a, a ∈ ball y r ↔
        riemannianEDist (𝓡 n) y a < ENNReal.ofReal r := fun a => by
      rw [hdist, ENNReal.ofReal_lt_ofReal_iff hr, mem_ball, dist_comm]
    have hsub : ∀ ρ, 0 < ρ → ρ ≤ min r R →
        (fun a => hm.toHomeomorph.symm (Ξ a)) '' ball y ρ =
          ball (hm.toHomeomorph.symm (Ξ y)) ρ := fun ρ hρ hρle => by
      have hy' : y ∈ ball y r := mem_ball_self hr
      have hd : ∀ a ∈ ball y r, dist (hm.toHomeomorph.symm (Ξ a)) (hm.toHomeomorph.symm (Ξ y)) =
          dist a y := fun a ha => ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1
            ((hdist a y).symm.trans (heq a y ((hball a).1 ha) ((hball y).1 hy')))).symm
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨a, ha, rfl⟩
        rw [mem_ball, hd a (ball_subset_ball (hρle.trans (min_le_left _ _)) ha)]
        exact ha
      · have hzt : hm.toHomeomorph z ∈ Ξ.target :=
          hRt (ball_subset_ball (hρle.trans (min_le_right _ _)) hz)
        have har : Ξ.symm (hm.toHomeomorph z) ∈ ball y r := by
          rw [hball, hiff]
          refine ⟨Ξ.map_target hzt, ?_⟩
          simpa [Ξ.right_inv hzt] using lt_of_lt_of_le hz (hρle.trans (min_le_left _ _))
        refine ⟨Ξ.symm (hm.toHomeomorph z), ?_, by simp [Ξ.right_inv hzt]⟩
        rw [mem_ball, ← hd _ har]
        simpa [Ξ.right_inv hzt] using hz
    refine ⟨Ξ, min r R, hΞ, lt_min hr hR, fun a ha =>
      ((hiff a).1 ((hball a).1 (ball_subset_ball (min_le_left _ _) ha))).1,
      hsub _ (lt_min hr hR) le_rfl, fun a ha b hb => ?_⟩
    have ha' := (hball a).1 (ball_subset_ball (min_le_left _ _) ha)
    have hb' := (hball b).1 (ball_subset_ball (min_le_left _ _) hb)
    exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1
      ((hdist a b).symm.trans (heq a b ha' hb'))).symm
  have hchart : ∀ y : M, HasChart X y := fun y => by
    obtain ⟨Ξ, r, -, hr, -, him, hd⟩ := hch y
    exact ⟨r, hr, _, hd, him⟩
  obtain ⟨φ, hφ, hcov, hsurj, hdeck⟩ := exists_covering hm hchart
  set H := hm.toHomeomorph
  refine ⟨fun v => φ (H.symm v), ?_⟩
  -- near each point the covering is the inverse of a chart after a linear motion
  have hloc : ∀ v, ∃ (Ξ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (T : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))),
      IsMetricChart g Ξ ∧ (∀ x y, lorentzProd (T x) (T y) = lorentzProd x y) ∧
      ∀ᶠ w in 𝓝 v, φ (H.symm w) ∈ Ξ.source ∧ Ξ (φ (H.symm w)) = linearMotion T w ∧
        T (lift w) = lift (linearMotion T w) := by
    intro v
    obtain ⟨δ, hδ, hiso⟩ := hφ (H.symm v) (mem_univ _)
    obtain ⟨Ξ, r, hΞ, hr, hsrc, -, hd⟩ := hch (φ (H.symm v))
    have hmin : 0 < min δ r := lt_min hδ hr
    have hmem : ∀ q ∈ ball (H.symm v) (min δ r), φ q ∈ ball (φ (H.symm v)) r := fun q hq => by
      rw [mem_ball, hiso.1 q (ball_subset_ball (min_le_left _ _) hq) _ (mem_ball_self hδ)]
      exact lt_of_lt_of_le hq (min_le_right _ _)
    obtain ⟨T, hT, hTc⟩ := hm.exists_linearEquiv_lift_eqOn (φ := fun q => H.symm (Ξ (φ q)))
      isOpen_ball ⟨_, mem_ball_self hmin⟩ fun a ha b hb => by
        rw [hd _ (hmem a ha) _ (hmem b hb),
          hiso.1 a (ball_subset_ball (min_le_left _ _) ha) b
            (ball_subset_ball (min_le_left _ _) hb)]
    refine ⟨Ξ, T, hΞ, hT, ?_⟩
    filter_upwards [(H.symm.continuous.tendsto v) (ball_mem_nhds _ hmin)] with w hw
    have h := hTc (H.symm w) hw
    rw [show c (H.symm w) = w from H.apply_symm_apply w,
      show c (H.symm (Ξ (φ (H.symm w)))) = Ξ (φ (H.symm w)) from H.apply_symm_apply _] at h
    have h2 : linearMotion T w = Ξ (φ (H.symm w)) := congrArg Prod.snd h
    exact ⟨hsrc (hmem _ hw), h2.symm, by rw [h, h2]⟩
  have hsmooth : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => φ (H.symm v) := fun v => by
    obtain ⟨Ξ, T, hΞ, -, hev⟩ := hloc v
    obtain ⟨h1, h2, -⟩ := hev.self_of_nhds
    refine ((hΞ.contMDiffOn_symm.contMDiffAt
      (Ξ.open_target.mem_nhds (h2 ▸ Ξ.map_source h1))).comp v
      (contDiff_linearMotion T).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w ⟨hw1, hw2, _⟩
    rw [Function.comp_apply, ← hw2, Ξ.left_inv hw1]
  refine ⟨hcov.comp_homeomorph H.symm, hsurj.comp H.symm.surjective, hsmooth, fun v => ?_,
    fun v a b => ?_, fun p q h => ?_⟩
  · obtain ⟨Ξ, T, hΞ, -, hev⟩ := hloc v
    obtain ⟨h1, -, -⟩ := hev.self_of_nhds
    refine ⟨fun y => linearMotion T.symm (Ξ y),
      (contDiff_linearMotion T.symm).contMDiff.contMDiffAt.comp _
        (hΞ.contMDiffOn.contMDiffAt (Ξ.open_source.mem_nhds h1)), ?_⟩
    filter_upwards [hev] with w ⟨_, hw2, hw3⟩
    rw [hw2, linearMotion, ← hw3, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨Ξ, T, hΞ, hT, hev⟩ := hloc v
    obtain ⟨h1, h2, -⟩ := hev.self_of_nhds
    have hΞd : MDifferentiableAt (𝓡 n) (𝓡 n) Ξ (φ (H.symm v)) :=
      (hΞ.contMDiffOn.contMDiffAt (Ξ.open_source.mem_nhds h1)).mdifferentiableAt (by simp)
    have hd : mfderiv (𝓡 n) (𝓡 n) (fun w => Ξ (φ (H.symm w))) v =
        fderiv ℝ (linearMotion T) v := by
      rw [Filter.EventuallyEq.mfderiv_eq (hev.mono fun w hw => hw.2.1), mfderiv_eq_fderiv]
    have hc : mfderiv (𝓡 n) (𝓡 n) (fun w => Ξ (φ (H.symm w))) v =
        (mfderiv (𝓡 n) (𝓡 n) Ξ (φ (H.symm v))).comp
          (mfderiv (𝓡 n) (𝓡 n) (fun w => φ (H.symm w)) v) :=
      mfderiv_comp v hΞd ((hsmooth v).mdifferentiableAt (by simp))
    have key := (hc.symm.trans hd)
    rw [← hΞ.metric_eq _ h1,
      ← metric_fderiv_linearMotion T hT (hev.mono fun w hw => hw.2.2) a b, h2]
    exact congrArg₂ (fun x y => HyperboloidCoord.metric (linearMotion T v) x y)
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a) key)
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L b) key)
  · have hs : ∀ x, H.symm (c x) = x := H.symm_apply_apply
    obtain ⟨γ, hγ, hγ'⟩ := hdeck p q (by simpa only [hs] using h)
    exact ⟨γ, hγ, fun x => by simpa only [hs] using hγ' x⟩

end Hyperbolic

end
