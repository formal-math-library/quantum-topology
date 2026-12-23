/-
Dual domains under stabilisation.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Moves
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# Dual domains under stabilisation

A map to the circle has a real lift on a ball and can be made constant there.  So the lifts on the
surface of a diagram pass to that of a stabilisation inside the ball: the dual domain does not
change outside the ball, and inside it keeps its value on the old disc.

## Main results

* `FurtherNotions.SuturedTransfer.IsEndLift.exists_replaced`: the lift on the changed surface.
* `FurtherNotions.SuturedTransfer.IsDualDomain.eq_of_isDiscReplacement`: the dual domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Sutured Manifold3 Manifold

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- A map to the circle has a real lift near an interior ball, which extends by zero. -/
theorem exists_lift_near_ball {B : Set M} (hB : BalancedDiagram.IsInteriorBall B)
    (θ : C(M, Circle)) : ∃ k : M → ℝ, Continuous k ∧ (∀ q ∈ (𝓡∂ 3).boundary M, k q = 0) ∧
      ∀ᶠ q in 𝓝ˢ B, Circle.exp (2 * π * k q) = θ q := by
  obtain ⟨Φ, c, r, hr, hsub, rfl⟩ := hB.exists_flat
  have hΦt : IsOpen Φ.target := Φ.open_target
  have hΦc : ContinuousOn Φ Φ.source := Φ.contMDiffOn.continuousOn
  have hΦs : ContinuousOn Φ.symm Φ.target := Φ.symm.contMDiffOn.continuousOn
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hΦt hsub
  rw [thickening_closedBall hδ hr.le] at hδt
  obtain ⟨l, hl, hlθ⟩ := exists_lift_ball (r := δ + r) (u := fun x => θ (Φ.symm (c + x)))
    (θ.continuous.comp_continuousOn (hΦs.comp (by fun_prop)
      fun x hx => hδt (by simpa using hx)))
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max 0 (min 1 (2 - 3 * (dist x c - r) / δ))
  have hχ : Continuous χ := by fun_prop
  have hχ1 : ∀ x ∈ Metric.ball c (r + δ / 3), χ x = 1 := fun x hx => by
    have h1 : 3 * (dist x c - r) / δ ≤ 1 := by
      rw [div_le_one hδ]
      linarith [Metric.mem_ball.1 hx]
    show max 0 (min 1 (2 - 3 * (dist x c - r) / δ)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ x ∉ Metric.closedBall c (r + 2 * δ / 3), χ x = 0 := fun x hx => by
    have h1 : 2 ≤ 3 * (dist x c - r) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [not_le.1 (mt Metric.mem_closedBall.2 hx)]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hU : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball c (δ + r)) :=
    hΦc.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
  have hcb : Metric.closedBall c (r + 2 * δ / 3) ⊆ Metric.ball c (δ + r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hV : IsOpen (Φ.symm '' Metric.closedBall c (r + 2 * δ / 3))ᶜ :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (hΦs.mono (hcb.trans hδt))).isClosed.isOpen_compl
  have hF : ContinuousOn (fun q => χ (Φ q) * l (Φ q - c) / (2 * π))
      (Φ.source ∩ Φ ⁻¹' Metric.ball c (δ + r)) := by
    have h1 : ContinuousOn Φ (Φ.source ∩ Φ ⁻¹' Metric.ball c (δ + r)) := hΦc.mono inter_subset_left
    exact ((hχ.comp_continuousOn h1).mul (hl.comp (h1.sub continuousOn_const) fun q hq => by
      simpa [dist_eq_norm] using hq.2)).div_const _
  obtain ⟨k, hk, hkU, hkV⟩ := exists_glue hU hV hF (continuousOn_const (c := (0 : ℝ)))
    fun q hq hqV => by
      rw [hχ0 _ fun h => hqV ⟨Φ q, h, Φ.left_inv' hq.1⟩, zero_mul, zero_div]
  refine ⟨k, ?_, fun q hq => ?_, ?_⟩
  · rw [← continuousOn_univ]
    refine hk.mono fun q _ => or_iff_not_imp_right.2 fun hq => ?_
    obtain ⟨x, hx, rfl⟩ := not_not.1 hq
    refine ⟨Φ.symm.map_source' (hδt (hcb hx)), ?_⟩
    show Φ (Φ.symm x) ∈ Metric.ball c (δ + r)
    rw [show Φ (Φ.symm x) = x from Φ.right_inv' (hδt (hcb hx))]
    exact hcb hx
  · refine hkV q ?_
    rintro ⟨x, hx, rfl⟩
    rw [← ModelWithCorners.compl_interior] at hq
    exact hq (isInteriorPoint_of_mem_flat_source (Φ := Φ) (Φ.symm.map_source' (hδt (hcb hx))))
  · have hN : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball c (r + δ / 3)) :=
      hΦc.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
    refine Filter.mem_of_superset (hN.mem_nhdsSet.2 ?_) fun q hq => ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Φ.symm.map_source' (hsub hx), ?_⟩
      show Φ (Φ.symm x) ∈ Metric.ball c (r + δ / 3)
      rw [show Φ (Φ.symm x) = x from Φ.right_inv' (hsub hx)]
      exact Metric.closedBall_subset_ball (by linarith) hx
    · have hqU : q ∈ Φ.source ∩ Φ ⁻¹' Metric.ball c (δ + r) :=
        ⟨hq.1, Metric.ball_subset_ball (by linarith) hq.2⟩
      show Circle.exp (2 * π * k q) = θ q
      rw [hkU q hqU, hχ1 _ hq.2, one_mul, mul_div_cancel₀ _ (by positivity),
        hlθ _ (by simpa [dist_eq_norm] using hqU.2), add_sub_cancel]
      exact congrArg θ (Φ.left_inv' hq.1)

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {D D' : BalancedDiagram γ}
  {θ : C(M, Circle)} {B : Set M}

/-- The part of the surface in a closed set of interior points is compact. -/
theorem isCompact_preimage_inclusion (D : BalancedDiagram γ) (hB : IsClosed B)
    (hBi : B ⊆ (𝓡∂ 3).interior M) : IsCompact (D.inclusion ⁻¹' B) := by
  rw [D.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_inter_range,
    show B ∩ range D.inclusion = B ∩ {q | D.height q = 0} from Set.ext fun q =>
      and_congr_right fun hq => ⟨fun h => (D.range_inclusion.subset h).2,
        fun h => D.range_inclusion.superset ⟨hBi hq, h⟩⟩]
  exact (hB.inter (isClosed_eq D.isGradientLike.2.1.continuous continuous_const)).isCompact

/-- **A lift passes to a surface changed inside a ball** on which the map is constant. -/
theorem IsEndLift.exists_replaced (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 3).interior M)
    (hS : range D'.inclusion \ interior B = range D.inclusion \ interior B)
    (hconn : IsPreconnected (D.inclusion ⁻¹' B)) {x₀ : D.Surface} (hx₀ : D.inclusion x₀ ∈ B)
    (hθ : ∀ q ∈ B, θ q = 1) {C : Set D.Surface} {C' : Set D'.Surface} (hCc : IsClosed C)
    (hCB : Disjoint C (D.inclusion ⁻¹' B)) (hC : D.inclusion '' C ⊆ D'.inclusion '' C')
    {f : D.Surface → ℝ} (hf : IsEndLift D θ C f) :
    ∃ f' : D'.Surface → ℝ, IsEndLift D' θ C' f' ∧
      (∀ x y, D'.inclusion y = D.inclusion x → D.inclusion x ∉ B → f' y = f x) ∧
      ∀ x y, D.inclusion x ∈ B → D'.inclusion y ∈ B → f' y = f x := by
  classical
  have hCB' : ∀ x ∈ D.inclusion ⁻¹' B, x ∉ C := fun x hx h => disjoint_left.1 hCB h hx
  have hconst : ∀ x x', D.inclusion x ∈ B → D.inclusion x' ∈ B → f x = f x' := fun x x' hx hx' => by
    have := sub_eq_of_lifts hconn (f := f) (g := fun _ => 0) (hf.1.mono hCB') continuousOn_const
      (fun z hz => by rw [hf.2.1 z (hCB' z hz), hθ _ hz, mul_zero, Circle.exp_zero]) hx hx'
    simpa using this
  have hold : ∀ y, D'.inclusion y ∉ interior B → ∃ x, D.inclusion x = D'.inclusion y := fun y hy =>
    (hS.subset ⟨mem_range_self y, hy⟩).1
  have hCx : ∀ {x y}, D.inclusion x = D'.inclusion y → y ∉ C' → x ∉ C := fun {x y} hxy hy hx => by
    obtain ⟨y', hy', he⟩ := hC ⟨x, hx, rfl⟩
    exact hy (D'.isEmbedding.injective (he.trans hxy) ▸ hy')
  let f' : D'.Surface → ℝ := fun y =>
    if D'.inclusion y ∈ interior B then f x₀ else extend D.inclusion f 0 (D'.inclusion y)
  have hneg : ∀ y, D'.inclusion y ∉ interior B → f' y = extend D.inclusion f 0 (D'.inclusion y) :=
    fun y hy => if_neg hy
  have h1 : ∀ x y, D'.inclusion y = D.inclusion x → D.inclusion x ∉ interior B → f' y = f x :=
    fun x y hxy hx => by
      rw [hneg y (by rwa [hxy]), hxy, D.isEmbedding.injective.extend_apply]
  have h2 : ∀ x y, D.inclusion x ∈ B → D'.inclusion y ∈ B → f' y = f x := fun x y hx hy => by
    by_cases hyi : D'.inclusion y ∈ interior B
    · exact (if_pos hyi).trans (hconst _ _ hx₀ hx)
    · obtain ⟨x₁, hx₁⟩ := hold y hyi
      exact (h1 x₁ y hx₁.symm (by rwa [hx₁])).trans (hconst _ _ (by rwa [hx₁]) hx)
  refine ⟨f', ⟨fun y hy => ContinuousAt.continuousWithinAt ?_, fun y hy => ?_, ?_⟩,
    fun x y hxy hx => h1 x y hxy fun h => hx (interior_subset h), h2⟩
  · have hA : IsClosed {y | D'.inclusion y ∉ interior B} :=
      (isOpen_interior.preimage D'.isEmbedding.continuous).isClosed_compl
    have hB' : IsClosed (D'.inclusion ⁻¹' B) := hB.preimage D'.isEmbedding.continuous
    have huniv : {y | D'.inclusion y ∉ interior B} ∪ D'.inclusion ⁻¹' B = univ :=
      eq_univ_of_forall fun z => or_iff_not_imp_left.2 fun h =>
        interior_subset (s := B) (not_not.1 h)
    rw [← continuousWithinAt_univ, ← huniv]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hyi : D'.inclusion y ∈ interior B
      · exact continuousWithinAt_of_notMem_closure (by rwa [hA.closure_eq, mem_ofPred_eq, not_not])
      · obtain ⟨x, hx⟩ := hold y hyi
        have h3 : Tendsto (extend D.inclusion f 0) (𝓝[range D.inclusion] D.inclusion x)
            (𝓝 (f x)) := by
          rw [← D.isEmbedding.map_nhds_eq, tendsto_map'_iff, Function.extend_comp
            D.isEmbedding.injective]
          exact hf.1.continuousAt (hCc.isOpen_compl.mem_nhds (hCx hx hy))
        have h4 : Tendsto D'.inclusion (𝓝[{y | D'.inclusion y ∉ interior B}] y)
            (𝓝[range D.inclusion] D.inclusion x) := tendsto_nhdsWithin_iff.2
          ⟨hx ▸ D'.isEmbedding.continuous.continuousWithinAt,
            eventually_mem_nhdsWithin.mono fun z hz => hold z hz⟩
        show Tendsto f' _ (𝓝 (f' y))
        rw [h1 x y hx.symm (by rwa [hx])]
        exact (h3.comp h4).congr' (eventually_mem_nhdsWithin.mono fun z hz => (hneg z hz).symm)
    · by_cases hyB : D'.inclusion y ∈ B
      · exact continuousWithinAt_const.congr (fun z hz => h2 x₀ z hx₀ hz) (h2 x₀ y hx₀ hyB)
      · exact continuousWithinAt_of_notMem_closure (by rwa [hB'.closure_eq])
  · by_cases hyB : D'.inclusion y ∈ B
    · rw [h2 x₀ y hx₀ hyB, hf.2.1 x₀ (hCB' x₀ hx₀), hθ _ hx₀, hθ _ hyB]
    · have hyi : D'.inclusion y ∉ interior B := fun h => hyB (interior_subset h)
      obtain ⟨x, hx⟩ := hold y hyi
      rw [h1 x y hx.symm (by rwa [hx]), hf.2.1 x (hCx hx hy), hx]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL, hLf⟩ := mem_cocompact.1 (Metric.tendsto_nhds.1 hf.2.2 ε hε)
    have hL' : IsClosed (D.inclusion '' L) := (hL.image D.isEmbedding.continuous).isClosed
    filter_upwards [((isCompact_preimage_inclusion D' hB hBi).union
      (isCompact_preimage_inclusion D' hL' fun q ⟨x, _, hx⟩ => hx ▸
        (D.range_inclusion.subset (mem_range_self x)).1)).compl_mem_cocompact] with y hy
    have hyB : D'.inclusion y ∉ B := fun h => hy (Or.inl h)
    obtain ⟨x, hx⟩ := hold y fun h => hyB (interior_subset h)
    rw [h1 x y hx.symm (by rw [hx]; exact fun h => hyB (interior_subset h))]
    exact hLf fun hxL => hy (Or.inr ⟨x, hxL, hx⟩)

/-- **The dual domain of a stabilisation.**  If a disc of the surface is replaced inside a ball that
misses the old circles, dual domains agree at the common points of the surfaces, and in the ball the
new domain has the value of the old one. -/
theorem IsDualDomain.eq_of_isDiscReplacement {P : D.Surface → ℤ} {P' : D'.Surface → ℤ}
    (hP : IsDualDomain D θ P) (hP' : IsDualDomain D' θ P') (hB : BalancedDiagram.IsInteriorBall B)
    (hd : BalancedDiagram.IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    (hl : Disjoint (D.inclusion '' circleSet D.lower) B)
    (hu : Disjoint (D.inclusion '' circleSet D.upper) B)
    (hl' : D.inclusion '' circleSet D.lower ⊆ D'.inclusion '' circleSet D'.lower)
    (hu' : D.inclusion '' circleSet D.upper ⊆ D'.inclusion '' circleSet D'.upper)
    {x : D.Surface} {y : D'.Surface} (hy : y ∉ circleSet D'.lower ∪ circleSet D'.upper)
    (hxy : D'.inclusion y = D.inclusion x ∨ D.inclusion x ∈ B ∧ D'.inclusion y ∈ B) :
    P' y = P x := by
  obtain ⟨k, hk, hkb, hkθ⟩ := exists_lift_near_ball hB θ
  let η : C(M, Circle) := ⟨fun q => θ q * Circle.exp (2 * π * -k q), by fun_prop⟩
  have hη : ∀ q ∈ B, η q = 1 := fun q hq => by
    show θ q * Circle.exp (2 * π * -k q) = 1
    rw [← hkθ.self_of_nhdsSet q hq, mul_neg, Circle.exp_neg, mul_inv_cancel]
  have hkb' : ∀ q ∈ (𝓡∂ 3).boundary M, (-k) q = 0 := fun q hq => by
    rw [Pi.neg_apply, hkb q hq, neg_zero]
  obtain ⟨f, g, hf, hg, hfg⟩ := hP.mul_exp (η := η) hk.neg hkb' fun q => rfl
  obtain ⟨f', g', hf', hg', hfg'⟩ := hP'.mul_exp (η := η) hk.neg hkb' fun q => rfl
  have hBi : B ⊆ (𝓡∂ 3).interior M := by
    obtain ⟨Φ, c, r, -, hsub, rfl⟩ := hB.exists_flat
    rintro _ ⟨z, hz, rfl⟩
    exact isInteriorPoint_of_mem_flat_source (Φ := Φ) (Φ.symm.map_source' (hsub hz))
  obtain ⟨e⟩ := hd.1
  have hconn : IsPreconnected (D.inclusion ⁻¹' B) := by
    rw [← D.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range, inter_comm,
      isPreconnected_iff_preconnectedSpace]
    have := isPreconnected_iff_preconnectedSpace.1
      (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact ⟨e.symm.range_coe ▸ isPreconnected_range e.symm.continuous⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, D.inclusion x₀ ∈ B := by
    obtain ⟨⟨x₀, hx₀⟩, hB⟩ := (e.symm ⟨0, by simp⟩).2
    exact ⟨x₀, hx₀ ▸ hB⟩
  have hdisj : ∀ {C : Set D.Surface}, Disjoint (D.inclusion '' C) B →
      Disjoint C (D.inclusion ⁻¹' B) := fun h => disjoint_left.2 fun z hz hzB =>
    disjoint_left.1 h ⟨z, hz, rfl⟩ hzB
  obtain ⟨f₁, hf₁, hf1, hf2⟩ := hf.exists_replaced hB.isClosed hBi hd.2 hconn hx₀ hη
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed) (hdisj hl) hl'
  obtain ⟨g₁, hg₁, hg1, hg2⟩ := hg.exists_replaced hB.isClosed hBi hd.2 hconn hx₀ hη
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed) (hdisj hu) hu'
  have hx : x ∉ circleSet D.lower ∪ circleSet D.upper ∧ f₁ y = f x ∧ g₁ y = g x := by
    by_cases hxB : D.inclusion x ∈ B
    · have hyB : D'.inclusion y ∈ B := hxy.elim (fun h => h ▸ hxB) And.right
      exact ⟨fun h => h.elim (fun h => disjoint_left.1 hl ⟨x, h, rfl⟩ hxB)
        fun h => disjoint_left.1 hu ⟨x, h, rfl⟩ hxB, hf2 x y hxB hyB, hg2 x y hxB hyB⟩
    · have h : D'.inclusion y = D.inclusion x := hxy.resolve_right fun h => hxB h.1
      refine ⟨fun hx => hy ?_, hf1 x y h hxB, hg1 x y h hxB⟩
      rcases hx with hx | hx
      · obtain ⟨y', hy', he⟩ := hl' ⟨x, hx, rfl⟩
        exact Or.inl (D'.isEmbedding.injective (he.trans h.symm) ▸ hy')
      · obtain ⟨y', hy', he⟩ := hu' ⟨x, hx, rfl⟩
        exact Or.inr (D'.isEmbedding.injective (he.trans h.symm) ▸ hy')
  have key : (P' y : ℝ) = P x := by
    rw [hfg' y hy, hf'.eq hf₁ D'.lower_reaches fun h => hy (Or.inl h),
      hg'.eq hg₁ D'.upper_reaches fun h => hy (Or.inr h), hx.2.1, hx.2.2, hfg x hx.1]
  exact_mod_cast key

end FurtherNotions.SuturedTransfer
