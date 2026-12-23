/-
Dual domains under the moves of balanced diagrams.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.ZeroDomain

/-!
# Dual domains under the moves of a diagram

The domains dual to one map to the circle on different diagrams of a sutured manifold correspond: an
isotopy of the manifold carries one to the other, and on one surface with the same lower circles the
jumps across these circles agree.

## Main results

* `FurtherNotions.SuturedTransfer.IsDualDomain.mul_exp`: homotopic maps have the same dual domain.
* `FurtherNotions.SuturedTransfer.IsDualDomain.of_isotopy`: dual domains carried by an isotopy.
* `FurtherNotions.SuturedTransfer.IsDualDomain.exists_sub`: changed upper circles.
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {θ : C(M, Circle)}

/-- A homeomorphism of the surfaces that comes from a map of the manifold carries the lifts back. -/
theorem IsEndLift.comp {C : Set D'.Surface} {f : D'.Surface → ℝ} (hf : IsEndLift D' θ C f)
    (e : D.Surface ≃ₜ D'.Surface) {h : C(M, M)} (he : ∀ z, D'.inclusion (e z) = h (D.inclusion z)) :
    IsEndLift D (θ.comp h) (e ⁻¹' C) (f ∘ e) := by
  refine ⟨hf.1.comp e.continuous.continuousOn fun z hz => hz, fun z hz => ?_,
    hf.2.2.comp e.isClosedEmbedding.tendsto_cocompact⟩
  rw [comp_apply, hf.2.1 _ hz, he]
  rfl

/-- A real function on the manifold that vanishes on the boundary tends to zero at the ends of the
surface. -/
theorem tendsto_cocompact_of_boundary (D : BalancedDiagram γ) {k : M → ℝ} (hk : Continuous k)
    (hkb : ∀ q ∈ (𝓡∂ 3).boundary M, k q = 0) :
    Tendsto (k ∘ D.inclusion) (cocompact D.Surface) (𝓝 0) := by
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨v, Θ, H, -⟩ := exists_sideFlows D
  exact tendsto_cocompact_level H hk.continuousOn (fun _ _ => mem_univ _) fun q hq _ =>
    ⟨mem_univ _, hkb q hq⟩

/-- The lift of a map multiplied by one with a real lift. -/
theorem IsEndLift.mul_exp {η : C(M, Circle)} {C : Set D.Surface} {f : D.Surface → ℝ}
    (hf : IsEndLift D θ C f) {k : M → ℝ} (hk : Continuous k)
    (hkb : ∀ q ∈ (𝓡∂ 3).boundary M, k q = 0)
    (hη : ∀ q, η q = θ q * Circle.exp (2 * π * k q)) :
    IsEndLift D η C fun z => f z + k (D.inclusion z) := by
  refine ⟨hf.1.add (hk.comp D.isEmbedding.continuous).continuousOn, fun z hz => ?_, ?_⟩
  · rw [mul_add, Circle.exp_add, hf.2.1 z hz, hη]
  · simpa using hf.2.2.add (tendsto_cocompact_of_boundary D hk hkb)

/-- **Homotopic maps have the same dual domain.** -/
theorem IsDualDomain.mul_exp {η : C(M, Circle)} {P : D.Surface → ℤ} (hP : IsDualDomain D θ P)
    {k : M → ℝ} (hk : Continuous k) (hkb : ∀ q ∈ (𝓡∂ 3).boundary M, k q = 0)
    (hη : ∀ q, η q = θ q * Circle.exp (2 * π * k q)) : IsDualDomain D η P := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  refine ⟨_, _, hf.mul_exp hk hkb hη, hg.mul_exp hk hkb hη, fun z hz => ?_⟩
  rw [hfg z hz]
  ring

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Along a homotopy that starts at the identity and keeps the boundary a map to the circle changes
by one with a real lift. -/
theorem exists_lift_of_homotopy (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) (F : C(I × M, M))
    (h0 : ∀ q, F (0, q) = q) (hb : ∀ t, ∀ q ∈ (𝓡∂ 3).boundary M, F (t, q) ∈ (𝓡∂ 3).boundary M) :
    ∃ k : M → ℝ, Continuous k ∧ (∀ q ∈ (𝓡∂ 3).boundary M, k q = 0) ∧
      ∀ q, θ (F (1, q)) = θ q * Circle.exp (2 * π * k q) := by
  let G : C(I × M, Circle) := ⟨fun x => θ (F x) * (θ x.2)⁻¹, by fun_prop⟩
  have G0 : ∀ q, G (0, q) = Circle.exp (ContinuousMap.const M (0 : ℝ) q) := fun q => by
    show θ (F (0, q)) * (θ q)⁻¹ = Circle.exp 0
    rw [h0, mul_inv_cancel, Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy G _ G0
  have hL : ∀ x, Circle.exp (L x) = G x :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ G0)
  refine ⟨fun q => L (1, q) / (2 * π), by fun_prop, fun q hq => ?_, fun q => ?_⟩
  · have h1 : ∀ t, G (t, q) = 1 := fun t => by
      show θ (F (t, q)) * (θ q)⁻¹ = 1
      rw [hθ _ (hb t q hq), hθ q hq, inv_one, mul_one]
    have hc := Circle.isCoveringMap_exp.const_of_comp
      (L.continuous.comp (Continuous.prodMk_left q)) (fun s t => by
        show Circle.exp (L (s, q)) = Circle.exp (L (t, q))
        rw [hL, hL, h1, h1]) 1 0
    have h2 : L (1, q) = 0 := hc.trans (Circle.isCoveringMap_exp.liftHomotopy_zero G _ G0 q)
    simp only [h2, zero_div]
  · rw [mul_div_cancel₀ _ (by positivity), hL]
    show _ = θ q * (θ (F (1, q)) * (θ q)⁻¹)
    rw [mul_comm, inv_mul_cancel_right]

/-- **The dual domain carried by an isotopy** from one diagram to the other. -/
theorem IsDualDomain.of_homotopy {P : D'.Surface → ℤ} (hP : IsDualDomain D' θ P)
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) (e : D.Surface ≃ₜ D'.Surface) (F : C(I × M, M))
    (h0 : ∀ q, F (0, q) = q) (hb : ∀ t, ∀ q ∈ (𝓡∂ 3).boundary M, F (t, q) ∈ (𝓡∂ 3).boundary M)
    (he : ∀ z, D'.inclusion (e z) = F (1, D.inclusion z))
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper) : IsDualDomain D θ (P ∘ e) := by
  obtain ⟨k, hk, hkb, hkθ⟩ := exists_lift_of_homotopy hθ F h0 hb
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  have h1 := hf.comp e (h := F.comp ⟨fun q => (1, q), by fun_prop⟩) he
  have h2 := hg.comp e (h := F.comp ⟨fun q => (1, q), by fun_prop⟩) he
  rw [← hl, e.preimage_image] at h1
  rw [← hu, e.preimage_image] at h2
  refine IsDualDomain.mul_exp ⟨_, _, h1, h2, fun z hz => hfg (e z) ?_⟩ hk.neg
    (fun q hq => by rw [Pi.neg_apply, hkb q hq, neg_zero]) fun q => ?_
  · rwa [← hl, ← hu, ← image_union, e.injective.mem_set_image]
  · show θ q = θ (F (1, q)) * _
    rw [hkθ, Pi.neg_apply, mul_neg, Circle.exp_neg, mul_inv_cancel_right]

/-- **The dual domain carried by a smooth isotopy** from one diagram to the other. -/
theorem IsDualDomain.of_isotopy {P : D'.Surface → ℤ} (hP : IsDualDomain D' θ P)
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) (e : D.Surface ≃ₜ D'.Surface)
    {H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    (h0 : ∀ q, H 0 q = q) (he : ∀ z, D'.inclusion (e z) = H 1 (D.inclusion z))
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper) : IsDualDomain D θ (P ∘ e) := by
  refine hP.of_homotopy hθ e ⟨fun x => H x.1 x.2, hH.continuous.comp (f := fun x : I × M =>
    ((x.1 : ℝ), x.2)) (by fun_prop)⟩ (fun q => by simpa using h0 q) (fun t q hq => ?_)
    (fun z => by simpa using he z) hl hu
  rw [← ModelWithCorners.compl_interior] at hq ⊢
  exact fun h => hq ((((H t).isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).2 h)

/-- **Two diagrams with one surface and the same lower circles** have dual domains that differ by
integers locally constant off the upper circles. -/
theorem IsDualDomain.exists_sub {P : D.Surface → ℤ} {P' : D'.Surface → ℤ}
    (hP : IsDualDomain D θ P) (hP' : IsDualDomain D' θ P') (e : D.Surface ≃ₜ D'.Surface)
    (he : ∀ z, D'.inclusion (e z) = D.inclusion z)
    (hl : e '' circleSet D.lower = circleSet D'.lower) :
    ∃ k : D.Surface → ℤ, (∀ z ∉ circleSet D.upper ∪ e ⁻¹' circleSet D'.upper,
        ∀ᶠ w in 𝓝 z, k w = k z) ∧
      ∀ z ∉ circleSet D.lower ∪ circleSet D.upper ∪ e ⁻¹' circleSet D'.upper,
        P' (e z) = P z + k z := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  obtain ⟨f', g', hf', hg', hfg'⟩ := hP'
  have h1 : IsEndLift D θ (circleSet D.lower) (f' ∘ e) := by
    have := hf'.comp e (h := ContinuousMap.id M) he
    rwa [← hl, e.preimage_image] at this
  have h2 : IsEndLift D θ (e ⁻¹' circleSet D'.upper) (g' ∘ e) :=
    hg'.comp e (h := ContinuousMap.id M) he
  have hex : ∀ z, ∃ n : ℤ, z ∉ circleSet D.upper ∪ e ⁻¹' circleSet D'.upper →
      (n : ℝ) = g z - g' (e z) := fun z => by
    by_cases hz : z ∈ circleSet D.upper ∪ e ⁻¹' circleSet D'.upper
    · exact ⟨0, fun h => (h hz).elim⟩
    · obtain ⟨n, hn⟩ := exists_int_sub ((hg.2.1 z fun h => hz (Or.inl h)).trans
        (h2.2.1 z fun h => hz (Or.inr h)).symm)
      exact ⟨n, fun _ => hn.symm⟩
  choose k hk using hex
  refine ⟨k, fun z hz => ?_, fun z hz => ?_⟩
  · have ho : IsOpen (circleSet D.upper ∪ e ⁻¹' circleSet D'.upper)ᶜ :=
      ((isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed).union
      ((isClosed_iUnion_of_finite fun i => (isCompact_range
        (D'.isCurveFamily_upper.continuous i)).isClosed).preimage e.continuous)).isOpen_compl
    have hc : ContinuousOn (fun w => g w - g' (e w))
        (circleSet D.upper ∪ e ⁻¹' circleSet D'.upper)ᶜ :=
      (hg.1.mono (compl_subset_compl.2 subset_union_left)).sub
        (h2.1.mono (compl_subset_compl.2 subset_union_right))
    filter_upwards [ho.mem_nhds hz, Metric.continuousAt_iff'.1 (hc.continuousAt (ho.mem_nhds hz)) 1
      one_pos] with w hw hw1
    rw [← hk w hw, ← hk z hz, Int.dist_cast_real] at hw1
    by_contra hne
    exact absurd (Int.pairwise_one_le_dist hne) (not_le.2 hw1)
  · have hz1 : z ∉ circleSet D.lower := fun h => hz (Or.inl (Or.inl h))
    have h3 := hk z fun h => hz (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    have h4 := hfg' (e z) fun h => hz (h.elim (fun h => absurd
      (e.injective.mem_set_image.1 (hl.superset h)) hz1) Or.inr)
    have h5 := hf.eq h1 D.lower_reaches hz1
    have h6 : ((P' (e z) : ℤ) : ℝ) = (P z + k z : ℤ) := by
      rw [h4, Int.cast_add, h3, hfg z fun h => hz (Or.inl h), h5, comp_apply]
      ring
    exact_mod_cast h6

end FurtherNotions.SuturedTransfer
