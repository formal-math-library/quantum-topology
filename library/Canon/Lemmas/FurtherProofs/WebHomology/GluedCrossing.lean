/-
A web, the web with the spheres round two vertices glued, and the theta web.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.TightWeb.Off
import Canon.Lemmas.FurtherProofs.WebHomology.GluedOrbifold
import Canon.Lemmas.FurtherProofs.WebHomology.Theta
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverCollar

/-!
# Crossings of glued webs

A web in `N` with two vertices gives a web in `N'`, where the spheres round the vertices are glued.
Cut the disjoint union of `N'` and the theta web along such a sphere in each of them, and glue again
crosswise: this is `N`.

## Main result

* `FurtherProofs.WebHomology.exists_isFrameCrossing_of_isGluing`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Metric Topology

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

section

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [OrbifoldSpace (𝓡 3) N] [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [OrbifoldSpace (𝓡 3) M] {o : Manifold.Orientation (𝓡 3) N} {p : Manifold.Orientation (𝓡 3) M}
  {K V : Set N} {L W : Set M} {T : MetricFrame (𝓡 3) N 3} {S : MetricFrame (𝓡 3) M 3}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The projection is differentiable at the regular points. -/
private theorem IsBifold.mdifferentiableAt_proj (hN : IsBifold K V) :
    ∀ y ∈ (regular : Set (Cover (𝓡 3) N)), MDifferentiableAt (𝓡 3) (𝓡 3) proj y := fun y hy =>
  (hN.isLocalDiffeomorphAt ((hN.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)

/-- Injective maps which are local diffeomorphisms of the manifolds and of the orbifolds. -/
private theorem exists_isPositive_of_injOn [Nonempty N] (hN : IsBifold K V) (hM : IsBifold L W)
    (hT : T.IsOver o) (hS : S.IsOver p) {q : N → M} {U : Set N} (hU : IsOpen U) (hqU : InjOn q U)
    (hq : ∀ x ∈ U, Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x)
    (hq' : ∀ x ∈ U, _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x)
    (ho : ∀ x ∈ U, o.PreservesAt p q x) :
    ∃ j : OpenPartialHomeomorph N M, j.source = U ∧ ⇑j = q ∧ T.IsPositive S j := by
  obtain ⟨j, rfl, -, rfl, he⟩ := exists_openPartialHomeomorph_of_injOn hU hqU hq
  exact ⟨j, rfl, rfl, hT.isPositive_of_isLift hS hN.mdifferentiableAt_proj hM.mdifferentiableAt_proj
    (fun y _ hy => ⟨(hq' _ hy).mdifferentiableAt (by simp), ho _ hy⟩) he⟩

/-- Cone charts at vertices of two webs identify parts of the orbifolds. -/
private theorem exists_isPositive_of_isConeChart (hN : IsBifold K V) (hM : IsBifold L W)
    (hT : T.IsOver o) (hS : S.IsOver p) {b : Space → N} {c : Space → M} (hb : IsConeChart K V b)
    (hc : IsConeChart L W c) (hbo : ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o b x)
    (hco : ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt p c x)
    {f : Space → Cover (𝓡 3) N} (hf : IsConeLift b f) {g : Space → Cover (𝓡 3) M}
    (hg : IsConeLift c g) :
    ∃ j : OpenPartialHomeomorph N M, j.source = range b ∧ (∀ x, j (b x) = c x) ∧
      T.IsPositive S j := by
  let φ := hb.isOpenEmbedding.toOpenPartialHomeomorph b
  let ψ := hc.isOpenEmbedding.toOpenPartialHomeomorph c
  let j := φ.symm.trans ψ
  have hj (x : Space) : j (b x) = c x := congrArg c (φ.left_inv (mem_univ x))
  have hjs (x : Space) : b x ∈ j.source := ⟨φ.map_source (mem_univ x), mem_univ _⟩
  have hjs' : j.source = range b := by
    ext y
    refine ⟨fun hy => ⟨_, φ.right_inv hy.1⟩, ?_⟩
    rintro ⟨x, rfl⟩
    exact hjs x
  refine ⟨j, hjs', hj, hT.isPositive_of_isLift hS hN.mdifferentiableAt_proj
    hM.mdifferentiableAt_proj (fun y hy hyj => ?_) fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := hjs'.le hyj
    rw [hN.mem_regular_iff, ← hx] at hy
    have h0 : x ≠ 0 := by
      rintro rfl
      exact hy (hb.preimage_web.ge zero_mem_tripod)
    have h1 := hb.isLocalDiffeomorphOn ⟨x, h0⟩
    have h2 := hc.isLocalDiffeomorphOn ⟨x, h0⟩
    have h3 : j ∘ b = c := funext hj
    have h4 := Manifold.isLocalDiffeomorphAt_of_comp_right h1 (h3.symm ▸ h2)
    rw [← hx]
    exact ⟨h4.mdifferentiableAt (by simp), (hbo x h0).of_comp_right (h3.symm ▸ hco x h0)
      (h4.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  · obtain ⟨x, rfl⟩ := hjs'.le hy
    obtain ⟨v, rfl⟩ := surjective_vertexMap x
    have h1 := hf.isLocalDiffeomorph v
    have h2 : h1.localInverse (f v) = v := h1.localInverse_eventuallyEq_left.self_of_nhds
    have h3 : _root_.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h1.localInverse (f v) :=
      h1.localInverse_isLocalDiffeomorphAt
    rw [← hf.proj_apply v]
    refine exists_isLift_proj (g := g ∘ h1.localInverse) (hf.proj_apply v ▸ hjs _)
      (h3.comp _ _ (hg.isLocalDiffeomorph _)) ?_
    filter_upwards [h1.localInverse_eventuallyEq_right] with z hz
    have h4 : f (h1.localInverse z) = z := hz
    have h5 : proj z = b (vertexMap (h1.localInverse z)) := by rw [← hf.proj_apply, h4]
    have h6 (x : Space) : b x ∈ K ↔ c x ∈ L :=
      (Set.ext_iff.1 hb.preimage_web x).trans (Set.ext_iff.1 hc.preimage_web x).symm
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, hg.proj_apply, h5, hj]
    · rw [hN.mem_regular_iff, hM.mem_regular_iff, Function.comp_apply, hg.proj_apply, h5, h6]

/-- The glued manifold without the glued sphere and the two balls of the theta web give the first
manifold. -/
private theorem exists_equiv {N N' M : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace N'] [ChartedSpace Space N'] [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {p : Manifold.Orientation (𝓡 3) M} {K V : Set N} {K' V' : Set N'}
    {L W : Set M} {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}
    (hq : IsGluing K V K' V' b A q) {c : Bool → Space → M} (hc : IsTheta p L W A c) :
    ∃ Ψ : N' ⊕ M ≃ N, (∀ x, ‖x‖ ≤ 1 → Ψ (.inr (c false x)) = b false x) ∧
      (∀ x, ‖x‖ < 1 → Ψ (.inr (c true x)) = b true x) ∧
      (∀ x, 1 < ‖x‖ → Ψ (.inl (q (b false x))) = b false x) ∧
      (∀ x, 1 ≤ ‖x‖ → Ψ (.inl (q (b true x))) = b true x) ∧
      ∀ x ∉ ⋃ s, b s '' closedBall 0 1, Ψ (.inl (q x)) = x := by
  classical
  set D := b false '' closedBall 0 1 ∪ b true '' ball 0 1
  let Φ (x : N) : N' ⊕ M := if x ∈ b false '' closedBall 0 1 then
      .inr (c false (Function.invFun (b false) x)) else if x ∈ b true '' ball 0 1 then
        .inr (c true (Function.invFun (b true) x)) else .inl (q x)
  have hi (s : Bool) (x : Space) : Function.invFun (b s) (b s x) = x :=
    Function.leftInverse_invFun (hq.injective s) x
  have h1 (x : Space) (hx : ‖x‖ ≤ 1) : Φ (b false x) = .inr (c false x) := by
    simp only [Φ, if_pos (mem_image_of_mem (b false) (mem_closedBall_zero_iff.2 hx)), hi]
  have h2 (x : Space) (hx : ‖x‖ < 1) : Φ (b true x) = .inr (c true x) := by
    have h3 : b true x ∉ b false '' closedBall 0 1 := fun ⟨y, _, hy⟩ => hq.ne y x hy
    simp only [Φ, if_neg h3, if_pos (mem_image_of_mem (b true) (mem_ball_zero_iff.2 hx)), hi]
  have h3 (x : N) (hx : x ∉ D) : Φ x = .inl (q x) := by
    simp only [Φ, if_neg fun h => hx (.inl h), if_neg fun h => hx (.inr h)]
  have hcases (x : N) : (∃ z, ‖z‖ ≤ 1 ∧ b false z = x) ∨ (∃ z, ‖z‖ < 1 ∧ b true z = x) ∨ x ∉ D := by
    by_cases hx : x ∈ D
    · obtain ⟨z, hz, hx⟩ | ⟨z, hz, hx⟩ := hx
      · exact .inl ⟨z, mem_closedBall_zero_iff.1 hz, hx⟩
      · exact .inr (.inl ⟨z, mem_ball_zero_iff.1 hz, hx⟩)
    · exact .inr (.inr hx)
  have hf {z : Space} : b false z ∉ D ↔ 1 < ‖z‖ := by
    rw [mem_union, not_or, (hq.injective false).mem_set_image, mem_closedBall_zero_iff, not_le]
    exact and_iff_left fun ⟨y, _, hy⟩ => hq.ne z y hy.symm
  have ht {z : Space} : b true z ∉ D ↔ 1 ≤ ‖z‖ := by
    rw [mem_union, not_or, (hq.injective true).mem_set_image, mem_ball_zero_iff, not_lt]
    exact and_iff_right fun ⟨y, _, hy⟩ => hq.ne y z hy
  have hO {x : N} (hx : x ∉ D) : x ∈ outside b := fun h => by
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 h
    have hz := mem_closedBall_zero_iff.1 hz
    cases s
    · linarith [hf.1 hx]
    · linarith [ht.1 hx]
  have hc0 {z w : Space} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) : c false z ≠ c true w := fun h => by
    obtain ⟨h0, rfl⟩ := (hc.eq_iff z w).1 h
    rw [norm_turn] at hw
    exact hw.not_ge ((one_le_inv₀ (norm_pos_iff.2 h0)).2 hz)
  have hinj : Function.Injective Φ := fun x y e => by
    obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hx := hcases x <;>
      obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | hy := hcases y
    · rw [h1 z hz, h1 w hw] at e
      rw [(hc.isConeChart false).isOpenEmbedding.injective (Sum.inr_injective e)]
    · rw [h1 z hz, h2 w hw] at e
      exact absurd (Sum.inr_injective e) (hc0 hz hw)
    · rw [h1 z hz, h3 y hy] at e
      exact absurd e Sum.inr_ne_inl
    · rw [h2 z hz, h1 w hw] at e
      exact absurd (Sum.inr_injective e).symm (hc0 hw hz)
    · rw [h2 z hz, h2 w hw] at e
      rw [(hc.isConeChart true).isOpenEmbedding.injective (Sum.inr_injective e)]
    · rw [h2 z hz, h3 y hy] at e
      exact absurd e Sum.inr_ne_inl
    · rw [h3 x hx, h1 w hw] at e
      exact absurd e Sum.inl_ne_inr
    · rw [h3 x hx, h2 w hw] at e
      exact absurd e Sum.inl_ne_inr
    · rw [h3 x hx, h3 y hy] at e
      obtain h | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        (hq.eq_iff x (hO hx) y (hO hy)).1 (Sum.inl_injective e)
      · exact h
      · have h4 := ht.1 hy
        rw [norm_turn] at h4
        exact absurd (inv_lt_one_of_one_lt₀ (hf.1 hx)) h4.not_gt
      · have h4 := ht.1 hx
        rw [norm_turn] at h4
        exact absurd (inv_lt_one_of_one_lt₀ (hf.1 hy)) h4.not_gt
  have hsurj : Function.Surjective Φ := fun y => by
    obtain y | y := y
    · obtain ⟨x, hx, rfl⟩ := hq.image_outside.ge (mem_univ y)
      obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hx' := hcases x
      · have h4 := (hq.mem_outside_iff _ _).1 hx
        have h5 : b true (turn A z) ∉ D := by
          rw [ht, norm_turn]
          exact (one_le_inv₀ (one_half_pos.trans h4)).2 hz
        exact ⟨_, (h3 _ h5).trans (congrArg _ (hq.map_turn ⟨h4, hz.trans_lt one_lt_two⟩))⟩
      · have h4 := (hq.mem_outside_iff _ _).1 hx
        have h5 : b false (turn A.symm z) ∉ D := by
          rw [hf, norm_turn]
          exact (one_lt_inv₀ (one_half_pos.trans h4)).2 hz
        refine ⟨_, (h3 _ h5).trans (congrArg _ ?_)⟩
        rw [← hq.map_turn (norm_turn_mem ⟨h4, hz.trans one_lt_two⟩),
          turn_turn_symm A (norm_pos_iff.1 (one_half_pos.trans h4))]
      · exact ⟨x, h3 x hx'⟩
    · obtain ⟨s, x, rfl⟩ := hc.exists_eq y
      cases s
      · obtain hx | hx := le_or_gt ‖x‖ 1
        · exact ⟨_, h1 x hx⟩
        · refine ⟨_, (h2 (turn A x) ?_).trans (congrArg _ ((hc.eq_iff x _).2 ⟨?_, rfl⟩).symm)⟩
          · rw [norm_turn]
            exact inv_lt_one_of_one_lt₀ hx
          · exact norm_pos_iff.1 (one_pos.trans hx)
      · obtain hx | hx := lt_or_ge ‖x‖ 1
        · exact ⟨_, h2 x hx⟩
        · have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hx)
          refine ⟨_, (h1 (turn A.symm x) ?_).trans (congrArg _ ((hc.eq_iff _ x).2
            ⟨fun h4 => ?_, turn_turn_symm A h0⟩))⟩
          · rw [norm_turn]
            exact inv_le_one_of_one_le₀ hx
          · have h5 := norm_turn A.symm x
            rw [h4, norm_zero, zero_eq_inv, eq_comm, norm_eq_zero] at h5
            exact h0 h5
  let Ψ := (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm
  have hΨ (x : N) : Ψ (Φ x) = x := Equiv.ofBijective_symm_apply_apply Φ _ x
  have h4 (x : N) (hx : x ∉ D) : Ψ (.inl (q x)) = x := h3 x hx ▸ hΨ x
  exact ⟨Ψ, fun x hx => h1 x hx ▸ hΨ _, fun x hx => h2 x hx ▸ hΨ _, fun x hx => h4 _ (hf.2 hx),
    fun x hx => h4 _ (ht.2 hx), fun x hx => h4 x fun h => hx (mem_iUnion.2 (h.elim
      (fun h => ⟨false, h⟩) fun h => ⟨true, image_mono ball_subset_closedBall h⟩))⟩

end

/-- **Crossings of glued webs.**  The first collar `u false` lies in the glued web, the second one
in the theta web. -/
theorem exists_isFrameCrossing_of_isGluing {N N' M : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N]
    [TopologicalSpace N'] [T2Space N'] [CompactSpace N'] [ChartedSpace Space N']
    [IsManifold (𝓡 3) ∞ N'] [OrbifoldSpace (𝓡 3) N'] [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [OrbifoldSpace (𝓡 3) M]
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    {p : Manifold.Orientation (𝓡 3) M} {K V : Set N} {K' V' : Set N'} {L W : Set M}
    (hN : IsBifold K V) (hN' : IsBifold K' V') (hM : IsBifold L W) {b : Bool → Space → N}
    {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'} (hq : IsGluing K V K' V' b A q)
    (hb : ∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x)
    (hqo : ∀ x ∈ outside b, o.PreservesAt o' q x)
    (hq' : ∀ x ∈ outside b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s))
    {c : Bool → Space → M} (hc : IsTheta p L W A c) {g : Bool → Space → Cover (𝓡 3) M}
    (hg : ∀ s, IsConeLift (c s) (g s))
    {T' : MetricFrame (𝓡 3) N' 3} (F' : QuaternionBundle T') (hT' : T'.IsOver o')
    {S : MetricFrame (𝓡 3) M 3} (P : QuaternionBundle S) (hS : S.IsOver p) :
    ∃ (TS : MetricFrame (𝓡 2) Turnover 2) (G : QuaternionBundle TS) (Y : Type)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y) (_ : OrbifoldSpace (𝓡 3) Y)
      (T₀ : MetricFrame (𝓡 3) Y 3) (F₀ : QuaternionBundle T₀) (T : MetricFrame (𝓡 3) N 3)
      (u : Bool → OpenPartialHomeomorph (ℝ × Turnover) Y)
      (v : Bool → OpenPartialHomeomorph (ℝ × Turnover) N) (Ψ : Y ≃ N)
      (i : OpenPartialHomeomorph N' Y) (j : OpenPartialHomeomorph M Y),
      (∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
        G.cylinder.IsTwistedAt z) ∧ T.IsOver o ∧ Join.IsFrameCrossing TS T₀ T u v Ψ ∧
      i.source = univ ∧ j.source = univ ∧ j.target = i.targetᶜ ∧
      F'.AgreesAlong F₀.toMetricBundle i ∧ P.AgreesAlong F₀.toMetricBundle j ∧
      (∀ z, ∃ y ∉ V', u false z = i y) ∧ (∀ z, ∃ y ∉ W, u true z = j y) ∧
      (∀ x ∉ ⋃ s, b s '' closedBall 0 1, Ψ (i (q x)) = x) ∧
      (∀ s, ∀ x ∈ ball (0 : Space) 1, Ψ (j (c s x)) = b s x) ∧
      (∃ ξ : Turnover → ℍ[ℝ], G.IsSmooth ξ ∧ ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) ∧
      ∃ ρ : ℝ → ℝ, StrictMono ρ ∧ Continuous ρ ∧ ρ 0 = 1 ∧ (∀ t, ρ t ∈ Ioo (1 / 2 : ℝ) 2) ∧
        (∀ t s, u false (t, s) = i (q (b false (ρ t • s.point)))) ∧
        ∀ t s, u true (t, s) = j (c false (ρ t • s.point)) := by
  obtain ⟨TS, G, hG, hξ, hw⟩ := Turnover.exists_isTwistedAt
  obtain ⟨T, hT⟩ := hN.exists_isOver o
  have : Nonempty N := ⟨b false 0⟩
  have : Nonempty N' := ⟨q (b false 0)⟩
  have : Nonempty M := ⟨c false 0⟩
  -- the radii of the spheres
  let ρ (t : ℝ) : ℝ := 1 + Real.arctan t / Real.pi
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have hρ1 (t : ℝ) : ρ t ∈ Ioo (1 / 2 : ℝ) 2 := by
    have h1 : -(1 / 2) < Real.arctan t / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith [Real.neg_pi_div_two_lt_arctan t]
    have h2 : Real.arctan t / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [Real.arctan_lt_pi_div_two t]
    constructor <;> simp only [ρ] <;> linarith
  have hρ' (t : ℝ) : 0 < ρ t ∧ 0 < deriv ρ t := by
    refine ⟨one_half_pos.trans (hρ1 t).1, ?_⟩
    rw [(((Real.hasDerivAt_arctan t).div_const Real.pi).const_add 1).deriv]
    positivity
  have hρ0 (t : ℝ) : 1 < ρ t ↔ 0 < t := by
    rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right Real.pi_pos, Real.arctan_pos]
  have hn (t : ℝ) (s : Turnover) : ‖ρ t • s.point‖ = ρ t := by
    rw [norm_smul, s.norm_point, mul_one, Real.norm_of_nonneg (hρ' t).1.le]
  -- the collars and the identifications of parts
  obtain ⟨w, hws, hw1, hwp⟩ := hw hN hT (hq.isConeChart false) (hb false) (hf false) hρ hρ'
  obtain ⟨w', hws', hw1', hwp'⟩ := hw hM hS (hc.isConeChart false)
    (fun x hx => hc.preservesAt false hx) (hg false) hρ hρ'
  choose β hβs hβ hβp using fun s => exists_isPositive_of_isConeChart hM hN hS hT (hc.isConeChart s)
    (hq.isConeChart s) (fun x hx => hc.preservesAt s hx) (hb s) (hg s) (hf s)
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_equiv hq hc
  obtain ⟨Q, hQs, rfl, hQp⟩ := exists_isPositive_of_injOn hN hN' hT hT'
    (U := b false '' {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2})
    ((hq.isConeChart false).isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage continuous_norm))
    (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
      obtain h | ⟨x, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := (hq.eq_iff _ ((hq.mem_outside_iff _ _).2 hz.1) _
        ((hq.mem_outside_iff _ _).2 hz'.1)).1 e
      exacts [h, absurd h (hq.ne _ _), absurd h (hq.ne _ _)])
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hq' _ ((hq.mem_outside_iff _ _).2 hz.1))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hq.isLocalDiffeomorphOn ⟨_, (hq.mem_outside_iff _ _).2 hz.1⟩)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hqo _ ((hq.mem_outside_iff _ _).2 hz.1))
  have hU₁ : (⋃ s, b s '' closedBall 0 1)ᶜ ⊆ outside b := compl_subset_compl.2 (iUnion_mono fun s =>
    image_mono (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨Q', hQs', hQ', hQp'⟩ := exists_isPositive_of_injOn hN hN' hT hT'
    (U := (⋃ s, b s '' closedBall 0 1)ᶜ) (isClosed_iUnion_of_finite fun s =>
      ((isCompact_closedBall _ _).image
        (hq.isConeChart s).isOpenEmbedding.continuous).isClosed).isOpen_compl
    (fun x hx y hy e => (h5 x hx).symm.trans ((congrArg (fun y => Ψ (.inl y)) e).trans (h5 y hy)))
    (fun x hx => hq' x (hU₁ hx))
    (fun x hx => hq.isLocalDiffeomorphOn ⟨x, hU₁ hx⟩) fun x hx => hqo x (hU₁ hx)
  let i := Piece.left N' M
  let j := Piece.right N' M
  obtain ⟨O₀, T₀, F₀, hi, hj⟩ := QuaternionBundle.exists_agreesAlong_union (F := F') (F' := P)
    (a := i) (a' := j) (fun _ => mem_univ _) (fun _ => mem_univ _) range_inl_union_range_inr
    (.of_forall fun x hx => absurd hx.2 fun ⟨y, hy⟩ => Sum.inl_ne_inr hy)
  -- values
  have ht (t : ℝ) (s : Turnover) : ‖ρ t • s.point‖ ∈ Ioo (1 / 2 : ℝ) 2 := (hn t s).symm ▸ hρ1 t
  have ht0 (t : ℝ) (s : Turnover) : ρ t • s.point ≠ 0 := ne_zero_of_norm_mem (ht t s)
  have hcc {x : Space} (hx : x ≠ 0) : c false x = c true (turn A x) := (hc.eq_iff x _).2 ⟨hx, rfl⟩
  have hβ' (t : ℝ) (s : Turnover) : β true (w' (t, s)) = b true (turn A (ρ t • s.point)) := by
    rw [hw1', hcc (ht0 t s), hβ]
  let u : Bool → OpenPartialHomeomorph (ℝ × Turnover) (N' ⊕ M) :=
    fun s => Bool.rec ((w.trans Q).trans i) (w'.trans j) s
  let v : Bool → OpenPartialHomeomorph (ℝ × Turnover) N := fun s => Bool.rec (w'.trans (β true)) w s
  have hu (t : ℝ) (s : Turnover) : u false (t, s) = .inl (Q (b false (ρ t • s.point))) :=
    congrArg (fun x => Sum.inl (Q x)) (hw1 t s)
  have hu' (t : ℝ) (s : Turnover) : u true (t, s) = .inr (c false (ρ t • s.point)) :=
    congrArg Sum.inr (hw1' t s)
  have hQ (z : ℝ × Turnover) : w z ∈ Q.source :=
    hQs.ge ((hw1 z.1 z.2).symm ▸ mem_image_of_mem _ (ht z.1 z.2))
  have hβ1 (z : ℝ × Turnover) : w' z ∈ (β true).source :=
    (hβs true).ge ((hw1' z.1 z.2).trans (hcc (ht0 z.1 z.2)) ▸ mem_range_self _)
  have hpair : Join.IsPair u := by
    refine ⟨fun s => ?_, disjoint_left.2 fun y hy hy' => ?_⟩
    · cases s
      · exact eq_univ_of_forall fun z => ⟨⟨hws.ge (mem_univ z), hQ z⟩, mem_univ _⟩
      · exact eq_univ_of_forall fun z => ⟨hws'.ge (mem_univ z), mem_univ _⟩
    · obtain ⟨x, rfl⟩ := hy.1
      obtain ⟨z, hz⟩ := hy'.1
      exact Sum.inr_ne_inl hz
  have hpair' : Join.IsPair v := by
    refine ⟨fun s => ?_, disjoint_left.2 fun y hy hy' => ?_⟩
    · cases s
      · exact eq_univ_of_forall fun z => ⟨hws'.ge (mem_univ z), hβ1 z⟩
      · exact hws
    · have h4 : β true (w' (w'.symm ((β true).symm y))) = y := (w'.trans (β true)).right_inv hy
      have h5 : w (w.symm y) = y := w.right_inv hy'
      rw [hβ'] at h4
      rw [hw1] at h5
      exact hq.ne _ _ (h5.trans h4.symm)
  refine ⟨TS, G, N' ⊕ M, inferInstance, inferInstance, inferInstance, O₀, T₀, F₀, T, u, v, Ψ, i, j,
    hG, hT, ⟨hpair, hpair', fun s t x h => ?_, fun s t x h => ?_, fun s => ?_, fun s => ?_,
      fun y hy => ?_⟩, rfl, rfl, compl_range_inl.symm, hi, hj, fun z => ⟨_, ?_, hu z.1 z.2⟩,
      fun z => ⟨_, ?_, hu' z.1 z.2⟩, h5, fun s x hx => ?_, hξ, ρ,
      strictMono_of_deriv_pos fun t => (hρ' t).2, hρ.continuous, by simp [ρ], hρ1, hu, hu'⟩
  · have h6 : ρ t ≤ 1 := not_lt.1 fun h6 => h.not_gt ((hρ0 t).1 h6)
    cases s
    · rw [hu, ← hq.map_turn (ht t x)]
      exact (h4 _ (by rw [norm_turn, hn]; exact (one_le_inv₀ (hρ' t).1).2 h6)).trans (hβ' t x).symm
    · rw [hu']
      exact (h1 _ ((hn t x).trans_le h6)).trans (hw1 t x).symm
  · cases s
    · rw [hu]
      exact (h3 _ ((hn t x).symm ▸ (hρ0 t).2 h)).trans (hw1 t x).symm
    · rw [hu', hcc (ht0 t x)]
      exact (h2 _ (by rw [norm_turn, hn]; exact inv_lt_one_of_one_lt₀ ((hρ0 t).2 h))).trans
        (hβ' t x).symm
  · cases s
    · exact (hwp.trans hQp).trans hi.isPositive
    · exact hwp'.trans hj.isPositive
  · cases s
    · exact hwp'.trans (hβp true)
    · exact hwp
  · have hΨ {z : N' ⊕ M} {x : N} (hz : Ψ z = x) (hx : x = Ψ y) : y = z :=
      Ψ.injective (hx.symm.trans hz.symm)
    by_cases hx : Ψ y ∈ ⋃ s, b s '' closedBall 0 1
    · obtain ⟨s, z, hz, hzy⟩ := mem_iUnion.1 hx
      have h0 (x : Space) : ρ 0 • x = x := by simp [ρ]
      have hp {x : Space} (hx : ‖x‖ = 1) : ∃ t : Turnover, t.point = x :=
        ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
      obtain hz1 | hz1 := (mem_closedBall_zero_iff.1 hz).lt_or_eq
      · have h6 (x : Space) (hx : ‖x‖ < 1) : Ψ (.inr (c s x)) = b s x := by
          cases s
          exacts [h1 x hx.le, h2 x hx]
        obtain rfl := hΨ (h6 z hz1) hzy
        refine ⟨j.symm.trans (β s), ⟨mem_range_self _, (hβs s).ge (mem_range_self z)⟩, ?_,
          hj.isPositive.symm.trans (hβp s)⟩
        filter_upwards [(isOpenMap_inr.comp
          (hc.isConeChart s).isOpenEmbedding.isOpenMap).image_mem_nhds
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1))]
        rintro _ ⟨x, hx, rfl⟩
        exact (hβ s x).trans (h6 x (mem_ball_zero_iff.1 hx)).symm
      · cases s
        · obtain ⟨t, rfl⟩ := hp hz1
          refine absurd ?_ (hy true t)
          rw [hu', h0, hΨ (h1 _ hz1.le) hzy]
        · obtain ⟨t, ht'⟩ := hp (x := turn A.symm z) (by rw [norm_turn, hz1, inv_one])
          refine absurd ?_ (hy false t)
          rw [hu, ← hq.map_turn (ht _ _), h0, ht',
            turn_turn_symm A (norm_pos_iff.1 (hz1.symm ▸ one_pos)), hΨ (h4 z hz1.ge) hzy]
    · obtain ⟨x, hxy⟩ : ∃ x, x = Ψ y := ⟨_, rfl⟩
      rw [← hxy] at hx
      obtain rfl := hΨ (h5 x hx) hxy
      have h6 : (.inl (Q x) : N' ⊕ M) ∈ (i.symm.trans Q'.symm).source :=
        ⟨mem_range_self _, hQ' ▸ Q'.map_source (hQs'.ge hx)⟩
      refine ⟨i.symm.trans Q'.symm, h6, ?_, hi.isPositive.symm.trans hQp'.symm⟩
      filter_upwards [(i.symm.trans Q'.symm).open_source.mem_nhds h6]
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      have h7 : Q (Q'.symm z) = z := hQ' ▸ Q'.right_inv hz
      exact (h5 _ (hQs'.le (Q'.map_target hz))).symm.trans (congrArg (fun z => Ψ (.inl z)) h7)
  · rw [hq.mem_vertices _ ((hq.mem_outside_iff _ _).2 (ht z.1 z.2).1)]
    exact fun h => ht0 z.1 z.2 ((hq.isConeChart false).preimage_vertices.le h)
  · exact fun h => ht0 z.1 z.2 ((hc.isConeChart false).preimage_vertices.le h)
  · cases s
    · exact h1 x (mem_ball_zero_iff.1 hx).le
    · exact h2 x (mem_ball_zero_iff.1 hx)

end FurtherProofs.WebHomology
