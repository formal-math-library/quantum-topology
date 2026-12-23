/-
Hopf bundles from frames over a dense set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique

/-!
# Hopf bundles from frames over a dense set

A bundle of quaternion algebras over an orbifold is the one of two complex functions if this is so
over a dense set, with frames which are smooth at the other points too.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmoothAt_comp_move`: at regular points moves carry smooth
  sections to smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isHopfBy`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs

/-- Two sections which are smooth at a point, and which agree at points as near as one likes, agree
there. -/
theorem InstantonKnot.MetricBundle.IsSmoothAt.eq_of_frequently {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : InstantonKnot.MetricBundle T V} {s t : M → V} {y : M} (hs : F.IsSmoothAt s y)
    (ht : F.IsSmoothAt t y) (h : ∃ᶠ z in 𝓝 y, s z = t z) : s y = t y := by
  refine (F.turn (T.index y) y).injective (sub_eq_zero.1 ?_)
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (h.mono fun z hz => sub_eq_zero.2 (congrArg (F.turn (T.index y) z) hz))
    ((ContMDiffAt.continuousAt hs).sub (ContMDiffAt.continuousAt ht))

namespace Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- At regular points moves carry smooth sections to smooth sections. -/
theorem MetricBundle.isSmoothAt_comp_move {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {m : Move I X} {y : Cover I X}
    {s : Cover I X → V} (h : y ∈ (move m).source) (hy : y ∈ regular)
    (hs : F.cover.IsSmoothAt s (move m y)) : F.cover.IsSmoothAt (fun z => s (move m z)) y := by
  have hk := T.cover.mem_source_index y
  have h1 := ContMDiffAt.comp y
    ((InstantonKnot.MetricBundle.isSmoothAt_iff (T.mem_source_carry h hk)).1 hs)
      ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds h))
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (h1.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_regular.mem_nhds hy, (move m).open_source.mem_nhds h,
    (T.cover.isOpen_source _).mem_nhds hk] with z hz hzm hzk
  exact congrArg (fun e : V ≃ₗᵢ[ℝ] V => e (s (move m z))) (F.turn_carry ⟨hzm, .inl hz⟩ hzk).symm

/-- Two square roots of one function differ by a sign near a point where they are not zero. -/
private theorem exists_eventually_eq_mul {M : Type*} [TopologicalSpace M] {u v : M → ℂ} {y : M}
    (hu : ContinuousAt u y) (hv : ContinuousAt v y) (h : ∀ᶠ z in 𝓝 y, u z ^ 2 = v z ^ 2)
    (h0 : v y ≠ 0) : ∃ a : ℤˣ, ∀ᶠ z in 𝓝 y, u z = (a : ℤ) * v z := by
  have h2 : v y + v y ≠ 0 := by rwa [← two_mul, mul_ne_zero_iff_left two_ne_zero]
  obtain h1 | h1 := sq_eq_sq_iff_eq_or_eq_neg.1 h.self_of_nhds
  · refine ⟨1, ?_⟩
    filter_upwards [h, (hu.add hv).eventually_ne (by rwa [Pi.add_apply, h1])] with z hz hz'
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.1 hz).resolve_right fun e => hz' (by simp [e])
  · refine ⟨-1, ?_⟩
    filter_upwards [h, (hv.sub hu).eventually_ne (by rwa [Pi.sub_apply, h1, sub_neg_eq_add])]
      with z hz hz'
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.1 hz).resolve_left fun e => hz' (by simp [e])

variable {F : QuaternionBundle T} {ψ : X → ℂ × ℂ} {D : Set X} {U₀ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Hopf bundles from frames over a dense set.** -/
theorem QuaternionBundle.exists_isHopfBy (hD : Dense ((proj : Cover I X → X) ⁻¹' D))
    (hψ : ∀ y ∈ (regular : Set (Cover I X)), (ψ (proj y)).1 ≠ 0 ∧ (ψ (proj y)).2 ≠ 0)
    (hU : ∀ x ∈ D, ∀ p q, U₀ x (p * q) = U₀ x p * U₀ x q)
    (h : ∀ x : X, ∃ W r, ∃ V : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], lift x ∈ W ∧ IsRoot I ψ W r ∧
      (∀ p, ∀ y ∈ W, F.cover.IsSmoothAt (fun z => V z p) y) ∧ ∀ y ∈ W, proj y ∈ D →
        V y = (signTurn (rootSign (r y).1) (rootSign (r y).2)).trans (U₀ (proj y))) :
    ∃ U, F.IsHopfBy ψ U := by
  choose W r V hxW hr hV hVU using h
  have hmul (x : X) (p q : ℍ[ℝ]) : V x (lift x) (p * q) = V x (lift x) p * V x (lift x) q := by
    refine InstantonKnot.MetricBundle.IsSmoothAt.eq_of_frequently (hV x _ _ (hxW x))
      (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover) (hV x p _ (hxW x))
        (hV x q _ (hxW x))) ?_
    refine ((mem_closure_iff_frequently.1 (hD (lift x))).and_eventually
      ((hr x).isOpen.mem_nhds (hxW x))).mono fun z hz => ?_
    rw [hVU x z hz.2 hz.1]
    exact (congrArg _ (signTurn_map_mul _ _ p q)).trans (hU _ hz.1 _ _)
  refine ⟨fun x => (signTurn (rootSign (r x (lift x)).1) (rootSign (r x (lift x)).2)).trans
    (V x (lift x)), fun x p q => (congrArg _ (signTurn_map_mul _ _ p q)).trans (hmul x _ _),
    fun x => ⟨W x, r x, V x, hxW x, hr x, hV x, fun y hy hy' => ?_⟩⟩
  refine LinearIsometryEquiv.ext fun p => ?_
  have h1 (a b : ℤˣ) (p : ℍ[ℝ]) : p = signTurn a b (signTurn a b p) := by
    rw [signTurn_signTurn, Int.units_mul_self, Int.units_mul_self, signTurn_one]
    rfl
  obtain ⟨x', hx'⟩ : ∃ x', x' = proj y := ⟨_, rfl⟩
  rw [← hx']
  obtain rfl | hy' := hy'
  · obtain rfl : x' = x := hx'.trans (proj_lift x)
    exact congrArg (V x' (lift x')) (h1 _ _ p)
  -- the move from the chosen point over the same point
  set m := base y
  have hm : lift x' ∈ (move m).source := hx' ▸ lift_mem_source y
  have hmy : move m (lift x') = y := hx' ▸ move_base y
  have hreg : lift x' ∈ (regular : Set (Cover I X)) := (move_mem_regular_iff m hm).1 (hmy ▸ hy')
  have hc (x : X) {y : Cover I X} (hy : y ∈ W x) : ContinuousAt (r x) y :=
    (hr x).contMDiffOn.continuousOn.continuousAt ((hr x).isOpen.mem_nhds hy)
  have hcm := (move m).continuousAt hm
  have hc₀ := hc x' (hxW x')
  have hc₁ : ContinuousAt (fun z => r x (move m z)) (lift x') :=
    ContinuousAt.comp (g := r x) (hmy.symm ▸ hc x hy) hcm
  have h2 : ∀ᶠ z in 𝓝 (lift x'), z ∈ (move m).source ∧ z ∈ W x' ∧ move m z ∈ W x :=
    ((move m).open_source.eventually_mem hm).and (((hr x').isOpen.eventually_mem (hxW x')).and
      (hcm.eventually (hmy.symm ▸ (hr x).isOpen.eventually_mem hy)))
  -- the square roots differ by signs
  have h3 : (r x' (lift x')).1 ≠ 0 ∧ (r x' (lift x')).2 ≠ 0 := by
    have h3 := hψ _ hreg
    rwa [← (hr x').sq_eq (hxW x'), pow_ne_zero_iff two_ne_zero, pow_ne_zero_iff two_ne_zero] at h3
  have h4 : ∀ᶠ z in 𝓝 (lift x'), ((r x (move m z)).1 ^ 2, (r x (move m z)).2 ^ 2) =
      ((r x' z).1 ^ 2, (r x' z).2 ^ 2) := by
    filter_upwards [h2] with z hz
    rw [(hr x).sq_eq hz.2.2, (hr x').sq_eq hz.2.1, proj_move m hz.1]
  obtain ⟨a, ha⟩ := exists_eventually_eq_mul hc₁.fst hc₀.fst
    (h4.mono fun z hz => congrArg Prod.fst hz) h3.1
  obtain ⟨b, hb⟩ := exists_eventually_eq_mul hc₁.snd hc₀.snd
    (h4.mono fun z hz => congrArg Prod.snd hz) h3.2
  have h5 : ∀ᶠ z in 𝓝 (lift x'), rootSign (r x (move m z)).1 = a * rootSign (r x' z).1 ∧
      rootSign (r x (move m z)).2 = b * rootSign (r x' z).2 := by
    filter_upwards [ha, hb, hc₀.fst.eventually_ne h3.1, hc₀.snd.eventually_ne h3.2]
      with z h4 h5 h6 h7
    rw [h4, h5, rootSign_mul (.inr h6), rootSign_mul (.inr h7)]
    exact ⟨rfl, rfl⟩
  have h6 : V x y p = V x' (lift x') (signTurn a b p) := by
    rw [← hmy]
    refine InstantonKnot.MetricBundle.IsSmoothAt.eq_of_frequently (s := fun z => V x (move m z) p)
      (MetricBundle.isSmoothAt_comp_move hm hreg (hmy.symm ▸ hV x p y hy))
      (hV x' (signTurn a b p) _ (hxW x')) ?_
    refine ((mem_closure_iff_frequently.1 (hD (lift x'))).and_eventually (h2.and h5)).mono ?_
    rintro z ⟨hz, ⟨hzm, hz', hz''⟩, h6, h7⟩
    have h8 := proj_move m hzm
    rw [hVU x' z hz' hz, hVU x _ hz'' (h8.symm ▸ hz), h8, h6, h7]
    exact congrArg (U₀ (proj z)) ((signTurn_signTurn _ _ _ _ p).trans
      (congrArg₂ (signTurn · · p) (mul_comm _ a) (mul_comm _ b))).symm
  have h7 := h5.self_of_nhds
  rw [hmy] at h7
  rw [h7.1, h7.2]
  exact h6.trans (congrArg (V x' (lift x')) ((h1 _ _ _).trans (congrArg _
    ((signTurn_signTurn _ _ _ _ p).trans
      (congrArg₂ (signTurn · · p) (mul_comm _ a) (mul_comm _ b))))))

end Orbifold

end FurtherProofs
