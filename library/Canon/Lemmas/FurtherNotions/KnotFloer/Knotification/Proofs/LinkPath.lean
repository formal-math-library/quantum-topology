/-
Paths on a link, and the shadows of its arcs in any parametrisation.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.SideLift
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FingerShadows
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.ShadowReparam

/-!
# Paths on a link

An injective path on a link runs on one component, forwards or backwards.  So a homotopy from a path
on a surface to it is a shadow of an arc of the component.

## Main definitions

* `FurtherNotions.KnotFloer.IsShadow K A W B F`: a square from a path on a surface to one on a link.
* `FurtherNotions.KnotFloer.HasArc L A W e C c x y`: an arc of a component with a shadow.

## Main results

* `FurtherNotions.KnotFloer.exists_parameter`: the parameters of a path on a link.
* `FurtherNotions.KnotFloer.HasArc.exists_isShadow`, `FurtherNotions.KnotFloer.IsShadow.exists_hasArc`: the
  shadows on a link and those of the arcs of its components.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff Real

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Canon.ClosedOrientedManifold 3} {l n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {L' : Knot.Link (𝓡 3) N.carrier l} {Γ : ℝ → N.carrier}

/-- A connected set of points of a link lies on one component. -/
theorem subset_range_of_isPreconnected {S : Set N.carrier} (hS : IsPreconnected S)
    (hL : S ⊆ L'.carrier) {j : Fin l} {x : N.carrier} (hx : x ∈ S) (hj : x ∈ range (L' j)) :
    S ⊆ range (L' j) := by
  have hc : ∀ c, IsClosed (range (L' c)) := fun c => by
    rw [← L'.range_toCircle]
    exact (isCompact_range (L'.isSmoothEmbedding_toCircle c).isEmbedding.continuous).isClosed
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS _ (⋃ c : {c // c ≠ j}, range (L' c))
    (hc j) (isClosed_iUnion_of_finite fun c => hc c) (fun y hy => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (hL hy)
    by_cases h : c = j
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (mem_iUnion.2 ⟨⟨c, h⟩, hc⟩)
  · refine eq_empty_of_forall_notMem fun y ⟨_, ⟨s, hs⟩, hy⟩ => ?_
    obtain ⟨⟨c, hc⟩, t, rfl⟩ := mem_iUnion.1 hy
    exact hc (L'.injective hs).1.symm
  · obtain ⟨⟨c, hc⟩, t, ht⟩ := mem_iUnion.1 (h hx)
    obtain ⟨s, rfl⟩ := hj
    exact hc (L'.injective ht).1

/-- **A path on a link** has continuous parameters. -/
theorem exists_parameter (hΓ : ContinuousOn Γ (Icc 0 1)) (hm : MapsTo Γ (Icc 0 1) L'.carrier) :
    ∃ (j : Fin l) (ψ : ℝ → ℝ), ContinuousOn ψ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, L' j (ψ s) = Γ s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hm h0)
  have h1 := subset_range_of_isPreconnected (isPreconnected_Icc.image Γ hΓ) (image_subset_iff.2 hm)
    (mem_image_of_mem Γ h0) hj
  rw [← L'.range_toCircle] at h1
  obtain ⟨ψ, hψ, hψΓ⟩ := FloerTheory.NegativeDefinite.exists_sideLift
    (L'.isSmoothEmbedding_toCircle j).isEmbedding hΓ fun s hs => h1 (mem_image_of_mem Γ hs)
  exact ⟨j, ψ, hψ, fun s hs => (L'.toCircle_exp j _).symm.trans (hψΓ s hs)⟩

/-- **The direction of a path on a link**, seen in another manifold. -/
theorem strictMonoOn_parameter {i : N.carrier → M} {j : Fin l} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) (hψi : InjOn ψ (Icc 0 1)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {c : Fin n} {α : ℝ → ℝ} (hα : ContinuousAt α s₀) (hα' : ∀ᶠ s in 𝓝[>] s₀, α s₀ < α s)
    (hi : ∀ᶠ s in 𝓝 s₀, i (L' j (ψ s)) = L c (α s)) {c' : Fin n} {φ : ℝ → ℝ}
    (hφ : 0 < deriv φ (ψ s₀)) (hφ' : ∀ᶠ t in 𝓝 (ψ s₀), i (L' j t) = L c' (φ t)) :
    StrictMonoOn ψ (Icc 0 1) := by
  refine (hψ.strictMonoOn_of_injOn_Icc' zero_le_one hψi).resolve_right fun hanti => ?_
  have hψ0 : ContinuousAt ψ s₀ := hψ.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
  have hφd := differentiableAt_of_deriv_ne_zero hφ.ne'
  -- the two parameters differ by a constant
  have h1 : ∀ᶠ s in 𝓝 s₀, ∃ k : ℤ, α s - φ (ψ s) = k * (2 * π) := by
    filter_upwards [hi, hψ0.eventually hφ'] with s hs hs'
    exact (L.injective (hs.symm.trans hs')).2
  have h2 : ∀ᶠ s in 𝓝 s₀, α s - φ (ψ s) = α s₀ - φ (ψ s₀) := by
    obtain ⟨k₀, hk₀⟩ := h1.self_of_nhds
    have h3 : ContinuousAt (fun s => α s - φ (ψ s)) s₀ := hα.sub (hφd.continuousAt.comp hψ0)
    filter_upwards [h1, h3.eventually (ball_mem_nhds _ Real.two_pi_pos)] with s ⟨k, hk⟩ hs
    rw [Real.dist_eq, hk, hk₀, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at hs
    have hkk : |k - k₀| < 1 := by exact_mod_cast hs
    rw [hk, hk₀, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hkk)]
  -- so the parameter grows to the right
  have h3 : ∀ᶠ s in 𝓝[>] s₀, ψ s < ψ s₀ := by
    filter_upwards [Ioo_mem_nhdsGT hs₀.2] with s hs
    exact hanti ⟨hs₀.1.le, hs₀.2.le⟩ ⟨(hs₀.1.trans hs.1).le, hs.2.le⟩ hs.1
  have h4 : Tendsto ψ (𝓝[>] s₀) (𝓝[≠] ψ s₀) := tendsto_nhdsWithin_iff.2
    ⟨hψ0.mono_left nhdsWithin_le_nhds, h3.mono fun s hs => hs.ne⟩
  have h5 : ∀ᶠ x in 𝓝[≠] ψ s₀, 0 < slope φ (ψ s₀) x :=
    (hasDerivAt_iff_tendsto_slope.1 hφd.hasDerivAt).eventually (lt_mem_nhds hφ)
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := (h3.and (hα'.and ((h2.filter_mono nhdsWithin_le_nhds).and
    (h4.eventually h5)))).exists
  rw [slope_def_field] at hs3
  rcases div_pos_iff.1 hs3 with h | h <;> linarith [h.1, h.2]

/-- The square `F` is a *shadow* of an arc of the link `K`: a homotopy with fixed ends, inside `A`,
from a path in the set `B` of a surface to an injective path on `K`, off `K` but for this path and
the ends.  The arc is in `W` but for its ends. -/
structure IsShadow {X : Type*} [TopologicalSpace X] (K A W B : Set X) (F : ℝ × ℝ → X) : Prop where
  continuousOn : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1)
  start_mem : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) ∈ B
  stop_mem : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 1) ∈ K
  stop_mem_interior : ∀ s ∈ Ioo (0 : ℝ) 1, F (s, 1) ∈ W
  injOn : InjOn (fun s => F (s, 1)) (Icc 0 1)
  left_eq : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = F (0, 1)
  right_eq : ∀ t ∈ Icc (0 : ℝ) 1, F (1, t) = F (1, 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∈ A
  notMem : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, F (s, t) ∉ K

/-- The component `c` of the link has an arc from `x` to `y`, in `W` but for its ends, with a shadow
in `A` off the set `C` of the surface and off the other components. -/
def HasArc {S : Type*} [TopologicalSpace S] (L : Knot.Link (𝓡 3) N.carrier l) (A W : Set N.carrier)
    (e : S → N.carrier) (C : Set S) (c : Fin l) (x y : N.carrier) : Prop :=
  ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle c (Circle.exp θ) = x ∧ L.toCircle c (Circle.exp θ') = y ∧
    (∀ s ∈ Ioo θ θ', L.toCircle c (Circle.exp s) ∈ W) ∧
    HasShadow (L.toCircle c) (A ∩ offOthers L c) e C θ θ'

/-- An arc of a component has a shadow on the link. -/
theorem HasArc.exists_isShadow {S : Type*} [TopologicalSpace S] {A W : Set N.carrier}
    {e : S → N.carrier} {C : Set S} {c : Fin l} {x y : N.carrier} (h : HasArc L' A W e C c x y)
    (hx : x ∉ W) (hxy : x ≠ y) :
    ∃ F, ∃ θ θ' : ℝ, IsShadow L'.carrier A W (e '' Cᶜ) F ∧ θ < θ' ∧ F (0, 1) = x ∧ F (1, 1) = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, F (s, 1) = L' c ((1 - s) * θ + s * θ')) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∈ offOthers L' c := by
  obtain ⟨θ, θ', hθ, rfl, rfl, hW, σ, F, -, hF, hσ, hedge, hends, hA, hoff⟩ := h
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 1) = L' c ((1 - s) * θ + s * θ') := fun s hs =>
    (hedge s hs).2.trans (L'.toCircle_exp c _)
  have hθ' : θ' < θ + 2 * π := by
    have h2 : Circle.exp (θ + 2 * π) = Circle.exp θ := Circle.periodic_exp θ
    by_contra! h3
    rcases h3.eq_or_lt with h3 | h3
    · exact hxy (by rw [← h3, h2])
    · exact hx (h2 ▸ hW _ ⟨by linarith [Real.two_pi_pos], h3⟩)
  refine ⟨F, θ, θ', ⟨hF, fun s hs => ⟨σ s, hσ s hs, (hedge s hs).1.symm⟩,
    fun s hs => h1 s hs ▸ mem_iUnion.2 ⟨c, mem_range_self _⟩, fun s hs => ?_, ?_,
    fun t ht => (hends t ht).1.trans (hends 1 (by simp)).1.symm,
    fun t ht => (hends t ht).2.trans (hends 1 (by simp)).2.symm,
    fun s hs t ht => (hA _ ⟨hs, ht⟩).1, fun s hs t ht h => ?_⟩, hθ, (hends 1 (by simp)).1,
    (hends 1 (by simp)).2, h1, fun s hs t ht => (hA _ ⟨hs, ht⟩).2⟩
  · rw [(hedge s (Ioo_subset_Icc_self hs)).2]
    exact hW _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  · exact (injOn_lineMap L' c hθ hθ').congr fun s hs => (h1 s hs).symm
  · obtain ⟨m, hm⟩ := mem_iUnion.1 h
    rw [← L'.range_toCircle] at hm
    by_cases hmc : m = c
    · exact hoff s hs t ht (hmc ▸ hm)
    · exact (hA _ ⟨Ioo_subset_Icc_self hs, Ico_subset_Icc_self ht⟩).2 m hmc hm

/-- **A shadow on a link** is that of an arc of a component, if it runs forwards at one point. -/
theorem IsShadow.exists_hasArc {i : N.carrier → M} {S : Type*} [TopologicalSpace S]
    {A W : Set N.carrier} {e : S → N.carrier} (he : IsEmbedding e) {C : Set S}
    {F : ℝ × ℝ → N.carrier} (hF : IsShadow L'.carrier A W (e '' Cᶜ) F) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {c : Fin n} {α : ℝ → ℝ} (hα : ContinuousAt α s₀)
    (hα' : ∀ᶠ s in 𝓝[>] s₀, α s₀ < α s) (hi : ∀ᶠ s in 𝓝 s₀, i (F (s, 1)) = L c (α s))
    (hdir : ∀ j t, L' j t = F (s₀, 1) → ∃ (c' : Fin n) (φ : ℝ → ℝ),
      0 < deriv φ t ∧ ∀ᶠ u in 𝓝 t, i (L' j u) = L c' (φ u)) :
    ∃ j, HasArc L' A W e C j (F (0, 1)) (F (1, 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, ψ, hψ, hψF⟩ := exists_parameter (L' := L') (Γ := fun s => F (s, 1))
    (hF.continuousOn.comp (by fun_prop) fun s hs => ⟨hs, h1⟩) hF.stop_mem
  have hψi : InjOn ψ (Icc 0 1) := fun s hs t ht h => hF.injOn hs ht
    ((hψF s hs).symm.trans ((congrArg (L' j) h).trans (hψF t ht)))
  obtain ⟨c', φ, hφ, hφ'⟩ := hdir j (ψ s₀) (hψF s₀ (Ioo_subset_Icc_self hs₀))
  have hm : StrictMonoOn ψ (Icc 0 1) := by
    refine strictMonoOn_parameter (c := c) hψ hψi hs₀ hα hα' ?_ hφ hφ'
    filter_upwards [hi, Icc_mem_nhds hs₀.1 hs₀.2] with s hs hs'
    rw [hψF s hs', hs]
  have hon : ∀ s ∈ Icc (0 : ℝ) 1, L'.toCircle j (Circle.exp (ψ s)) = F (s, 1) := fun s hs =>
    (L'.toCircle_exp j _).trans (hψF s hs)
  have hothers : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 1) ∈ offOthers L' j := fun s hs m hm h => by
    rw [L'.range_toCircle, ← hψF s hs] at h
    obtain ⟨t, ht⟩ := h
    exact hm (L'.injective ht).1
  -- the path on the surface
  obtain ⟨x, -, -⟩ := hF.start_mem 0 h0
  have : Nonempty S := ⟨x⟩
  choose! σ hσC hσ using hF.start_mem
  have hσc : ContinuousOn σ (Icc 0 1) := he.continuousOn_iff.2
    ((hF.continuousOn.comp (f := fun s => (s, (0 : ℝ))) (by fun_prop)
      fun s hs => ⟨hs, h0⟩).congr hσ)
  refine ⟨j, ψ 0, ψ 1, hm h0 h1 one_pos, hon 0 h0, hon 1 h1, fun u hu => ?_,
    hasShadow_of_path hψ hm hσc hF.continuousOn hσC (fun s hs => ⟨(hσ s hs).symm, (hon s hs).symm⟩)
      (fun t ht => ⟨(hF.left_eq t ht).trans (hon 0 h0).symm,
        (hF.right_eq t ht).trans (hon 1 h1).symm⟩)
      (fun p hp => ⟨hF.mem p.1 hp.1 p.2 hp.2, ?_⟩) fun s hs t ht h => hF.notMem s hs t ht ?_⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one hψ hu
    exact hon s (Ioo_subset_Icc_self hs) ▸ hF.stop_mem_interior s hs
  · obtain ⟨s, t⟩ := p
    obtain ⟨hs, ht⟩ := hp
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact hF.left_eq t ht ▸ hothers 0 h0
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact hF.right_eq t ht ▸ hothers 1 h1
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hothers s hs
    · intro m _ h
      rw [L'.range_toCircle] at h
      exact hF.notMem s ⟨hs0, hs1⟩ t ⟨ht.1, ht1⟩ (mem_iUnion.2 ⟨m, h⟩)
  · rw [L'.range_toCircle] at h
    exact mem_iUnion.2 ⟨j, h⟩

end FurtherNotions.KnotFloer
