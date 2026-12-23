/-
Developing maps of a complete hyperbolic manifold turn about no axis.
-/
import Canon.Lemmas.Hyperbolic.KillingHopf

/-!
# The holonomy of a complete hyperbolic manifold

A map `dev` that develops a complete hyperbolic manifold `Y` along a map `c` from a connected space
is inverse to a local isometry of hyperbolic space onto `Y`.  An isometry `g` with
`dev ∘ T = g ∘ dev`, for a map `T` with `c ∘ T = c`, is then a deck transformation, and it has no
fixed point unless it is the identity.

## Main result

* `Hyperbolic.KillingHopf.eq_one_of_development`.
-/

open Set Metric Filter Topology

noncomputable section

namespace Hyperbolic.KillingHopf

variable {P Y : Type*} [TopologicalSpace P] [MetricSpace Y] {c : P → Y} {dev : P → UpperHalfSpace}

/-- A map that develops `Y` along an open map is locally inverse to a local isometry. -/
theorem exists_isoOnBall_of_development (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y)
    (hc : Continuous c) (ho : IsOpenMap c)
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (c q) (c q')) (p : P) :
    ∃ δ > 0, ∃ φ : UpperHalfSpace → Y, IsoOnBall φ (dev p) δ ∧ ∀ᶠ q in 𝓝 p, φ (dev q) = c q := by
  obtain ⟨ε, hε, x₀, φ, hφ, hφ0⟩ := exists_isoOnBall_of_hasSmoothChart (hY (c p))
  obtain ⟨U, hU, hd⟩ := hdev p
  have hp := mem_of_mem_nhds hU
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (ho.image_mem_nhds hU)
  let δ := min δ' ε
  have hδ : 0 < δ := lt_min hδ' hε
  have hφ' : IsoOnBall φ x₀ δ := hφ.mono hδ (by rw [dist_self, zero_add]; exact min_le_right _ _)
  have hx₀ := mem_ball_self (x := x₀) hδ
  have hex : ∀ x ∈ ball x₀ δ, ∃ q ∈ U, c q = φ x := fun x hx => hsub <| by
    rw [mem_ball, ← hφ0, hφ'.1 x hx x₀ hx₀]
    exact lt_of_lt_of_le hx (min_le_left _ _)
  have : Nonempty P := ⟨p⟩
  choose! σ hσU hσ using hex
  obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball ⟨x₀, hx₀⟩
    (φ := fun x => dev (σ x)) fun a ha b hb => by
      rw [hd _ (hσU a ha) _ (hσU b hb), hσ a ha, hσ b hb, hφ'.1 a ha b hb]
  have key : ∀ q ∈ U, ∀ x ∈ ball x₀ δ, φ x = c q → g x = dev q := fun q hq x hx h => by
    rw [← hg x hx, ← dist_eq_zero, hd _ (hσU x hx) _ hq, hσ x hx, h, dist_self]
  have hp0 : g x₀ = dev p := key p hp x₀ hx₀ hφ0
  have hmem : ∀ a ∈ ball (dev p) δ, g.symm a ∈ ball x₀ δ := fun a ha => by
    rwa [mem_ball, ← g.dist_eq, g.apply_symm_apply, hp0]
  refine ⟨δ, hδ, fun a => φ (g.symm a), ⟨fun a ha b hb => ?_, ?_⟩, ?_⟩
  · rw [hφ'.1 _ (hmem a ha) _ (hmem b hb), g.symm.dist_eq]
  · beta_reduce
    rw [show g.symm (dev p) = x₀ by rw [← hp0, g.symm_apply_apply], ← hφ'.2]
    refine Subset.antisymm (image_subset_iff.2 fun a ha => ⟨_, hmem a ha, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, by rwa [mem_ball, ← hp0, g.dist_eq], congrArg φ (g.symm_apply_apply x)⟩
  · filter_upwards [hU, hc.continuousAt.preimage_mem_nhds (ball_mem_nhds (c p) hδ)] with q hq hqδ
    rw [mem_preimage, ← hφ0, ← hφ'.2] at hqδ
    obtain ⟨x, hx, hxq⟩ := hqδ
    rw [← key q hq x hx hxq, g.symm_apply_apply, hxq]

/-- A development along an open map is open. -/
theorem image_mem_nhds_of_development (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y)
    (hc : Continuous c) (ho : IsOpenMap c)
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (c q) (c q')) {p : P}
    {V : Set P} (hV : V ∈ 𝓝 p) : dev '' V ∈ 𝓝 (dev p) := by
  obtain ⟨δ, hδ, φ, hφ, h⟩ := exists_isoOnBall_of_development hY hc ho hdev p
  obtain ⟨U, hU, hd⟩ := hdev p
  have h0 : φ (dev p) = c p := h.self_of_nhds
  have hW := ho.image_mem_nhds (inter_mem (inter_mem hV hU) h)
  rw [← h0] at hW
  filter_upwards [(hφ.continuousAt hδ).preimage_mem_nhds hW, ball_mem_nhds _ hδ] with x hx hxδ
  obtain ⟨q, ⟨⟨hqV, hqU⟩, hq⟩, hqx⟩ := hx
  refine ⟨q, hqV, ?_⟩
  have hqδ : dev q ∈ ball (dev p) δ := by
    rw [mem_ball, hd q hqU p (mem_of_mem_nhds hU), hqx, ← h0, hφ.1 x hxδ _ (mem_ball_self hδ)]
    exact hxδ
  rw [← dist_eq_zero, ← hφ.1 _ hqδ _ hxδ, show φ (dev q) = c q from hq, hqx, dist_self]

/-- **A complete hyperbolic manifold has no rotations in its holonomy.** -/
theorem eq_one_of_development [CompleteSpace Y] [PreconnectedSpace P]
    (hY : ∀ y : Y, ConeModel.HasSmoothChart Y y) (hc : Continuous c) (ho : IsOpenMap c)
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (c q) (c q'))
    {T : P → P} (hT : ∀ p, c (T p) = c p) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ p, dev (T p) = g (dev p)) [Nonempty P] {x : UpperHalfSpace} (hx : g x = x) : g = 1 := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hcont : ∀ p, ContinuousAt dev p := fun p => by
    obtain ⟨U, hU, hd⟩ := hdev p
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hU, Metric.tendsto_nhds.1 hc.continuousAt ε hε] with q hq hq'
    rwa [hd q hq p (mem_of_mem_nhds hU)]
  obtain ⟨ε₀, hε₀, φ₀, hφ₀, h₀⟩ := exists_isoOnBall_of_development hY hc ho hdev p₀
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_locIsoOn_univ hY hε₀ hφ₀
  have hA : {p | ∀ᶠ q in 𝓝 p, ψ (dev q) = c q} = univ := by
    refine IsClopen.eq_univ ⟨?_, isOpen_setOfPred_eventually_nhds⟩ ⟨p₀, ?_⟩
    · refine isClosed_iff_frequently.2 fun p hp => ?_
      obtain ⟨δ, hδ, φ, hφ, h⟩ := exists_isoOnBall_of_development hY hc ho hdev p
      have hb := (hcont p).preimage_mem_nhds (ball_mem_nhds (dev p) hδ)
      obtain ⟨q, hq, hq1, hq2⟩ := (hp.and_eventually (h.eventually_nhds.and hb)).exists
      have heq := LocIsoOn.eqOn (UpperHalfSpace.isPreconnected_ball (dev p) δ)
        (hψ.mono (subset_univ _)) hφ.locIsoOn hq2 <|
          mem_of_superset (image_mem_nhds_of_development hY hc ho hdev (inter_mem hq hq1)) <| by
            rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
            exact h1.trans h2.symm
      filter_upwards [h, hb] with r hr hr'
      rw [heq hr', hr]
    · filter_upwards [h₀, (hcont p₀).preimage_mem_nhds (ball_mem_nhds _ hε₀)] with q hq hq'
      rw [hψ₀ _ hq', hq]
  have hall : ∀ p, ψ (dev p) = c p := fun p => (hA.superset (mem_univ p)).self_of_nhds
  refine eq_one_of_mem_deckGroup hψ (g := g) (fun y => ?_) hx
  refine LocIsoOn.eqOn isPreconnected_univ (hψ.comp_isometryEquiv g) hψ (mem_univ (dev p₀)) ?_
    (mem_univ y)
  refine mem_of_superset (image_mem_nhds_of_development hY hc ho hdev univ_mem) ?_
  rintro _ ⟨q, -, rfl⟩
  show ψ (g (dev q)) = ψ (dev q)
  rw [← hg, hall, hall, hT]

end Hyperbolic.KillingHopf
