/-
Exchanges along disjoint tubes commute.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic

/-!
# Exchanges along disjoint tubes commute

Let a circle tube `T` in `Z` and a sphere tube `F` in `M` be exchanged and let `U` be a circle
tube in `Z` apart from `T`.  If surgery along `U` turns `Z` into `Z₁` and surgery along the image
of `U` turns `M` into `M₁`, then the images of `T` and `F` in `Z₁` and `M₁` are exchanged.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_comm`: the exchange after the two surgeries.
-/

open Set Function Filter Topology Metric
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z Z₁ M M₁ : ClosedFour}

/-- Off the core the coordinates of a sphere tube are those of a meridian of a circle tube. -/
theorem exists_meridian_coords {q : SphereModel} (hq : q.2 ≠ 0) :
    ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ ∃ θ : Circle,
      (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) = q := by
  obtain ⟨s, v⟩ := q
  obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)])
  refine ⟨‖v‖ • (s : EuclideanSpace ℝ (Fin 3)), by simpa using ⟨hq, ne_zero_of_mem_unit_sphere s⟩,
    θ, Prod.ext ?_ ?_⟩
  · exact (retraction_smul (norm_pos_iff.2 hq) (ne_zero_of_mem_unit_sphere s)).trans
      (retraction_coe s)
  · show ‖‖v‖ • (s : EuclideanSpace ℝ (Fin 3))‖ • circleVector θ = v
    rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, hθ, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]

/-- A map that is a positive local diffeomorphism along a circle tube carries it to one. -/
theorem IsCircleTube.comp {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    {g : Z.carrier → M.carrier} (hg : ∀ p, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (T p))
    (ho : ∀ p, Z.orientation.PreservesAt M.orientation g (T p)) (hi : InjOn g (range T)) :
    IsCircleTube M (g ∘ T) where
  isLocalDiffeomorph p := IsLocalDiffeomorphAt.comp _ _ (hT.isLocalDiffeomorph p) (hg p)
  injective p q h := hT.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves p := Manifold.Orientation.PreservesAt.comp (ho p) (hT.preserves p)
    ((hg p).contMDiffAt.mdifferentiableAt (by simp))
    ((hT.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))

/-- A map that is a positive local diffeomorphism along a sphere tube carries it to one. -/
theorem IsSphereTube.comp {F : SphereModel → Z.carrier} (hF : IsSphereTube Z F)
    {g : Z.carrier → M.carrier} (hg : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (F q))
    (ho : ∀ q, Z.orientation.PreservesAt M.orientation g (F q)) (hi : InjOn g (range F)) :
    IsSphereTube M (g ∘ F) where
  isLocalDiffeomorph q := IsLocalDiffeomorphAt.comp _ _ (hF.isLocalDiffeomorph q) (hg q)
  injective p q h := hF.injective (hi (mem_range_self p) (mem_range_self q) h)
  preserves q := Manifold.Orientation.PreservesAt.comp (ho q) (hF.preserves q)
    ((hg q).contMDiffAt.mdifferentiableAt (by simp))
    ((hF.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))

namespace IsExchange

variable {T U : CircleModel → Z.carrier} {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier}
  {G : SphereModel → Z₁.carrier} {k : Z.carrier → Z₁.carrier}
  {G₂ : SphereModel → M₁.carrier} {k₂ : M.carrier → M₁.carrier}

/-- The sphere tube of an exchange does not meet the image of a circle tube apart from that of
the exchange. -/
theorem disjoint_range_image (e : IsExchange Z M T F h)
    (hTU : Disjoint (range T) (range U)) (p : CircleModel) : h (U p) ∉ range F := by
  have hUT : ∀ p, U p ∉ range T := fun p hp => disjoint_left.1 hTU hp (mem_range_self p)
  have hc : U p ∉ circleCore T := fun hc => hUT p (image_subset_range _ _ hc)
  rintro ⟨q, hq⟩
  obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords (q := q) fun h0 =>
    e.apply_notMem hc (hq ▸ e.sphereTube.mem_core_iff.2 h0)
  rw [← e.map_tube a ha θ] at hq
  exact hUT p ⟨(a, θ), e.injOn (fun hc' => ha (e.circleTube.mem_core_iff.1 hc')) hc hq⟩

/-- A point off both cores goes off the core of the image tube. -/
theorem apply_notMem_comp (e : IsExchange Z M T F h) (hTU : Disjoint (range T) (range U))
    {z : Z.carrier} (hzT : z ∉ circleCore T) (hzU : z ∉ circleCore U) :
    h z ∉ circleCore (h ∘ U) := by
  rintro ⟨p, hp, hpe⟩
  exact hzU ⟨p, hp, e.injOn
    (fun hc => disjoint_left.1 hTU (image_subset_range _ _ hc) (mem_range_self p)) hzT hpe⟩

/-- The map between the two surgered manifolds. -/
private theorem exists_commMap (e₁ : IsExchange Z Z₁ U G k)
    (e₂ : IsExchange M M₁ (h ∘ U) G₂ k₂) :
    ∃ g : Z₁.carrier → M₁.carrier, (∀ q, g (G q) = G₂ q) ∧
      ∀ z, z ∉ circleCore T → z ∉ circleCore U → g (k z) = k₂ (h z) := by
  have hex : ∀ y, ∃ w, (∀ q, G q = y → w = G₂ q) ∧
      ∀ z, z ∉ circleCore T → z ∉ circleCore U → k z = y → w = k₂ (h z) := by
    intro y
    by_cases hy : y ∈ range G
    · obtain ⟨q, rfl⟩ := hy
      refine ⟨G₂ q, fun q' hq' => by rw [e₁.sphereTube.injective hq'], fun z hzT hzU hzq => ?_⟩
      obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords (q := q) fun h0 =>
        e₁.apply_notMem hzU (hzq ▸ e₁.sphereTube.mem_core_iff.2 h0)
      rw [← e₁.map_tube a ha θ] at hzq
      rw [e₁.injOn hzU (fun hc => ha (e₁.circleTube.mem_core_iff.1 hc)) hzq]
      exact (e₂.map_tube a ha θ).symm
    · have hc : y ∉ sphereCore G := fun hc => hy (image_subset_range _ _ hc)
      obtain ⟨z, hz, rfl⟩ := e₁.exists_apply_eq hc
      exact ⟨k₂ (h z), fun q hq => absurd ⟨q, hq⟩ hy,
        fun z' _ hz' hzz => by rw [e₁.injOn hz' hz hzz]⟩
  choose g hg₁ hg₂ using hex
  exact ⟨g, fun q => hg₁ _ q rfl, fun z hzT hzU => hg₂ _ z hzT hzU rfl⟩

/-- **Exchanges along disjoint tubes commute**: after surgery of `Z` along `U` and of `M` along
its image, the images of `T` and of `F` are exchanged by a map compatible with both. -/
theorem exists_comm (e : IsExchange Z M T F h) (e₁ : IsExchange Z Z₁ U G k)
    (e₂ : IsExchange M M₁ (h ∘ U) G₂ k₂) (hTU : Disjoint (range T) (range U)) :
    ∃ h₁, IsExchange Z₁ M₁ (k ∘ T) (k₂ ∘ F) h₁ ∧ (∀ q, h₁ (G q) = G₂ q) ∧
      ∀ z, z ∉ circleCore T → z ∉ circleCore U → h₁ (k z) = k₂ (h z) := by
  obtain ⟨g, hgG, hgk⟩ := exists_commMap (T := T) e₁ e₂
  have hTc : ∀ p, T p ∉ circleCore U := fun p hp =>
    disjoint_left.1 hTU (mem_range_self p) (image_subset_range _ _ hp)
  have hFc : ∀ q, F q ∉ circleCore (h ∘ U) := by
    rintro q ⟨p, -, hp⟩
    exact e.disjoint_range_image hTU p ⟨q, hp.symm⟩
  have hkT : IsCircleTube Z₁ (k ∘ T) := e.circleTube.comp
    (fun p => e₁.isLocalDiffeomorphAt _ (hTc p)) (fun p => e₁.preservesAt _ (hTc p))
    (e₁.injOn.mono (range_subset_iff.2 fun p => hTc p))
  have hkF : IsSphereTube M₁ (k₂ ∘ F) := e.sphereTube.comp
    (fun q => e₂.isLocalDiffeomorphAt _ (hFc q)) (fun q => e₂.preservesAt _ (hFc q))
    (e₂.injOn.mono (range_subset_iff.2 fun q => hFc q))
  -- points off the new core
  have hcases : ∀ y, y ∉ circleCore (k ∘ T) →
      (∃ z, z ∉ circleCore T ∧ z ∉ circleCore U ∧ k z = y) ∨ ∃ s, G (s, 0) = y := by
    intro y hy
    by_cases hc : y ∈ sphereCore G
    · obtain ⟨⟨s, v⟩, hv, rfl⟩ := hc
      obtain rfl : v = 0 := hv
      exact Or.inr ⟨s, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := e₁.exists_apply_eq hc
      exact Or.inl ⟨z, fun ⟨p, hp, hpz⟩ => hy ⟨p, hp, congrArg k hpz⟩, hz, rfl⟩
  have hcore : ∀ z, z ∉ circleCore T → z ∉ circleCore U → k₂ (h z) ∉ sphereCore G₂ :=
    fun z hzT hzU => e₂.apply_notMem (e.apply_notMem_comp hTU hzT hzU)
  have hGs : ∀ s, G₂ (s, 0) ∈ sphereCore G₂ := fun s => ⟨(s, 0), rfl, rfl⟩
  have hloc : ∀ y, y ∉ circleCore (k ∘ T) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y ∧
      Z₁.orientation.PreservesAt M₁.orientation g y := by
    intro y hy
    rcases hcases y hy with ⟨z, hzT, hzU, rfl⟩ | ⟨s, rfl⟩
    · have hev : g ∘ k =ᶠ[𝓝 z] k₂ ∘ h :=
        eventually_of_mem ((e.circleTube.isClosed_core.isOpen_compl.inter
          e₁.circleTube.isClosed_core.isOpen_compl).mem_nhds ⟨hzT, hzU⟩)
          fun w hw => hgk w hw.1 hw.2
      have hz' := e.apply_notMem_comp hTU hzT hzU
      have hd := Manifold.isLocalDiffeomorphAt_of_comp_right (e₁.isLocalDiffeomorphAt z hzU)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
          (e.isLocalDiffeomorphAt z hzT) (e₂.isLocalDiffeomorphAt _ hz')) hev.symm)
      exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (e₁.preservesAt z hzU)
        ((Manifold.Orientation.PreservesAt.comp (e₂.preservesAt _ hz') (e.preservesAt z hzT)
          ((e₂.isLocalDiffeomorphAt _ hz').contMDiffAt.mdifferentiableAt (by simp))
          ((e.isLocalDiffeomorphAt z hzT).contMDiffAt.mdifferentiableAt (by simp))
          ).congr_of_eventuallyEq hev.symm)
        (hd.contMDiffAt.mdifferentiableAt (by simp))
        ((e₁.isLocalDiffeomorphAt z hzU).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hev : g ∘ G = G₂ := funext hgG
      have hd := Manifold.isLocalDiffeomorphAt_of_comp_right
        (e₁.sphereTube.isLocalDiffeomorph (s, 0))
        (show IsLocalDiffeomorphAt _ (𝓡∂ 4) ∞ (g ∘ G) (s, 0) by
          rw [hev]; exact e₂.sphereTube.isLocalDiffeomorph (s, 0))
      exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (e₁.sphereTube.preserves (s, 0))
        (by rw [hev]; exact e₂.sphereTube.preserves (s, 0))
        (hd.contMDiffAt.mdifferentiableAt (by simp))
        ((e₁.sphereTube.isLocalDiffeomorph (s, 0)).contMDiffAt.mdifferentiableAt (by simp))⟩
  refine ⟨g, ⟨hkT, hkF, fun y hy => (hloc y hy).1, fun y hy => (hloc y hy).2, ?_, ?_, ?_⟩,
    hgG, hgk⟩
  · intro y hy y' hy' he
    rcases hcases y hy with ⟨z, hzT, hzU, rfl⟩ | ⟨s, rfl⟩ <;>
      rcases hcases y' hy' with ⟨z', hzT', hzU', rfl⟩ | ⟨s', rfl⟩
    · rw [hgk z hzT hzU, hgk z' hzT' hzU'] at he
      rw [e.injOn hzT hzT' (e₂.injOn (e.apply_notMem_comp hTU hzT hzU)
        (e.apply_notMem_comp hTU hzT' hzU') he)]
    · rw [hgk z hzT hzU, hgG] at he
      exact absurd (he ▸ hGs s') (hcore z hzT hzU)
    · rw [hgk z' hzT' hzU', hgG] at he
      exact absurd (he.symm ▸ hGs s) (hcore z' hzT' hzU')
    · rw [hgG, hgG] at he
      rw [e₂.sphereTube.injective he]
  · ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨⟨t, v⟩, hv, hw⟩
      obtain rfl : v = 0 := hv
      rcases hcases y hy with ⟨z, hzT, hzU, rfl⟩ | ⟨s, rfl⟩
      · rw [hgk z hzT hzU] at hw
        exact e.apply_notMem hzT (e₂.injOn (hFc (t, 0)) (e.apply_notMem_comp hTU hzT hzU) hw ▸
          ⟨(t, 0), rfl, rfl⟩)
      · rw [hgG] at hw
        exact e₂.apply_notMem (hFc (t, 0))
          (Eq.subst (motive := (· ∈ sphereCore G₂)) hw.symm (hGs s))
    · intro hw
      by_cases hc : w ∈ sphereCore G₂
      · obtain ⟨⟨s, v⟩, hv, rfl⟩ := hc
        obtain rfl : v = 0 := hv
        refine ⟨G (s, 0), ?_, hgG _⟩
        rintro ⟨p, -, hp⟩
        have hp' : k (T p) = G (s, 0) := hp
        exact e₁.apply_notMem (hTc p) (hp' ▸ ⟨(s, 0), rfl, rfl⟩)
      · obtain ⟨m, hm, rfl⟩ := e₂.exists_apply_eq hc
        have hm' : m ∉ sphereCore F := by
          rintro ⟨q, hq, rfl⟩
          exact hw ⟨q, hq, rfl⟩
        obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hm'
        have hzU : z ∉ circleCore U := fun ⟨p, hp, hpz⟩ => hm ⟨p, hp, congrArg h hpz⟩
        refine ⟨k z, ?_, hgk z hz hzU⟩
        rintro ⟨p, hp, hpz⟩
        exact hz ⟨p, hp, e₁.injOn (hTc p) hzU hpz⟩
  · intro a ha θ
    show g (k (T (a, θ))) = k₂ (F _)
    rw [hgk _ (fun hc => ha (e.circleTube.mem_core_iff.1 hc)) (hTc _), e.map_tube a ha θ]

end IsExchange

end HandleCalculus.Wall
