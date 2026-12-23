/-
Smooth potentials off a subspace of codimension two which are given by finitely many smooth ones.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.LineExtension
import Canon.Lemmas.FurtherProofs.SingularForms.ConvexFrames

/-!
# Glued potentials

Let a frame of a connection off a subspace of codimension two agree, near each point off the
subspace and up to a constant, with one of finitely many frames whose potentials extend smoothly
over the subspace.  Then the potential in this frame has bounded derivatives, so that it extends
smoothly too.

## Main result

* `FurtherProofs.InstantonKnot.exists_smooth_potential`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A constant change of frames. -/
private theorem isFrameChange_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (a : E →L[ℝ] ℍ[ℝ]) (g : automorphisms) :
    IsFrameChange (I := 𝓘(ℝ, E)) z (toClm g⁻¹ ∘L a) a fun _ => g where
  contMDiffAt _ := contMDiffAt_const
  mfderiv_apply q X := by
    have h1 : g.1 (toClm g⁻¹ (a X)) = a X := g.1.apply_symm_apply _
    rw [mfderiv_const]
    show 0 = g.1 ⁅toClm g⁻¹ (a X), q⁆ - ⁅a X, g.1 q⁆
    rw [Ring.lie_def, Ring.lie_def, map_sub, g.2, g.2, h1, sub_self]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [Finite ι] {D : Set (X × ℂ)} {α : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]}
  {B : ι → X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]} {U : ι → Set (X × ℂ)} {s : ι → X × ℂ → automorphisms}
  {r : X × ℂ → automorphisms} {δ : ℝ}

/-- **The potential in a frame** which is made of frames with smooth potentials. -/
theorem exists_smooth_potential (hDo : IsOpen D) (hD : Dense D) (hD0 : ∀ z ∈ D, z.2 ≠ 0)
    (hδ : 0 < δ) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (ball 0 δ))
    (hre : ∀ i, ∀ z ∈ ball 0 δ, ∀ v, (B i z v).re = 0)
    (hU : ∀ i, IsOpen (U i)) (hs : ∀ i, ∀ z ∈ U i, z ∈ ball 0 δ → z ∈ D →
      IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (B i z) (α z) (s i))
    (hr : ∀ᶠ z in 𝓝 (0 : X × ℂ), z.2 ≠ 0 →
      ∃ i g, z ∈ U i ∧ ∀ᶠ w in 𝓝[D] z, r w = s i w * g) :
    ∃ B' : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ], ∀ᶠ z in 𝓝 (0 : X × ℂ), ContDiffAt ℝ ∞ B' z ∧
      (z ∈ D → IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (B' z) (α z) r) := by
  obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  set ρ := min ε (δ / 2)
  have hρ : 0 < ρ := lt_min hε (half_pos hδ)
  have hρδ : closedBall (0 : X × ℂ) ρ ⊆ ball 0 δ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))
  set ℓ : Submodule ℝ (X × ℂ) := LinearMap.ker (LinearMap.snd ℝ X ℂ)
  have hcl : IsClosed (ℓ : Set (X × ℂ)) := isClosed_singleton.preimage continuous_snd
  have hℓ (x : X × ℂ) : ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤ := fun h1 => by
    have h2 := finrank_le_one (R := ℝ) x.2 fun w => by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h1.ge (Submodule.mem_top (x := (0, w))))
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have ha : a.2 = 0 := ha
      exact ⟨t, by simpa [ha] using congrArg Prod.snd hab⟩
    rw [Complex.finrank_real_complex] at h2
    omega
  have hO : IsOpen (ball (0 : X × ℂ) ρ \ ℓ) := isOpen_ball.sdiff hcl
  -- the potential near a point off the subspace
  have h1 (x) (hx : x ∈ ball (0 : X × ℂ) ρ \ ℓ) : ∃ i g, ∀ᶠ z in 𝓝 x,
      ContDiffAt ℝ ∞ (fun z => toClm g⁻¹ ∘L B i z) z ∧ (∀ v, ((toClm g⁻¹ ∘L B i z) v).re = 0) ∧
        (z ∈ D → IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (toClm g⁻¹ ∘L B i z) (α z) r) := by
    obtain ⟨i, g, hxi, hg⟩ := hr x (ball_subset_ball (min_le_left _ _) hx.1) hx.2
    refine ⟨i, g, ?_⟩
    filter_upwards [(eventually_nhdsWithin_iff.1 hg).eventually_nhds, hO.mem_nhds hx,
      (hU i).mem_nhds hxi] with z h2 h3 h4
    have h5 : z ∈ ball (0 : X × ℂ) δ := hρδ (ball_subset_closedBall h3.1)
    refine ⟨contDiffAt_const.clm_comp ((hB i).contDiffAt (isOpen_ball.mem_nhds h5)), fun v => ?_,
      fun hz => ((hs i z h4 h5 hz).mul (isFrameChange_const _ g)).congr ?_⟩
    · exact (re_apply_of_map_mul (g⁻¹).2 _).trans (hre i z h5 v)
    · filter_upwards [h2, hDo.mem_nhds hz] with w h6 h7 using h6 h7
  obtain ⟨b, hb, hbre, hbr⟩ := exists_contDiffOn_potential hD
    (fun x hx => let ⟨i, g, h⟩ := h1 x hx; ⟨fun z => toClm g⁻¹ ∘L B i z, h⟩) hO
  have h2 (x) (hx : x ∈ ball (0 : X × ℂ) ρ \ ℓ) :
      ∃ i g, b =ᶠ[𝓝 x] fun z => toClm g⁻¹ ∘L B i z := by
    obtain ⟨i, g, h⟩ := h1 x hx
    refine ⟨i, g, ?_⟩
    filter_upwards [h.eventually_nhds, hO.mem_nhds hx] with z h3 h4
    refine tendsto_nhds_unique_of_frequently_eq (hb.contDiffAt (hO.mem_nhds h4)).continuousAt
      h3.self_of_nhds.1.continuousAt (((mem_closure_iff_frequently.1 (hD z)).and_eventually
        (h3.and (hO.mem_nhds h4))).mono ?_)
    rintro w ⟨hw, h5, h6⟩
    exact (hbr w ⟨h6, hw⟩).unique (h5.2.2 hw) (hbre w h6) h5.2.1
  have h3 (n : ℕ) : ∃ C, ∀ x ∈ ball (0 : X × ℂ) ρ \ ℓ, ‖iteratedFDeriv ℝ n b x‖ ≤ C := by
    have h4 (i : ι) : ∃ C, ∀ x ∈ closedBall (0 : X × ℂ) ρ, ‖iteratedFDeriv ℝ n (B i) x‖ ≤ C := by
      refine (isCompact_closedBall 0 ρ).exists_bound_of_continuousOn fun x hx => ?_
      exact (((hB i).contDiffAt (isOpen_ball.mem_nhds (hρδ hx))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)).continuousAt.continuousWithinAt
    choose C hC using h4
    have := Fintype.ofFinite ι
    refine ⟨∑ i, |C i|, fun x hx => ?_⟩
    obtain ⟨i, g, h⟩ := h2 x hx
    rw [(h.iteratedFDeriv ℝ n).self_of_nhds]
    have h5 : ‖toClm g⁻¹‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q =>
      ((g⁻¹).1.norm_map q).trans_le (one_mul _).ge
    have h6 : ‖ContinuousLinearMap.compL ℝ (X × ℂ) ℍ[ℝ] ℍ[ℝ] (toClm g⁻¹)‖ ≤ 1 :=
      (ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.norm_compL_le _ _ _ _) _).trans
        (by rwa [one_mul])
    have h7 := (hB i).contDiffAt (isOpen_ball.mem_nhds (hρδ (ball_subset_closedBall hx.1)))
    have h8 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (n := n)
      (ContinuousLinearMap.compL ℝ (X × ℂ) ℍ[ℝ] ℍ[ℝ] (toClm g⁻¹)) h7 (by exact_mod_cast le_top)
    refine h8.trans ((mul_le_of_le_one_left (norm_nonneg _) h6).trans
      ((hC i x (ball_subset_closedBall hx.1)).trans ((le_abs_self _).trans ?_)))
    exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨B', hB', hBb⟩ := Gauge.RemovableSingularity.exists_contDiffOn_extension hℓ hcl isOpen_ball
    (convex_ball 0 ρ) hb h3
  refine ⟨B', ?_⟩
  filter_upwards [ball_mem_nhds (0 : X × ℂ) hρ] with z hz
  refine ⟨hB'.contDiffAt (isOpen_ball.mem_nhds hz), fun hzD => ?_⟩
  rw [hBb ⟨hz, hD0 z hzD⟩]
  exact hbr z ⟨⟨hz, hD0 z hzD⟩, hzD⟩

end FurtherProofs.InstantonKnot
