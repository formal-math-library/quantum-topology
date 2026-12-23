/-
Tubes with thin tunnels whose feet miss a meridian band and a parallel of the tube.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Tunnel.TunnelCut

/-!
# The frame of a tube

In a connected closed oriented three-manifold every tube of a knot has charts of tunnels whose
exterior is a handlebody. The tunnels can be made so thin that their closed feet miss a band about
a meridian and a parallel of the boundary torus.

## Main results

* `FloerAnalysis.Surgery.exists_tunnelCharts`: the tunnels;
* `FloerAnalysis.Surgery.exists_tunnelFrame`: thin tunnels off a band and a parallel.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1}

/-- Every tube of a knot in a connected closed oriented three-manifold has charts of tunnels with
a handlebody as exterior. -/
theorem exists_tunnelCharts [CompactSpace Y] [ConnectedSpace Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K) :
    ∃ (t : ℕ) (φ : Fin t → E3 → Y), IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody (t + 1) (tunnelExterior T φ) := by
  obtain ⟨M, ⟨e⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph oY
  have : ConnectedSpace M.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.symm.continuous
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e.symm x) := fun x =>
    (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  set T' := T.map e.symm e.symm.contMDiff e.symm.injective hd
  obtain ⟨t, φ, hφ, hdis, hpre, hH⟩ := Bridge.exists_tunnelCharts T'
  have hT : T.closedTube = e '' T'.closedTube := by
    simp only [T', Knot.Tube.closedTube_map, image_image, Diffeomorph.apply_symm_apply, image_id']
  refine ⟨t, fun i => e ∘ φ i, ⟨fun i => ⟨fun q => ((hφ i).1 q).comp _ _ (e.isLocalDiffeomorph _),
    e.injective.comp (hφ i).2⟩, fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · show Disjoint (range (e ∘ φ i)) (range (e ∘ φ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 (hdis hij)
  · rw [hT, preimage_comp, preimage_image_eq (f := ⇑e) _ e.injective, hpre]
  · have h := hH.image e
    rwa [show tunnelExterior T (fun i => e ∘ φ i) =
        e '' closure (T'.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ by
      rw [show e '' closure (T'.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ =
          closure (e '' (T'.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ) from
        e.toHomeomorph.image_closure _, image_compl_eq (f := ⇑e) e.bijective, image_union,
        image_iUnion, tunnelExterior, tunnelBody, hT]
      simp only [image_comp]]

/-- The thinning of space is a diffeomorphism. -/
theorem exists_diffeomorph_thin {ε : ℝ} (hε : ε ≠ 0) :
    ∃ L : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, ⇑L = thin ε := by
  have hsmooth : ∀ c : ℝ, ContDiff ℝ ∞ (thin c) := fun c => by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp [thin] <;> fun_prop
  refine ⟨⟨⟨thin ε, thin ε⁻¹, fun q => ?_, fun q => ?_⟩, (hsmooth ε).contMDiff,
    (hsmooth ε⁻¹).contMDiff⟩, rfl⟩ <;> ext i <;> fin_cases i <;>
    simp [thin, hε]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Thinned charts of tunnels are charts of tunnels. -/
theorem isTunnelCharts_comp_thin {t : ℕ} {S : Set Y} {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts S φ) {ε : ℝ} (hε : ε ≠ 0) :
    IsTunnelCharts S fun i => φ i ∘ thin ε := by
  obtain ⟨L, hL⟩ := exists_diffeomorph_thin hε
  refine ⟨fun i => ⟨fun q => ?_, (hφ.1 i).2.comp (hL ▸ L.injective)⟩, fun i j hij => ?_,
    fun i => ?_⟩
  · rw [← hL]
    exact (L.isLocalDiffeomorph q).comp _ _ ((hφ.1 i).1 _)
  · exact (hφ.2.1 hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · rw [preimage_comp, hφ.2.2 i]
    ext q
    simp [thin]

/-- The exterior of a tube with thinned tunnels is diffeomorphic to the exterior. -/
theorem isSmoothHandlebody_thin {T : Knot.Tube K} {t g : ℕ} {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts T.closedTube φ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : IsSmoothHandlebody g (tunnelExterior T φ)) :
    IsSmoothHandlebody g (tunnelExterior T fun i => φ i ∘ thin ε) := by
  obtain ⟨Ξ, hΞ⟩ := exists_diffeomorph_squeeze hφ.1 hφ.2.1 hφ.2.2 hε hε1
  have hbody : tunnelBody T (fun i => φ i ∘ thin ε) = Ξ '' tunnelBody T φ := by
    rw [tunnelBody_eq (isTunnelCharts_comp_thin hφ hε.ne'), tunnelBody, hΞ]
    simp only [image_comp]
  have h' := h.image Ξ
  rwa [show tunnelExterior T (fun i => φ i ∘ thin ε) = Ξ '' tunnelExterior T φ by
    rw [tunnelExterior, hbody, tunnelExterior,
      show Ξ '' closure (tunnelBody T φ)ᶜ = closure (Ξ '' (tunnelBody T φ)ᶜ) from
        Ξ.toHomeomorph.image_closure _, image_compl_eq (f := ⇑Ξ) Ξ.bijective]]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Thin enough tunnels have their closed feet inside any open set holding the ends of their
axes. -/
theorem exists_thin_feet_subset {t : ℕ} {S : Set Y} {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts S φ) {O : Set Y} (hO : IsOpen O)
    (h : ∀ i b, φ i (WithLp.toLp 2 ![0, 0, endHeight b]) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, (φ i ∘ thin ε) '' closedFeet ⊆ O := by
  have hev : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ closedFeet, φ i (thin ε q) ∈ O := fun i => by
    refine isCompact_closedFeet.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨b, hb⟩ := exists_endHeight_eq hq.1
    have hc : Continuous fun p : ℝ × E3 => φ i (thin p.1 p.2) :=
      ((hφ.1 i).1.contMDiff.continuous).comp <| (PiLp.continuous_toLp 2 _).comp <|
        continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop
    refine (hc.tendsto (0, q)).eventually (hO.mem_nhds ?_)
    convert h i b using 2
    ext j
    fin_cases j <;> simp [thin, hb]
  obtain ⟨ε, hε, hle⟩ := (Eventually.and ((eventually_all.2 hev).filter_mono nhdsWithin_le_nhds)
    (Filter.Eventually.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      ((eventually_le_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ε, hle.1, hle.2, fun i => ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hε i q hq

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Finitely many points of the boundary torus are off some meridian and some parallel. -/
theorem exists_offset (T : Knot.Tube K) {ι : Type*} [Finite ι] (y : ι → Y)
    (hy : ∀ i, y i ∈ T.boundaryTorus 0) :
    ∃ a₀ θ₀ : ℝ, ∀ i, (∀ u : Circle, T 0 (a₀, (u : ℂ)) ≠ y i) ∧
      ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ≠ y i := by
  have hex : ∀ i, ∃ a : ℝ, ∃ v : ℂ, T 0 (a, v) = y i := fun i => by
    obtain ⟨⟨a, v⟩, -, h⟩ := hy i
    exact ⟨a, v, h⟩
  choose a v hav using hex
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ range fun p : ι × ℤ => a p.1 + p.2 * (2 * π) := by
    refine (Set.ne_univ_iff_exists_notMem _).1 fun h => Cardinal.not_countable_real ?_
    rw [← h]
    exact countable_range _
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ ∉ range fun p : ι × ℤ => Complex.arg (v p.1) + p.2 * (2 * π) := by
    refine (Set.ne_univ_iff_exists_notMem _).1 fun h => Cardinal.not_countable_real ?_
    rw [← h]
    exact countable_range _
  refine ⟨a₀, θ₀, fun i => ⟨fun u hu => ?_, fun c hc => ?_⟩⟩
  · rw [← hav i] at hu
    obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq hu
    exact ha₀ ⟨(i, k), by simp only; linarith⟩
  · rw [← hav i] at hc
    have hv := T.disc_eq_of_apply_eq hc
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg (Circle.exp θ₀)).trans rfl)
    rw [hv] at hk
    exact hθ₀ ⟨(i, -k), by simp only [Int.cast_neg]; linarith⟩

/-- **The frame of a tube**: charts of tunnels with a handlebody as exterior, whose closed feet
miss the band `|a - a₀| ≤ 2 δ` about a meridian and the parallel at `θ₀`. -/
theorem exists_tunnelFrame [CompactSpace Y] [ConnectedSpace Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K) :
    ∃ (t : ℕ) (φ : Fin t → E3 → Y) (a₀ δ θ₀ : ℝ), 0 < δ ∧ δ < π ∧
      IsTunnelCharts T.closedTube φ ∧ IsSmoothHandlebody (t + 1) (tunnelExterior T φ) ∧
      (∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
        T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) ∧
      ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet := by
  obtain ⟨t, φ, hφ, hH⟩ := exists_tunnelCharts oY T
  obtain ⟨a₀, θ₀, hoff⟩ := exists_offset T
    (fun p : Fin t × Bool => φ p.1 (WithLp.toLp 2 ![0, 0, endHeight p.2])) fun p => by
      show _ ∈ φ p.1 ⁻¹' T.boundaryTorus 0
      rw [preimage_boundaryTorus hφ]
      simp [abs_endHeight]
  have hcont : Continuous (T 0) := (T.contMDiff 0).continuous
  set L : Set Y := range fun a : Icc (0 : ℝ) (2 * π) => T 0 ((a : ℝ), (Circle.exp θ₀ : ℂ))
  set A : Set Y := range fun u : Circle => T 0 (a₀, (u : ℂ))
  have hclosed : IsClosed (A ∪ L) :=
    (isCompact_range (hcont.comp (by fun_prop))).isClosed.union
      (isCompact_range (hcont.comp (by fun_prop))).isClosed
  have hper : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∈ L := fun a => by
    have hf : Periodic (fun b : ℝ => T 0 (b, (Circle.exp θ₀ : ℂ))) (2 * π) :=
      fun b => T.periodic 0 b _
    obtain ⟨b, hb, he⟩ := hf.exists_mem_Ico₀ Real.two_pi_pos a
    exact ⟨⟨b, Ico_subset_Icc_self hb⟩, he.symm⟩
  obtain ⟨ε, hε, hε1, hfeet⟩ := exists_thin_feet_subset hφ hclosed.isOpen_compl fun i b => by
    rintro (⟨u, hu⟩ | ⟨a, ha⟩)
    · exact (hoff (i, b)).1 u hu
    · exact (hoff (i, b)).2 a ha
  have hφ' := isTunnelCharts_comp_thin hφ hε.ne'
  set F : Set Y := ⋃ i, (φ i ∘ thin ε) '' closedFeet with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun i =>
    (isCompact_closedFeet.image (hφ'.1 i).1.contMDiff.continuous).isClosed
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ u ∈ (univ : Set Circle), T 0 (a, (u : ℂ)) ∉ F := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    refine (((hcont.comp (by fun_prop : Continuous fun p : ℝ × Circle =>
      (p.1, (p.2 : ℂ)))).tendsto (a₀, u)).eventually
        (hFc.isOpen_compl.mem_nhds fun h => ?_))
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hfeet i hi (Or.inl ⟨u, rfl⟩)
  obtain ⟨δ', hδ', hev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨t, fun i => φ i ∘ thin ε, a₀, min (δ' / 4) 1, θ₀, lt_min (by linarith) one_pos,
    (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), hφ',
    isSmoothHandlebody_thin hφ hε hε1 hH, fun a θ ha => ?_, fun a h => ?_⟩
  · refine hev ?_ (Circle.exp θ) (mem_univ _)
    rw [Real.dist_eq]
    linarith [min_le_left (δ' / 4) 1]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hfeet i hi (Or.inr (hper a))

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
