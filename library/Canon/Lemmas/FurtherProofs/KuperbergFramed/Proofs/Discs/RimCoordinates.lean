/-
Meridian charts with given coordinates along the rim of the disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# Coordinates along the rim of a disc

The chart of a disc in one side of a surface is changed near the rim, so that it continues given
coordinates of the surface there.

## Main results

* `exists_isRimGerm`: the germ along the unit circle with given values on the cylinder.
* `exists_isMeridianChart_rim`: the chart of the disc.
-/

open Set Metric Function Topology Canon.Chartwise
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- **A germ along the unit circle** which maps the cylinder near the circle in a given way. -/
theorem exists_isRimGerm {G : ℂ → ℂ × ℝ} {O : Set ℂ} (hO : IsOpen O) (hcO : sphere 0 1 ⊆ O)
    (hG : ContDiffOn ℝ ∞ G O) (hd : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ G z))
    (hinj : InjOn G (sphere 0 1)) (h1 : ∀ z ∈ O, ‖(G z).1‖ = 1)
    (him : G '' sphere 0 1 = sphere 0 1 ×ˢ {0}) :
    ∃ τ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), IsRimGerm τ ∧ ∀ p ∈ τ.source,
      p.1 ≠ 0 ∧ (1 + p.2) • ‖p.1‖⁻¹ • p.1 ∈ O ∧
        τ p = (‖p.1‖ • (G ((1 + p.2) • ‖p.1‖⁻¹ • p.1)).1, (G ((1 + p.2) • ‖p.1‖⁻¹ • p.1)).2) := by
  set P : ℂ × ℝ → ℂ := fun p => (1 + p.2) • ‖p.1‖⁻¹ • p.1
  set F : ℂ × ℝ → ℂ × ℝ := fun p => (‖p.1‖ • (G (P p)).1, (G (P p)).2)
  have hn : ∀ p : ℂ × ℝ, p.1 ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) p := fun p hp =>
    contDiffAt_fst.norm ℝ hp
  have hP : ∀ p : ℂ × ℝ, p.1 ≠ 0 → ContDiffAt ℝ ∞ P p := fun p hp =>
    (contDiffAt_const.add contDiffAt_snd).smul
      (((hn p hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_fst)
  have hW : IsOpen ({p : ℂ × ℝ | p.1 ≠ 0} ∩ P ⁻¹' O) :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hP p hp).continuousAt.continuousWithinAt)
      (isOpen_ne.preimage continuous_fst) hO
  have hF : ContDiffOn ℝ ∞ F ({p : ℂ × ℝ | p.1 ≠ 0} ∩ P ⁻¹' O) := fun p hp => by
    have h2 : ContDiffAt ℝ ∞ (fun p => G (P p)) p :=
      (hG.contDiffAt (hO.mem_nhds hp.2)).comp p (hP p hp.1)
    exact (((hn p hp.1).smul h2.fst).prodMk h2.snd).contDiffWithinAt
  have hPu : ∀ u : ℂ, ‖u‖ = 1 → P (u, 0) = u := fun u hu => by simp [P, hu]
  have hFu : ∀ u : ℂ, ‖u‖ = 1 → F (u, 0) = G u := fun u hu => by
    simp only [F, hPu u hu, hu, one_smul]
  have hKW : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ {p : ℂ × ℝ | p.1 ≠ 0} ∩ P ⁻¹' O := by
    rintro ⟨u, t⟩ ⟨hu, rfl : t = 0⟩
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero), ?_⟩
    rw [mem_preimage, hPu u hu1]
    exact hcO hu
  -- the differential
  have hder : ∀ u ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ F (u, 0)) := fun u hu => by
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)
    have hN' : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) u :=
      (contDiffAt_norm (n := 1) ℝ hu0).differentiableAt (by simp)
    have hNu : fderiv ℝ (fun z : ℂ => ‖z‖) u u = 1 := hN'.fderiv_norm_self.trans hu1
    set N := fderiv ℝ (fun z : ℂ => ‖z‖) u
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => ?_
    have hq : HasDerivAt (fun r : ℝ => u + r • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add u
    have hqb : HasDerivAt (fun r : ℝ => r * b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
    have hν : HasDerivAt (fun r : ℝ => ‖u + r • a‖) (N a) 0 :=
      hN'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp)
    have hPq : HasDerivAt (fun r : ℝ => P (u + r • a, r * b)) (b • u - N a • u + a) 0 := by
      have h2 := (hqb.const_add 1).smul ((hν.inv (by simp [hu1])).smul hq)
      refine h2.congr_deriv ?_
      simp [hu1]
      ring
    have hG0 : HasFDerivAt G (fderiv ℝ G u) u :=
      ((hG.contDiffAt (hO.mem_nhds (hcO hu))).differentiableAt (by simp)).hasFDerivAt
    have hGq : HasDerivAt (fun r : ℝ => G (P (u + r • a, r * b)))
        (fderiv ℝ G u (b • u - N a • u + a)) 0 :=
      hG0.comp_hasDerivAt_of_eq 0 hPq (by simp [hPu u hu1])
    set ζ := b • u - N a • u + a
    have hFq : HasDerivAt (fun r : ℝ => F (u + r • a, r * b))
        (N a • (G u).1 + (fderiv ℝ G u ζ).1, (fderiv ℝ G u ζ).2) 0 := by
      refine ((hν.smul hGq.fst).prodMk hGq.snd).congr_deriv ?_
      simp [hPu u hu1, hu1, add_comm]
    have hFq' : HasDerivAt (fun r : ℝ => F (u + r • a, r * b)) (fderiv ℝ F (u, 0) (a, b)) 0 :=
      ((hF.contDiffAt (hW.mem_nhds (hKW (mk_mem_prod hu rfl)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hq.prodMk hqb) (by simp)
    have h2 := hFq.unique hFq'
    rw [hab] at h2
    have h3 : ⟪(G u).1, (fderiv ℝ G u ζ).1⟫_ℝ = 0 := by
      have h3 := inner_eq_zero_of_norm_eq_one hGq.fst ?_
      · simpa [hPu u hu1] using h3
      · have h4 := hPq.continuousAt.eventually (hO.mem_nhds (by simpa [hPu u hu1] using hcO hu))
        exact h4.mono fun r hr => h1 _ hr
    have h4 : N a = 0 := by
      have h4 : ⟪(G u).1, N a • (G u).1 + (fderiv ℝ G u ζ).1⟫_ℝ = ⟪(G u).1, 0⟫_ℝ :=
        congrArg (fun v : ℂ × ℝ => ⟪(G u).1, v.1⟫_ℝ) h2
      rwa [inner_add_right, real_inner_smul_right, h3, real_inner_self_eq_norm_sq, h1 u (hcO hu),
        one_pow, mul_one, add_zero, inner_zero_right] at h4
    have h5 : ζ = 0 := (injective_iff_map_eq_zero _).1 (hd u hu) ζ (by
      rw [h4, zero_smul, zero_add] at h2
      exact h2)
    have h6 : b • u + a = 0 := by simpa [ζ, h4] using h5
    have h7 : b = 0 := by
      have h7 := congrArg N h6
      rwa [map_add, map_smul, hNu, h4, map_zero, smul_eq_mul, mul_one, add_zero] at h7
    rw [h7, zero_smul, zero_add] at h6
    rw [h6, h7]
    rfl
  obtain ⟨τ, hKτ, hτW, hτF, hτ, hτ'⟩ := exists_openPartialHomeomorph_of_isCompact
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) (f := F)
    ((isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton) hW hKW (by
      rintro ⟨u, t⟩ ⟨hu, rfl : t = 0⟩ ⟨v, t⟩ ⟨hv, rfl : t = 0⟩ huv
      rw [hFu u (mem_sphere_zero_iff_norm.1 hu), hFu v (mem_sphere_zero_iff_norm.1 hv)] at huv
      exact Prod.ext (hinj hu hv huv) rfl) (by
      rintro ⟨u, t⟩ ⟨hu, rfl : t = 0⟩
      exact isLocalDiffeomorphAt_of_injective_fderiv (hW.mem_nhds (hKW (mk_mem_prod hu rfl))) hF
        (hder u hu))
  have hnorm : ∀ p ∈ τ.source, ‖(τ p).1‖ = ‖p.1‖ := fun p hp => by
    rw [hτF, norm_smul, h1 _ (hτW hp).2, norm_norm, mul_one]
  refine ⟨τ, ⟨contMDiffOn_iff_contDiffOn.1 hτ, contMDiffOn_iff_contDiffOn.1 hτ', hKτ, ?_,
    fun p hp => by rw [hnorm p hp], fun p hp => by rw [hnorm p hp]⟩, fun p hp =>
      ⟨(hτW hp).1, (hτW hp).2, congrFun hτF p⟩⟩
  rw [hτF, prod_singleton, image_image,
    image_congr fun u hu => hFu u (mem_sphere_zero_iff_norm.1 hu), him, prod_singleton]


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {κ : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M} {U : Set ℂ} {c : ℂ → M}

/-- **A meridian chart with given coordinates along the rim.** The chart of a disc can be changed so
that it continues a plane piece of the surface around the rim. -/
theorem exists_isMeridianChart_rim (he : IsMeridianChart κ e) (hc : IsLevelPlane κ U c)
    (hU : sphere 0 1 ⊆ U) (hrim : c '' sphere 0 1 = e '' (sphere 0 1 ×ˢ {0})) :
    ∃ e' : OpenPartialHomeomorph (ℂ × ℝ) M, IsMeridianChart κ e' ∧
      meridianDisc e' = meridianDisc e ∧ ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (sphere 0 1 ×ˢ {0}),
        ‖q.1‖ = 1 → e' q = c ((1 + q.2) • q.1) := by
  have hS : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ closedBall 0 1 ×ˢ {0} :=
    prod_mono_left sphere_subset_closedBall
  set O := U ∩ c ⁻¹' e.target
  have hO : IsOpen O := hc.contMDiffOn.continuousOn.isOpen_inter_preimage hc.isOpen e.open_target
  have hce : ∀ z ∈ sphere (0 : ℂ) 1, ∃ p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), e p = c z :=
    fun z hz => hrim.subset (mem_image_of_mem c hz)
  have hcO : sphere 0 1 ⊆ O := fun z hz => ⟨hU hz, by
    obtain ⟨p, hp, hpz⟩ := hce z hz
    rw [mem_preimage, ← hpz]
    exact e.map_source (he.disc_subset (hS hp))⟩
  set G : ℂ → ℂ × ℝ := fun z => e.symm (c z)
  have hG : ContDiffOn ℝ ∞ G O := contMDiffOn_iff_contDiffOn.1
    (he.contMDiffOn_symm.comp (hc.contMDiffOn.mono inter_subset_left) fun z hz => hz.2)
  have hGd : ∀ z ∈ O, Injective (fderiv ℝ G z) := fun z hz => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) G z :=
      ((hG.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (G z) :=
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hz.2))).mdifferentiableAt
        (by simp)
    have h3 := mfderiv_comp z h2 h1
    have h4 : e ∘ G =ᶠ[𝓝 z] c := by
      filter_upwards [hO.mem_nhds hz] with w hw using e.right_inv hw.2
    rw [h4.mfderiv_eq, mfderiv_eq_fderiv] at h3
    have h5 := hc.injective_mfderiv z hz.1
    rw [h3] at h5
    exact Injective.of_comp h5
  have him : G '' sphere 0 1 = sphere 0 1 ×ˢ {0} := by
    rw [show G = e.symm ∘ c from rfl, image_comp, hrim]
    exact e.symm_image_image_of_subset_source (hS.trans he.disc_subset)
  obtain ⟨τ, hτ, hτG⟩ := exists_isRimGerm hO hcO hG (fun z hz => hGd z (hcO hz))
    (fun z hz w hw hzw => hc.injOn (hU hz) (hU hw) (e.symm.injOn (hcO hz).2 (hcO hw).2 hzw))
    (fun z hz => by
      have h1 := he.eq_zero_iff _ (e.map_target hz.2)
      rw [e.right_inv hz.2] at h1
      exact h1.1 (hc.apply_eq_zero z hz.1)) him
  obtain ⟨b, hb, hbij, hbτ⟩ := hτ.exists_filling (by
    have h1 : ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), ((w, (0 : ℝ)) : ℂ × ℝ) ∈ τ.source :=
      (τ.open_source.preimage (continuous_id.prodMk continuous_const)).mem_nhdsSet.2 fun w hw =>
        hτ.subset_source ⟨hw, rfl⟩
    filter_upwards [h1] with w hw
    obtain ⟨hw0, -, hwτ⟩ := hτG _ hw
    rw [hwτ]
    have h2 : (1 + (0 : ℝ)) • ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, add_zero, one_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    exact (him.subset (mem_image_of_mem G h2)).2)
  -- the function on the new chart
  have hV : ∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)),
      (0 < κ (e (b p)) ↔ ‖p.1‖ < 1) ∧ (κ (e (b p)) = 0 ↔ ‖p.1‖ = 1) := by
    refine mem_nhdsSet_iff_forall.2 fun p hp => ?_
    rcases (mem_closedBall_zero_iff.1 hp.1).lt_or_eq with hp1 | hp1
    · have h1 := hbij.mapsTo hp
      have h2 : ‖(b p).1‖ < 1 := (mem_closedBall_zero_iff.1 h1.1).lt_of_ne fun h2 => by
        obtain ⟨q, hq, hqp⟩ := hτ.image_eq.superset
          (mk_mem_prod (mem_sphere_zero_iff_norm.2 h2) h1.2)
        have h3 : q = p := hbij.injOn (hS hq) hp ((hbτ.self_of_nhdsSet q hq).trans hqp)
        exact hp1.ne (h3 ▸ mem_sphere_zero_iff_norm.1 hq.1)
      have h3 := (hb p hp).contMDiffAt.continuousAt
      filter_upwards [h3.eventually_mem (e.open_source.mem_nhds (he.disc_subset h1)),
        h3.fst.norm.eventually_lt_const h2,
        (continuous_fst.norm.continuousAt (x := p)).eventually_lt_const hp1] with q hq hq1 hq2
      rw [he.pos_iff _ hq, he.eq_zero_iff _ hq]
      exact ⟨iff_of_true hq1 hq2, iff_of_false hq1.ne hq2.ne⟩
    · have h1 : p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨mem_sphere_zero_iff_norm.2 hp1, hp.2⟩
      have h2 := hτ.subset_source h1
      filter_upwards [mem_nhdsSet_iff_forall.1 hbτ p h1, τ.open_source.mem_nhds h2,
        (τ.continuousAt h2).eventually_mem (e.open_source.mem_nhds (he.disc_subset (hS
          (hτ.image_eq.subset (mem_image_of_mem τ h1)))))] with q hq hqτ hqe
      rw [hq, he.pos_iff _ hqe, he.eq_zero_iff _ hqe]
      exact ⟨hτ.lt_iff q hqτ, hτ.eq_iff q hqτ⟩
  obtain ⟨e', hDe', he'V, he'b, hs, hs'⟩ := exists_openPartialHomeomorph_of_isCompact
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (f := e ∘ b)
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_singleton) isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hV)
    (e.injOn.comp hbij.injOn fun p hp => he.disc_subset (hbij.mapsTo hp)) fun p hp =>
      (hb p hp).comp _ _ (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e he.contMDiffOn
        he.contMDiffOn_symm (he.disc_subset (hbij.mapsTo hp)))
  refine ⟨e', ⟨hs, hs', hDe', fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_⟩
  · rw [he'b]
    exact (interior_subset (he'V hp)).1
  · rw [he'b]
    exact (interior_subset (he'V hp)).2
  · rw [meridianDisc, he'b, image_comp, hbij.image_eq, meridianDisc]
  · filter_upwards [hbτ, τ.open_source.mem_nhdsSet.2 hτ.subset_source] with q hq hqτ hq1
    obtain ⟨-, h1, h2⟩ := hτG q hqτ
    rw [he'b, comp_apply, hq, h2]
    simp only [hq1, inv_one, one_smul] at h1 ⊢
    exact e.right_inv h1.2

end FurtherProofs.KuperbergFramed
