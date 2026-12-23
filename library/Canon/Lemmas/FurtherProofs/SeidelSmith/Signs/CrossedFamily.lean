/-
Continuous families of representatives in a crossed section.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.UniformEnds
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedRep

/-!
# Families in a crossed section

A continuous family of representatives in a crossed section is one in the manifold.

## Main results

* `SeidelSmith.IsCrossedSection.isContinuousFamily_crossedRep`: continuous families.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- Fields along a map that are continuous have a continuous sum. -/
theorem continuousOn_tangent_add {m : ℕ} {X P : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] [TopologicalSpace P] {u : P → X}
    {v w : P → Fin m → ℂ} {S : Set P}
    (hv : ContinuousOn (fun p => (⟨u p, v p⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X)) S)
    (hw : ContinuousOn (fun p => (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X)) S) :
    ContinuousOn (fun p => (⟨u p, v p + w p⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) X)) S := by
  intro p hp
  obtain ⟨h1, h2⟩ := (FiberBundle.continuousWithinAt_totalSpace _ _).1 (hv p hp)
  obtain ⟨-, h3⟩ := (FiberBundle.continuousWithinAt_totalSpace _ _).1 (hw p hp)
  refine (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨h1, ?_⟩
  have h4 : ∀ᶠ q in 𝓝[S] p, u q ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) (u p)).source :=
    h1.eventually_mem ((isOpen_extChartAt_source (u p)).mem_nhds (mem_extChartAt_source (u p)))
  refine (h2.add h3).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [h4] with q hq
  exact (trivializationAt_snd_eq hq _).trans ((map_add (chartDeriv (u p) (u q)) _ _).trans
    (congrArg₂ (· + ·) (trivializationAt_snd_eq hq _).symm (trivializationAt_snd_eq hq _).symm))

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X} {x y : Z}
  {φ : WhitneyClass Aα Aβ x y} {r : ℝ → StripRep d Z}

/-- The first blocks enter a block map with a bounded factor. -/
theorem norm_blockMap_sub_le (e : FibreSplitting d n m) (A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    ‖blockMap e A c - blockMap e A' c‖ ≤ ‖e.inl‖ * ‖e.fst‖ * ‖A - A'‖ := by
  have h1 : blockMap e A c - blockMap e A' c = e.inl.comp ((A - A').comp e.fst) := by
    simp only [blockMap, add_sub_add_right_eq_sub, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
  rw [h1, mul_assoc, mul_comm ‖e.fst‖]
  exact (e.inl.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

namespace IsCrossedSection

variable (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
include h

/-- At an end the family settles down uniformly in the manifold. -/
theorem hasUniformEnd_crossedRep (hc : StripRep.IsContinuousFamily r x y) {z : Z} {σ : ℤˣ}
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) :
    StripRep.HasUniformEnd (fun τ => crossedRep e c j N (r τ)) (j z) σ := by
  obtain ⟨l, hl, -, hlim⟩ := exists_frame_end hc hu he
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  set D := crossedDomain (d := d) (m := m) j z (j z)
  have hzD : ez z ∈ D := mem_crossedDomain (mem_extChartAt_source z) (mem_extChartAt_source (j z))
  have hDo : IsOpen D := isOpen_crossedDomain j z (j z)
  set Φ : (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
    fun q => crossedChartFrame e j N z (j z) q.1 * blockMap e q.2.1 (TR.endRotation c q.2.2)
  have hΦ : ∀ A s, ContinuousAt Φ (ez z, A, s) := fun A s =>
    (((h.contDiffOn_crossedChartFrame z (j z)).continuousOn.continuousAt
      (hDo.mem_nhds hzD)).comp (f := Prod.fst) (x := (ez z, A, s)) continuousAt_fst).mul
      ((contDiff_blockMap_pair e).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((TR.contDiff_endRotation c (n := 0)).continuous.comp
          (continuous_snd.comp continuous_snd)))).continuousAt
  have hχ : ContinuousAt (crossedChart (d := d) (m := m) j z (j z)) (ez z) :=
    (h.contDiffOn_crossedChart z (j z)).continuousOn.continuousAt (hDo.mem_nhds hzD)
  have hK : IsCompact ((fun a : ℝ × ℝ => (ez z, l a, a.2)) '' (Icc 0 1 ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuousOn_const.prodMk (hl.prodMk continuousOn_snd))
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt Φ
    (by rintro _ ⟨a, -, rfl⟩; exact hΦ _ _) (Metric.dist_mem_uniformity (half_pos hε)))
  obtain ⟨δ₂, hδ₂, hmap⟩ := Metric.continuousAt_iff.1 hχ (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hball⟩ := Metric.isOpen_iff.1 hDo _ hzD
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  obtain ⟨R₀, hR₀⟩ := hlim (δ / 2) (half_pos hδ)
  obtain ⟨R₁, hR₁⟩ := hu (ε / (‖e.inl‖ * ‖e.fst‖ + 1)) (by positivity)
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      j ((r τ).map p) ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) (j z)).source ∧
      ‖extChartAt 𝓘(ℝ, Fin m → ℂ) (j z) (j ((r τ).map p)) - crossedChart j z (j z) (ez z)‖ <
        ε / 2 ∧
      ‖(crossedRep e c j N (r τ)).frameInChart (j z) p - Φ (ez z, l (τ, p.1), p.1)‖ < ε / 2 := by
    intro τ hτ p hp hpR
    obtain ⟨h1, h2, h3⟩ := hR₀ τ hτ p hp hpR
    have h4 : dist (ez ((r τ).map p)) (ez z) < δ := by
      rw [dist_eq_norm]
      exact h2.trans_lt (half_lt_self hδ)
    have h5 := (hball (Metric.mem_ball.2
      (h4.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).2
    rw [mem_preimage, Function.comp_apply, ez.left_inv h1] at h5
    refine ⟨h5, ?_, ?_⟩
    · have h6 := hmap (h4.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at h6
      refine (congrArg (fun v => ‖v - _‖) ?_).trans_lt h6
      show _ = extChartAt 𝓘(ℝ, Fin m → ℂ) (j z) (j (ez.symm (ez ((r τ).map p))))
      rw [ez.left_inv h1]
    · have h6 : dist (ez z, l (τ, p.1), p.1)
          (ez ((r τ).map p), (r τ).frameInChart z p, p.1) < δ₁ := by
        refine lt_of_lt_of_le ?_ (min_le_left δ₁ (min δ₂ δ₃))
        rw [dist_comm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm ((r τ).frameInChart z p)]
        exact max_lt h4 (max_lt (h3.trans_lt (half_lt_self hδ)) hδ)
      have h7 : dist (Φ _) (Φ _) < ε / 2 := hclose h6 ⟨(τ, p.1), ⟨hτ, hp.1⟩, rfl⟩
      rw [dist_comm, dist_eq_norm] at h7
      rwa [h.frameInChart_crossedRep h1 h5]
  refine ⟨max R₀ R₁, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpt τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  obtain ⟨-, h2', h3'⟩ := hpt τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht')
  obtain ⟨-, -, -, h4⟩ := hR₁ τ hτ s hs t t' ((le_max_right _ _).trans ht)
    ((le_max_right _ _).trans ht')
  refine ⟨h1, ?_, ?_, ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (crossedChart j z (j z) (ez z)) _).trans_lt ?_
    rw [norm_sub_rev (crossedChart j z (j z) (ez z))]
    exact (add_lt_add h2 h2').trans_eq (add_halves ε)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ (ez z, l (τ, s), s)) _).trans_lt ?_
    rw [norm_sub_rev (Φ (ez z, l (τ, s), s))]
    exact (add_lt_add h3 h3').trans_eq (add_halves ε)
  · refine (norm_blockMap_sub_le e _ _ _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at h4
    refine lt_of_le_of_lt ?_ h4
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- **A continuous family in a crossed section is one in the manifold.** -/
theorem isContinuousFamily_crossedRep (hc : StripRep.IsContinuousFamily r x y)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) :
    StripRep.IsContinuousFamily (fun τ => crossedRep e c j N (r τ)) (j x) (j y) := by
  refine ⟨?_, ?_, h.hasUniformEnd_crossedRep hc hc.2.2.1 fun τ hτ => (hr τ hτ).2.2.2.2.2.1,
    h.hasUniformEnd_crossedRep hc hc.2.2.2 fun τ hτ => (hr τ hτ).2.2.2.2.2.2⟩
  · have h1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin m → ℂ) => (⟨(r a.1).map a.2.1,
        (r a.1).frame a.2.1 (e.fst a.2.2)⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z))
        (Icc 0 1 ×ˢ (strip ×ˢ univ)) :=
      hc.1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin m → ℂ) => (a.1, a.2.1, e.fst a.2.2))
        (by fun_prop) fun a ha => ⟨ha.1, ha.2.1, mem_univ _⟩
    have h2 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin m → ℂ) => (r a.1).map a.2.1)
        (Icc 0 1 ×ˢ (strip ×ˢ univ)) :=
      (FiberBundle.continuous_proj (Fin d → ℂ)
        (TangentSpace 𝓘(ℝ, Fin d → ℂ) : Z → Type _)).comp_continuousOn h1
    have h3 : Continuous fun a : ℝ × (ℝ × ℝ) × (Fin m → ℂ) =>
        TR.endRotation c a.2.1.1 (e.snd a.2.2) :=
      ((TR.contDiff_endRotation c (n := 0)).continuous.comp (by fun_prop)).clm_apply (by fun_prop)
    refine (continuousOn_tangent_add ((h.contMDiff.contMDiff_tangentMap
      (m := ∞) le_rfl).continuous.comp_continuousOn h1)
        (h.contMDiff_normal.continuous.comp_continuousOn (h2.prodMk h3.continuousOn))).congr
      fun a _ => ?_
    refine (Bundle.TotalSpace.mk_inj (F := Fin m → ℂ)).2 ?_
    let D : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) :=
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j ((r a.1).map a.2.1)
    show D (e.fst (blockMap e _ _ a.2.2)) + N _ (e.snd (blockMap e _ _ a.2.2)) = _
    rw [fst_blockMap, snd_blockMap]
    rfl
  · exact (contDiff_blockMap e (diagI c)).continuous.comp_continuousOn hc.2.1

end IsCrossedSection

end SeidelSmith
