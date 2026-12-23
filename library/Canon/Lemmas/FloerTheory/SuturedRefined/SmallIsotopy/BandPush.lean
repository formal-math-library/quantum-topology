/-
An isotopy of the surface that carries the cores of bands to their small waves.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Manifold.OneManifold.Oriented

/-!
# Pushing the cores of bands

A translate or a finger of circles replaces the cores of a family of bands by the graphs of small
multiples of a fixed wave.  All these multiples are reached by one isotopy of compact support
inside the bands, after an arbitrarily short time when the multiple is small.

## Main results

* `FarFloer.Sutured.exists_bandPush`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FarFloer.Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S] {n : ℕ} {G : Fin n → ℝ × ℝ → S} {K : Set S}

/-- **Pushing the cores to the waves.**  For `|a| < 1` an isotopy of compact support off `K`
carries the cores, within any given time, onto the waves of all small multiples of `a`. -/
theorem exists_bandPush (hG : IsBandFamily K G) {a : ℝ} (ha : |a| < 1) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L K ∧ ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      ∀ ε > (0 : ℝ), ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) ε,
        ∀ i, A.map s '' range (bandCurve G 0 i) = range (bandCurve G (a * τ, 0) i) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  set L : Set S := ⋃ i, G i '' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-b) b) with hLdef
  have hL : IsCompact L := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hG.isBand i).contMDiff.continuous
  have hLK : Disjoint L K := disjoint_left.2 fun x hx hxK => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hG.notMem i p ((abs_le.2 hp.2).trans_lt hb) hxK
  -- the open strips lie in the interior
  have hint : ∀ i θ y, |y| < b → G i (θ, y) ∈ interior L := fun i θ y hy => by
    have hloc := (hG.isBand i).isLocalDiffeomorphAt (θ, y) (hy.trans hb)
    obtain ⟨Φ, hmem, heq⟩ := hloc
    refine mem_interior.2 ⟨Φ '' (Φ.source ∩ {p : ℝ × ℝ | |p.2| < b}), ?_,
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Φ.open_source.inter (isOpen_lt (continuous_snd.abs) continuous_const))
        inter_subset_left, ⟨(θ, y), ⟨hmem, hy⟩, (heq hmem).symm⟩⟩
    rintro _ ⟨p, ⟨hps, hpb⟩, rfl⟩
    rw [show Φ p = G i p from (heq hps).symm]
    have hper : Periodic (fun u => G i (u, p.2)) (2 * π) := fun u => (hG.isBand i).periodic u p.2
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
    exact mem_iUnion.2 ⟨i, (u, p.2), ⟨Ico_subset_Icc_self hu, abs_le.1 hpb.le⟩, he.symm⟩
  -- the moving circles
  set F : Fin n → ℝ → Circle → S := fun i t => bandCurve G (a * Real.sin t, 0) i
  have hsmall : ∀ t, |a * Real.sin t| + |(0 : ℝ)| < 1 := fun t => by
    rw [abs_zero, add_zero, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one t)).trans_lt ha
  have hsys : ∀ t, IsCircleSystem K (waveGraph G (a * Real.sin t, 0)) := fun t =>
    hG.isCircleSystem_waveGraph (hsmall t)
  have hexp : ∀ i t θ, F i t (Circle.exp θ) = waveGraph G (a * Real.sin t, 0) i θ := fun i t θ =>
    Manifold.circleDescent_exp ((hsys t).periodic i) θ
  have hinj : ∀ t i j u v, F i t u = F j t v → i = j ∧ u = v := fun t i j u v huv => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    rw [hexp, hexp] at huv
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 ((hsys t).disjoint hne) (mem_range_self x) ⟨y, huv.symm⟩
    obtain ⟨k, hk⟩ := (hsys t).injective i x y huv
    exact ⟨rfl, Circle.exp_eq_exp.2 ⟨k, by linarith⟩⟩
  have hoff : ∀ i t u, F i t u ∉ (interior L)ᶜ := fun i t u h => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [hexp] at h
    refine h (hint i x _ ((abs_wave_le _ x).trans_lt ?_))
    rw [abs_zero, add_zero, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one t)).trans_lt hab
  have hsheet : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (BP.sheet (F i)) := fun i => by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, wave (a * Real.sin q.1, 0) q.2) := by
      simp only [wave]
      fun_prop
    exact ((hG.isBand i).contMDiff.comp h.contMDiff).congr fun q => hexp i q.1 q.2
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ' => BP.sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0 :=
    fun i t θ => by
      have h := (hsys t).velocity_ne_zero i θ
      rwa [show waveGraph G (a * Real.sin t, 0) i = fun θ' => BP.sheet (F i) (t, θ') from
        funext fun θ' => (hexp i t θ').symm] at h
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, hfix, hcarry⟩ := BP.exists_diffeotopy_of_movingCircles
    isOpen_interior.isClosed_compl hL (by rw [compl_compl]; exact interior_subset) hsheet hne hinj
    hoff
  refine ⟨L, hL, hLK, ⟨Ψ, hΨ, hΨ', hΨ0,
    fun t z hz => hfix t z fun h => hz (interior_subset h)⟩, fun ε hε => ?_⟩
  -- small multiples are reached early
  have hcont : Continuous fun s => Real.sin (Real.smoothTransition s) :=
    Real.continuous_sin.comp Real.smoothTransition.continuous
  have hpos : 0 < Real.sin (Real.smoothTransition ε) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.smoothTransition.pos_of_pos hε)
      ((Real.smoothTransition.le_one ε).trans_lt (by linarith [Real.pi_gt_three]))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_le_nhds hpos)] with τ (h0 : 0 ≤ τ) hτ
  obtain ⟨s, hs, hsτ⟩ := intermediate_value_Icc hε.le hcont.continuousOn
    (show τ ∈ Icc _ _ from ⟨by simpa [Real.smoothTransition.zero_of_nonpos le_rfl] using h0, hτ⟩)
  refine ⟨s, hs, fun i => ?_⟩
  rw [← range_comp]
  refine congrArg range (funext fun u => ?_)
  have h := hcarry i s u
  simp only [F, Real.sin_zero, mul_zero] at h
  rw [comp_apply]
  exact h.trans (by simp only [show Real.sin (Real.smoothTransition s) = τ from hsτ])

end FarFloer.Sutured

end
