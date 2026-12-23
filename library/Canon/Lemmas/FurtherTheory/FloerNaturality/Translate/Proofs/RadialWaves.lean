/-
Lemmas only: radial bands for finitely many circles, and the push of a small wave to the cores.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.BandPush
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Setting

/-!
# Small waves in radial bands

Finitely many circles that cross a family transversally, no two at one point, consist of fibres in
thin bands about the family.  The push along the fibres that lowers the height by a small wave
carries the graph of the wave to the cores, keeps every union of fibres and fixes what the bands
avoid.

## Main results

* `FurtherTheory.FloerNaturality.exists_radialBands`: the bands.
* `FurtherTheory.FloerNaturality.eventually_exists_waveHomeomorph`: the push.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.SmallTranslate
open FloerAnalysis.Isotopy (IsBand IsBandFamily wave abs_wave_le periodic_wave)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Radial bands off a closed set.**  Finitely many circles that cross a family, no two at one
point, are unions of fibres in bands about the family off a closed set, and some phase has its
zeros off them. -/
theorem exists_radialBands [CompactSpace S] {ι n : Type*} [Finite ι] [Finite n]
    {a : ι → Circle → S} {b : n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (huniq : ∀ i i' j, ∀ x ∈ range (b j), x ∈ range (a i) → x ∈ range (a i') → i = i')
    (htr : ∀ i j s t, a i s = b j t →
      ((starRingEnd ℂ) (velocity (a i) s) * velocity (b j) t).im ≠ 0)
    {K : Set S} (hK : IsClosed K) (hbK : ∀ j, Disjoint (range (b j)) K) :
    ∃ (G : n → ℝ × ℝ → S) (L : n → ι → Set ℝ) (φ : ℝ), IsBandFamily K G ∧
      (∀ j s, b j (Circle.exp s) = G j (s, 0)) ∧ (∀ j, Surgery.IsRadialFamily (G j) a (L j)) ∧
      ∀ j i, ∀ s ∈ L j i, Real.sin (s - φ) ≠ 0 := by
  have hγ := Isotopy.isCircleSystem_comp_exp hb hdb hbK
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hγ.contMDiff hγ.periodic
    hγ.velocity_ne_zero hγ.injective hγ.disjoint hK
    fun i => disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hγ.notMem i θ
  have hcore : ∀ j s, b j (Circle.exp s) = G j (s, 0) := fun j s => (hG0 j s).symm
  have hstr : ∀ j, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ G' : ℝ × ℝ → S, IsBand G' ∧
      (∀ s, G' (s, 0) = G j (s, 0)) ∧
      (∃ σ : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G j (σ p, η * p.2)) ∧
      Surgery.IsRadialFamily G' a fun i => {s | G j (s, 0) ∈ range (a i)} := by
    intro j
    obtain ⟨η, hη, hη1, G', hG', hG'0, ⟨σ, -, -, -, hσ⟩, hrad⟩ :=
      (hG j).exists_straighten ha
        (fun i k s hi hk => huniq i k j _ ⟨_, hcore j s⟩ hi hk)
        fun i u s hus => by
          rw [← (hG j).velocity_eq (((hb j).contMDiff.comp contMDiff_circleExp).of_le (by simp))
            (q := fun t => (t, (0 : ℝ))) ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
            (Eventually.of_forall (hcore j))]
          exact htr i j u _ (hus.trans (hcore j s).symm)
    exact ⟨η, hη, hη1, G', hG', hG'0, ⟨σ, hσ⟩, hrad⟩
  choose η hη hη1 G' hG' hG'0 hG'σ hrad using hstr
  choose σ hσ using hG'σ
  have hstrip : ∀ j (p : ℝ × ℝ), |p.2| < 1 → |η j * p.2| < 1 := fun j p hp => by
    rw [abs_mul, abs_of_pos (hη j)]
    nlinarith [abs_nonneg p.2, hη1 j, hη j]
  obtain ⟨φ, hφ⟩ := exists_phase (L := fun q : n × ι =>
    {s | G q.1 (s, 0) ∈ range (a q.2)}) fun q => (hrad q.1).discrete q.2
  refine ⟨G', fun j i => {s | G j (s, 0) ∈ range (a i)}, φ, ⟨hG', fun i j p q hp hq h => ?_,
    fun i p hp => by rw [hσ i p hp]; exact hGK i _ (hstrip i p hp)⟩,
    fun j s => by rw [hG'0, hcore], hrad, fun j i s hs => hφ (j, i) s hs⟩
  rw [hσ i p hp, hσ j q hq] at h
  exact hGd i j _ _ (hstrip i p hp) (hstrip j q hq) h

/-- For small waves some push lowers the height by the wave near the cores. -/
theorem eventually_exists_push : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ f : ℝ × ℝ → ℝ, IsPush (1 / 2) f ∧
    ∀ s t, |t| ≤ 1 / 4 → f (s, t) = t - wave v s := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmall : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), M * (|v.1| + |v.2|) < 1 :=
    (Continuous.tendsto' (by fun_prop) (0 : ℝ × ℝ) 0 (by simp)).eventually_lt_const one_pos
  filter_upwards [hsmall] with v hv
  refine ⟨fun p => p.2 - χ p.2 * wave v p.1, ⟨by norm_num, ?_, fun s t => ?_, fun s t ht => ?_,
    fun s t => ?_⟩, fun s t ht => ?_⟩
  · refine contDiff_snd.sub ((hχ.comp contDiff_snd).mul ?_)
    simp only [wave]
    fun_prop
  · simp only [periodic_wave v s]
  · simp [χ.zero_of_le_dist (x := t) (by simpa [Real.dist_eq, χ] using ht)]
  · have hd : HasDerivAt (fun u => u - χ u * wave v s) (1 - deriv χ t * wave v s) t :=
      (hasDerivAt_id' t).sub ((((hχ.differentiable (by simp)) t).hasDerivAt).mul_const _)
    show 0 < deriv (fun u => u - χ u * wave v s) t
    rw [hd.deriv]
    have h1 : |deriv χ t * wave v s| ≤ M * (|v.1| + |v.2|) := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using hM t) (abs_wave_le v s) (abs_nonneg _) hM0
    linarith [(abs_le.1 h1).2]
  · simp [χ.one_of_mem_closedBall (x := t) (by simpa [Real.dist_eq, χ] using ht)]

/-- **The push of a small wave** carries its graph to the cores, fixes what the bands avoid and
keeps every union of fibres. -/
theorem eventually_exists_waveHomeomorph {n : Type*} [Finite n] {K : Set S} {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ e : S ≃ₜ S, (∀ i s, e (G i (s, wave v s)) = G i (s, 0)) ∧
      (∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → e x = x) ∧
      ∀ (A : Set S) (L : n → Set ℝ), (∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ A ↔ p.1 ∈ L i)) →
        ∀ x, e x ∈ A ↔ x ∈ A := by
  have hsmall : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), |v.1| + |v.2| < 1 / 4 :=
    (Continuous.tendsto' (by fun_prop) (0 : ℝ × ℝ) 0 (by simp)).eventually_lt_const (by norm_num)
  filter_upwards [eventually_exists_push, hsmall] with v ⟨f, hf, hfv⟩ hv
  obtain ⟨e, he, hfix, -⟩ := exists_pushDiffeomorph hG hf
  have hw : ∀ s, |wave v s| < 1 / 4 := fun s => (abs_wave_le v s).trans_lt hv
  refine ⟨e.toHomeomorph, fun i s => ?_, hfix, fun A L hA x => ?_⟩
  · show e (G i (s, wave v s)) = _
    rw [he i _ ((hw s).trans (by norm_num)), hfv s _ (hw s).le, sub_self]
  · show e x ∈ A ↔ _
    by_cases hx : ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ≠ x
    · rw [hfix x hx]
    · push Not at hx
      obtain ⟨k, p, hp, rfl⟩ := hx
      rw [he k p hp, hA k _ hp, hA k _ (show |(p.1, f p).2| < 1 from hf.abs_lt_one hp)]

end FurtherTheory.FloerNaturality

end
