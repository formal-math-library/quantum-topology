/-
Bands round one family of circles in which a second family consists of radii.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves

/-!
# The setting of a small translate

For two crossing families `a`, `b` of embedded circles and a point `z` off `b` there are disjoint
bands about the circles of `b`, off `z`, with those circles as cores and the circles of `a` as
radii, and an angle that is no crossing level modulo a half turn.  Waves with that phase are
small translates of `b` that meet no crossing of `a` and `b`.

## Main results

* `FloerAnalysis.SmallTranslate.IsSetting`: the setting.
* `FloerAnalysis.SmallTranslate.exists_isSetting`: it exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand IsBandFamily bandCurve bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Disjoint bands off `z` with the circles of `b` as cores and those of `a` as radii at the
levels `L`, and a phase `φ` off those levels modulo `π`. -/
structure IsSetting (a b : Fin d → Circle → S) (z : S) (G : Fin d → ℝ × ℝ → S)
    (L : Fin d → Fin d → Set ℝ) (φ : ℝ) : Prop where
  bands : IsBandFamily {z} G
  core : bandCurve G 0 = b
  radial : ∀ j, Surgery.IsRadialFamily (G j) a (L j)
  phase : ∀ j i s, s ∈ L j i → Real.sin (s - φ) ≠ 0

/-- The isolated levels of finitely many radial families leave an angle off them modulo `π`. -/
theorem exists_phase {ι : Type*} [Countable ι] {L : ι → Set ℝ}
    (hL : ∀ i, ∀ x ∈ L i, ∀ᶠ y in 𝓝 x, y ∈ L i → y = x) :
    ∃ φ : ℝ, ∀ i, ∀ s ∈ L i, Real.sin (s - φ) ≠ 0 := by
  have hc : ∀ i, (L i).Countable := fun i => by
    have : DiscreteTopology (L i) := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨x, hx⟩
      obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hL i x hx)
      refine ⟨U, hUo, Set.ext fun y => ⟨fun hy => Subtype.ext (hU y hy y.2), fun hy => ?_⟩⟩
      obtain rfl : y = ⟨x, hx⟩ := hy
      exact hxU
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ ∉ ⋃ i, ⋃ k : ℤ, (fun s => s - k * π) '' L i := by
    by_contra! h
    refine Cardinal.not_countable_real ?_
    rw [show (univ : Set ℝ) = ⋃ i, ⋃ k : ℤ, (fun s => s - k * π) '' L i from
      (eq_univ_of_forall h).symm]
    exact countable_iUnion fun i => countable_iUnion fun k => (hc i).image _
  refine ⟨φ, fun i s hs h0 => hφ ?_⟩
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, s, hs, by dsimp only; linarith⟩⟩

variable [RiemannSurface S] [CompactSpace S]

/-- **The setting exists.** -/
theorem exists_isSetting {a b : Fin d → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hda : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hab : CurveFamily.Crosses a b) {z : S} (hzb : ∀ i, z ∉ range (b i)) :
    ∃ G L φ, IsSetting a b z G L φ := by
  have hγ := Isotopy.isCircleSystem_comp_exp hb hdb (K := {z})
    fun i => disjoint_singleton_right.2 (hzb i)
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hγ.contMDiff hγ.periodic
    hγ.velocity_ne_zero hγ.injective hγ.disjoint (isClosed_singleton (x := z))
    fun i => disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hγ.notMem i θ
  have hcore : ∀ j s, b j (Circle.exp s) = G j (s, 0) := fun j s => (hG0 j s).symm
  have hstr : ∀ j, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ G' : ℝ × ℝ → S, IsBand G' ∧
      (∀ s, G' (s, 0) = G j (s, 0)) ∧
      (∃ σ : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G j (σ p, η * p.2)) ∧
      Surgery.IsRadialFamily G' a fun i => {s | G j (s, 0) ∈ range (a i)} := by
    intro j
    obtain ⟨η, hη, hη1, G', hG', hG'0, ⟨σ, -, -, -, hσ⟩, hrad⟩ :=
      (hG j).exists_straighten ha
        (fun i k s hi hk => by_contra fun h => disjoint_left.1 (hda h) hi hk)
        fun i u s hus => by
          rw [← (hG j).velocity_eq (((hb j).contMDiff.comp contMDiff_circleExp).of_le (by simp))
            (q := fun t => (t, (0 : ℝ))) ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
            (Eventually.of_forall (hcore j))]
          exact hab i j u _ (hus.trans (hcore j s).symm)
    exact ⟨η, hη, hη1, G', hG', hG'0, ⟨σ, hσ⟩, hrad⟩
  choose η hη hη1 G' hG' hG'0 hG'σ hrad using hstr
  choose σ hσ using hG'σ
  have hstrip : ∀ j (p : ℝ × ℝ), |p.2| < 1 → |η j * p.2| < 1 := fun j p hp => by
    rw [abs_mul, abs_of_pos (hη j)]
    nlinarith [abs_nonneg p.2, hη1 j, hη j]
  have hfam : IsBandFamily {z} G' := ⟨hG', fun i j p q hp hq h => by
      rw [hσ i p hp, hσ j q hq] at h
      exact hGd i j _ _ (hstrip i p hp) (hstrip j q hq) h,
    fun i p hp => by rw [hσ i p hp]; exact hGK i _ (hstrip i p hp)⟩
  obtain ⟨φ, hφ⟩ := exists_phase (L := fun q : Fin d × Fin d =>
    {s | G q.1 (s, 0) ∈ range (a q.2)}) fun q => (hrad q.1).discrete q.2
  refine ⟨G', fun j i => {s | G j (s, 0) ∈ range (a i)}, φ, hfam, funext fun j => funext fun u => ?_,
    hrad, fun j i s hs => hφ (j, i) s hs⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [bandCurve, Manifold.circleDescent_exp (γ := Isotopy.waveGraph G' 0 j) fun t => by
    simp only [Isotopy.waveGraph, Isotopy.periodic_wave 0 t, (hG' j).periodic]]
  simp [Isotopy.waveGraph, Isotopy.wave, hG'0, hcore]

end FloerAnalysis.SmallTranslate

end
