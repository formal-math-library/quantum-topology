/-
Lemmas only: the generators of a pair and their copies at a small wave of its second family.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.RadialWaves
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Regions
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.Segment
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Copies of the generators at a small wave

Let the first family consist of fibres in bands about the second, off the zeros of a wave.  For
small multiples of the wave the generators correspond along the fibres, and in either order the
points of a generator and its copy are vertices of triangular regions at the top of the core and
the wave.  Points off the bands that meet every region of the pair meet every region of the pair
of the wave.

## Main results

* `FurtherTheory.FloerNaturality.eventually_exists_copies`: the copies.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave abs_wave_le)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ} {a : Fin d → Circle → S} {K : Set S} {G : Fin d → ℝ × ℝ → S}
  {L : Fin d → Fin d → Set ℝ} {u : ℝ × ℝ} [Nonempty (Fin d)]

/-- **Copies of the generators at small multiples of a wave.** -/
theorem eventually_exists_copies (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hac : IsCurveFamily a) (hG : IsBandFamily K G)
    (hrad : ∀ j, Surgery.IsRadialFamily (G j) a (L j)) (hab : Crosses a (bandCurve G 0))
    (hu : ∀ j i, ∀ s ∈ L j i, wave u s ≠ 0) :
    ∃ ε > 0, ∀ᶠ A in 𝓝[>] (0 : ℝ),
      (∃ e : ↥(torus (range ∘ a) ∩ torus (range ∘ bandCurve G 0)) ≃
          ↥(torus (range ∘ a) ∩ torus (range ∘ bandCurve G (A • u))),
        ∀ x, ∃ (τ : Equiv.Perm (Fin d)) (r r' : Fin d → S), x.1 = SymmetricProductSpace.mk r ∧
          (e x).1 = SymmetricProductSpace.mk r' ∧
          ∀ k, HasWaveRegion' G a ε 0 (A • u) k (τ k) (r k) (r' k) ∧
            HasWaveRegion' G a ε (A • u) 0 k (τ k) (r' k) (r k)) ∧
      ∀ Q ⊆ K, MeetsEveryRegion (range ∘ a) (range ∘ bandCurve G 0) Q →
        MeetsEveryRegion (range ∘ a) (range ∘ bandCurve G (A • u)) Q := by
  classical
  set b := bandCurve G 0 with hb
  have hbc : IsCurveFamily b := hG.isCurveFamily_bandCurve (by simp)
  have hbe : ∀ i t, b i (Circle.exp t) = G i (t, 0) := fun i t => by
    rw [hb, hG.bandCurve_exp (by simp)]
    simp [wave]
  have hw0 : ∀ A : ℝ, A • (0 : ℝ × ℝ) = 0 := smul_zero
  set X := circleSet a ∩ circleSet b
  have hXfin : X.Finite := FloerAnalysis.finite_curves_inter hac hbc hab
  have htr : Isotopy.IsTransverse (fun i => a i ∘ Circle.exp) fun i => b i ∘ Circle.exp :=
    Isotopy.isTransverse_comp_exp ha
      (hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent hab
  -- the crossings
  have hloc : ∀ p ∈ X, ∃ (m i : Fin d) (s : ℝ) (ε : ℝ), p ∈ range (a m) ∧ p = G i (s, 0) ∧ 0 < ε ∧
      ∀ᶠ A in 𝓝[>] (0 : ℝ), |(A • u).1| + |(A • u).2| < 1 →
        G i (s, wave (A • u) s) ∈ range (a m) →
        HasWaveRegion' G a ε 0 (A • u) m i p (G i (s, wave (A • u) s)) ∧
          HasWaveRegion' G a ε (A • u) 0 m i (G i (s, wave (A • u) s)) p := by
    rintro p ⟨hpA, hpB⟩
    obtain ⟨m, z, hz⟩ := mem_iUnion.1 hpA
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hpB
    obtain ⟨s, rfl⟩ := Circle.exp_surjective t
    rw [hbe] at ht
    have hsL : s ∈ L i m := ((hrad i).mem_iff m (s, 0) (by simp)).1 (ht ▸ ⟨_, hz⟩)
    have h0 : a m (Circle.exp σ) = G i (s, 0) := hz.trans ht.symm
    have htr' := htr m i σ s (h0.trans (hbe i s).symm)
    simp only [show b i ∘ Circle.exp = fun t => G i (t, 0) from funext (hbe i)] at htr'
    have hwu : wave u s ≠ wave 0 s := by simpa [wave] using hu i m s hsL
    obtain ⟨N₁, hN₁, ε₁, hε₁, h₁⟩ := exists_region_of_waves i (hG.isBand i) hac m h0 htr' hwu.symm
    obtain ⟨N₂, hN₂, ε₂, hε₂, h₂⟩ := exists_region_of_waves i (hG.isBand i) hac m h0 htr' hwu
    have hcont : Tendsto (fun A : ℝ => G i (s, wave (A • u) s)) (𝓝[>] 0) (𝓝 (G i (s, 0))) := by
      refine Tendsto.mono_left (Continuous.tendsto' ?_ _ _ ?_) nhdsWithin_le_nhds
      · refine (hG.isBand i).contMDiff.continuous.comp (continuous_const.prodMk ?_)
        simp only [wave_smul]
        fun_prop
      · simp [wave]
    refine ⟨m, i, s, min ε₁ ε₂, ⟨_, hz⟩, ht.symm, lt_min hε₁ hε₂, ?_⟩
    filter_upwards [h₁, h₂, hcont.eventually hN₁, hcont.eventually hN₂] with A h₁ h₂ hA₁ hA₂ hA1 hm
    have hexp : ∀ t, bandCurve G (A • u) i (Circle.exp t) = G i (t, wave (A • u) t) :=
      hG.bandCurve_exp hA1 i
    have hexp0 : ∀ t, bandCurve G 0 i (Circle.exp t) = G i (t, wave (A • (0 : ℝ × ℝ)) t) :=
      fun t => by rw [hw0, hG.bandCurve_exp (by simp)]
    have hp0 : p ∈ range (a m) ∩ range (bandCurve G 0 i) := ⟨⟨_, hz⟩, Circle.exp s, by
      rw [hexp0, hw0, ← ht]
      simp [wave]⟩
    have hp1 : G i (s, wave (A • u) s) ∈ range (a m) ∩ range (bandCurve G (A • u) i) :=
      ⟨hm, Circle.exp s, hexp s⟩
    constructor
    · obtain ⟨K', E, Φ, Ψ, φ, hR, hK, h3, h4, h5⟩ := h₁ _ _ hexp0 hexp p hp0
        (ht ▸ mem_of_mem_nhds hN₁) _ hp1 hA₁
      rw [hw0] at hK h5
      exact ⟨K', E, Φ, Ψ, φ, hR, hK.trans (image_mono fun q hq =>
        ⟨hq.1, (sub_le_sub (min_le_left ε₁ ε₂) (by norm_num)).trans_lt hq.2⟩), h3, h4, h5⟩
    · obtain ⟨K', E, Φ, Ψ, φ, hR, hK, h3, h4, h5⟩ := h₂ _ _ hexp hexp0 _ hp1 hA₂ p hp0
        (ht ▸ mem_of_mem_nhds hN₂)
      rw [hw0] at hK h5
      exact ⟨K', E, Φ, Ψ, φ, hR, hK.trans (image_mono fun q hq =>
        ⟨hq.1, (sub_le_sub (min_le_right ε₁ ε₂) (by norm_num)).trans_lt hq.2⟩), h3, h4, h5⟩
  choose! mp ip sp εp hmp hsp hεp hreg using hloc
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ p ∈ X, ε ≤ εp p :=
    (((hXfin.eventually_all.2 fun p hp => eventually_le_nhds (hεp p hp)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp
      fun e he => ⟨he.2, he.1⟩
  have htend : Tendsto (fun A : ℝ => A • u) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ u)).mono_left
      nhdsWithin_le_nhds
  have hlt : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), |v.1| + |v.2| < 1 :=
    (Continuous.tendsto' (by fun_prop) (0 : ℝ × ℝ) 0 (by simp)).eventually_lt_const one_pos
  refine ⟨ε, hε, ?_⟩
  filter_upwards [htend.eventually (eventually_exists_waveHomeomorph hG), htend.eventually hlt,
    hXfin.eventually_all.2 hreg] with A ⟨e, hecore, hefix, hekeep⟩ hA1 hA
  have hkeep : ∀ m x, e x ∈ range (a m) ↔ x ∈ range (a m) := fun m x =>
    hekeep (range (a m)) (fun j => L j m) (fun j p hp => (hrad j).mem_iff m p hp) x
  have hcarry : ∀ i x, e x ∈ range (b i) ↔ x ∈ range (bandCurve G (A • u) i) := fun i x => by
    have e1 : range (b i) = range fun t => G i (t, 0) := by
      rw [← Circle.exp_surjective.range_comp]
      exact congrArg range (funext (hbe i))
    rw [e1, hG.range_bandCurve]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, e.injective ((hecore i t).trans ht)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hecore i t).symm⟩
  refine ⟨?_, fun Q hQK hQ x hx => ?_⟩
  · have hTb : ∀ x i, e.symm x ∈ range (bandCurve G (A • u) i) ↔ x ∈ range (b i) := fun x i => by
      rw [← hcarry, e.apply_symm_apply]
    have hTa : ∀ x i, e.symm x ∈ range (a i) ↔ x ∈ range (a i) := fun x i => by
      rw [← hkeep, e.apply_symm_apply]
    obtain ⟨E, hE⟩ := HS.exists_generatorEquiv (A := range ∘ a) (B := range ∘ b)
      (C := range ∘ bandCurve G (A • u)) hac.disjoint
      (hG.isCurveFamily_bandCurve hA1).disjoint (T := e.symm)
      ⟨fun x hx => by simpa [hTa, hTb] using hx, e.symm.injective.injOn, fun x hx =>
        ⟨e x, by simpa [hkeep, hcarry] using hx, e.symm_apply_apply x⟩⟩
      fun p _ k => ⟨(hTa p k).2, (hTb p k).2⟩
    refine ⟨E, fun x => ?_⟩
    obtain ⟨x, ⟨r, hr, rfl⟩, r', hr', hrr'⟩ := x
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r' r).1 hrr'
    have hrb : ∀ k, r k ∈ range (b (τ k)) := fun k => by
      have h1 : r k = r' (τ k) := by rw [hτ]; rfl
      exact h1 ▸ hr' (τ k)
    refine ⟨τ, r, e.symm ∘ r, rfl, hE _ r hr rfl, fun k => ?_⟩
    have hX : r k ∈ X := ⟨mem_iUnion.2 ⟨k, hr k⟩, mem_iUnion.2 ⟨τ k, hrb k⟩⟩
    have hm : mp (r k) = k := by
      by_contra hne
      exact disjoint_left.1 (hac.disjoint hne) (hmp _ hX) (hr k)
    have hi : ip (r k) = τ k := by
      by_contra hne
      exact disjoint_left.1 (hbc.disjoint hne)
        ⟨Circle.exp (sp (r k)), (hbe _ _).trans (hsp _ hX).symm⟩ (hrb k)
    have hT : e.symm (r k) = G (ip (r k)) (sp (r k), wave (A • u) (sp (r k))) := by
      rw [e.symm_apply_eq, hecore]
      exact hsp _ hX
    have h := hA _ hX hA1 (by rw [← hT, hTa]; exact hmp _ hX)
    rw [← hT, hm, hi] at h
    obtain ⟨⟨K₁, E₁, Φ₁, Ψ₁, φ₁, hR₁, hK₁, h₁⟩, K₂, E₂, Φ₂, Ψ₂, φ₂, hR₂, hK₂, h₂⟩ := h
    exact ⟨⟨K₁, E₁, Φ₁, Ψ₁, φ₁, hR₁, hK₁.trans (image_mono fun q hq =>
        ⟨hq.1, (sub_le_sub (hεle _ hX) (by norm_num)).trans_lt hq.2⟩), h₁⟩,
      K₂, E₂, Φ₂, Ψ₂, φ₂, hR₂, hK₂.trans (image_mono fun q hq =>
        ⟨hq.1, (sub_le_sub (hεle _ hX) (by norm_num)).trans_lt hq.2⟩), h₂⟩
  · have himg : e '' (⋃ k, (range ∘ a) k ∪ (range ∘ bandCurve G (A • u)) k)ᶜ =
        (⋃ k, (range ∘ a) k ∪ (range ∘ b) k)ᶜ := by
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩ h
        refine hy ?_
        simpa [hkeep, hcarry] using h
      · intro hy
        refine ⟨e.symm y, fun h => hy ?_, e.apply_symm_apply y⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨k, hk.imp (fun h => ?_) fun h => ?_⟩
        · have := (hkeep k (e.symm y)).2 h
          rwa [e.apply_symm_apply] at this
        · have := (hcarry k (e.symm y)).2 h
          rwa [e.apply_symm_apply] at this
    have hex : e x ∉ ⋃ k, (range ∘ a) k ∪ (range ∘ b) k := by
      have : e x ∈ (⋃ k, (range ∘ a) k ∪ (range ∘ b) k)ᶜ := himg ▸ mem_image_of_mem e hx
      exact this
    obtain ⟨z, hzQ, hz⟩ := hQ (e x) hex
    refine ⟨z, hzQ, ?_⟩
    have hez : e z = z := hefix z fun i p hp h => hG.notMem i p hp (h ▸ hQK hzQ)
    rw [← himg, ← e.image_connectedComponentIn hx] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    rwa [e.injective (hyz.trans hez.symm)] at hy

end FurtherTheory.FloerNaturality

end
