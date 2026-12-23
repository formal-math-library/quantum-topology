/-
Lemmas only: the two small triangles at a crossing in a slide of lower circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.PushedRegion
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.MovingRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Waves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# The regions of a slide of lower circles

At a crossing of a lower circle with an upper one a small wave of the bands has one crossing
nearby.  With the two crossings and the zero of the wave at `0` the lower circle and the wave
bound a small triangle, and so do the wave and the band sum with the zero at `π`, because there
the band sum runs along the lower circle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isTranslateRegion_of_arcs`: a region serves any circles
  along its arcs.
* `FloerTheory.BorderedUniqueness.Lower.eventually_strip_bandSum`: near a part of a core that
  stays in the band sum there is no other part of it.
* `FloerTheory.BorderedUniqueness.Lower.exists_slideRegions`: the two regions.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.ClassMaslov Manifold3 FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave)
open FarFloer.Based (BasedDiagram)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A region serves any circles along its arcs**: the graphs of `f` and `h` are the parameters
of the second and third curve, and the new circles contain their parts over the angles in `I`. -/
theorem isTranslateRegion_of_arcs {G : ℝ × ℝ → S} (hG : IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {A : Set S} {α β γ : Circle → S} {K E : Set S}
    {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (hR : IsTranslateRegion A α β γ K E Φ Ψ φ) {f h : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hfp : Periodic f (2 * π)) (hfs : ∀ s, |f s| < 1)
    (hh : Differentiable ℝ h) (hhp : Periodic h (2 * π)) (hhs : ∀ s, |h s| < 1)
    (hβ : ∀ s, β (Circle.exp s) = G (s, f s)) (hγ : ∀ s, γ (Circle.exp s) = G (s, h s))
    {I : Set ℝ} (hI : IsOpen I) (hK : K ⊆ G '' {p | p.1 ∈ I ∧ |p.2| < 1})
    {d : ℕ} {b c : Fin d → Circle → S} (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) {i l : Fin d}
    (hmemβ : ∀ s ∈ I, G (s, f s) ∈ range (b i)) (hmemγ : ∀ s ∈ I, G (s, h s) ∈ range (c l))
    (hside : ∀ q ∈ K, q ∈ range (b i) ∪ range (c l) → q ∈ range β ∪ range γ) :
    IsTranslateRegion A α (b i) (c l) K E Φ Ψ φ := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hR.directions
  have hmapK : ∀ t : ℝ, Ψ (Complex.exp (t * Complex.I)) ∈ K := fun t =>
    hR.region.inv_mapsTo (mem_closedBall_zero_iff.2 (by simp [Complex.norm_exp_ofReal_mul_I]))
  have key : ∀ {e : Circle → S} {w : ℝ → ℝ} {e' : Fin d → Circle → S}
      (_ : CurveFamily.IsCurveFamily e') (m : Fin d), Differentiable ℝ w → Periodic w (2 * π) →
      (∀ s, |w s| < 1) → (∀ s, e (Circle.exp s) = G (s, w s)) →
      (∀ s ∈ I, G (s, w s) ∈ range (e' m)) → ∀ u, e u ∈ K →
      ∃ u', e' m u' = e u ∧ turn (chartVelocity φ (e' m) u') = turn (chartVelocity φ e u) := by
    intro e w e' he' m hw hwp hws he hmem u hu
    obtain ⟨p, ⟨hp, hp1⟩, hpu⟩ := hK hu
    exact FarFloer.Signs.exists_turn_eq_of_graph hG hpos hw hwp he (he'.contMDiff m)
      (he'.injective m) (he'.velocity_ne_zero m) hR.mem_maximalAtlas hI hmem hws hp hp1 hpu.symm
      (hpu ▸ hR.subset_source hu)
  have hb' : ∀ t : ℝ, ∃ u', t ∈ Icc π (3 * π / 2) → b i u' = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity φ (b i) u') = Complex.exp ((2 * Lb t : ℝ) * Complex.I) := fun t => by
    by_cases ht : t ∈ Icc π (3 * π / 2)
    · obtain ⟨u', h1, h2⟩ := key hb i hf hfp hfs hβ hmemβ _ (k3 t ht ▸ hmapK t)
      exact ⟨u', fun _ => ⟨h1.trans (k3 t ht), h2.trans (k9 t ht)⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  have hc' : ∀ t : ℝ, ∃ u', t ∈ Icc (π / 2) π → c l u' = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity φ (c l) u') = Complex.exp ((2 * Lc t : ℝ) * Complex.I) := fun t => by
    by_cases ht : t ∈ Icc (π / 2) π
    · obtain ⟨u', h1, h2⟩ := key hc l hh hhp hhs hγ hmemγ _ (k2 t ht ▸ hmapK t)
      exact ⟨u', fun _ => ⟨h1.trans (k2 t ht), h2.trans (k8 t ht)⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  choose σb' hσb using hb'
  choose σc' hσc using hc'
  exact { hR with
    region := { hR.region with
      side_left := fun q hq hqB => hR.region.side_left q hq (hside q hq hqB) }
    directions := ⟨σa, σb', σc', La, Lb, Lc, k1, fun t ht => (hσc t ht).1,
      fun t ht => (hσb t ht).1, k4, k5, k6, k7, fun t ht => (hσc t ht).2,
      fun t ht => (hσb t ht).2, k10⟩ }

/-- **The window of a crossing.**  Inside every neighbourhood of a transverse crossing of an
embedded circle with the core there is one in which every small wave meets the circle once. -/
theorem exists_unique_crossing {G : ℝ × ℝ → S} (hG : IsBand G) {a core : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => core (Circle.exp θ))
    (hcore : ∀ s : ℝ, core (Circle.exp s) = G (s, 0)) {z : Circle} {u : ℝ}
    (h₀ : a z = G (u, 0))
    (htr : (conj (velocity a z) * velocity core (Circle.exp u)).im ≠ 0)
    {W : Set S} (hW : W ∈ 𝓝 (G (u, 0))) :
    ∃ W₁ ∈ 𝓝 (G (u, 0)), W₁ ⊆ W ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ y ∈ W₁,
      (range fun t => G (t, τ * Real.sin t)) ∩ range a ∩ W₁ = {y} := by
  obtain ⟨σ₀, rfl⟩ := Circle.exp_surjective z
  obtain ⟨hγ, hγper, -, hγinj⟩ := ha.comp_circleExp (by simp)
  set γ : ℝ → S := fun t => a (Circle.exp t) with hγdef
  have htr' : signedArea (curveVelocity γ σ₀) (curveVelocity (fun v => G (v, 0)) u) ≠ 0 := by
    have e : (fun v => G (v, (0 : ℝ))) = fun v => core (Circle.exp v) :=
      funext fun v => (hcore v).symm
    rw [e, RegionIndex.curveVelocity_comp_exp hcore1,
      RegionIndex.curveVelocity_comp_exp (hγ.of_le (by simp))]
    simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at htr ⊢
    intro h
    exact htr (by linarith)
  obtain ⟨O, hOW, hO, hpO⟩ := mem_nhds_iff.1 hW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hγ.continuous) σ₀
    (by show a (Circle.exp σ₀) ∈ O; rwa [h₀])
  obtain ⟨δ', ⟨hδ', hδ'δ⟩, -, hev⟩ := FarFloer.Signs.exists_crossing_window hG hγ
    Real.contDiff_sin (fun t => Real.sin_add_two_pi t) h₀ htr' (lt_min hδ one_pos)
  have hδ1 : δ' ≤ 1 := hδ'δ.trans (min_le_right _ _)
  -- the rest of the circle
  set C := γ '' Icc (σ₀ + δ') (σ₀ - δ' + 2 * π)
  have hoff : ∀ t ∈ Ioo (σ₀ - δ') (σ₀ + δ'), γ t ∉ C := by
    rintro t ht ⟨t', ht', e⟩
    obtain ⟨n, hn⟩ := hγinj t' t e
    have h2 : 0 < t' - t ∧ t' - t < 2 * π :=
      ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
    rw [hn] at h2
    have hn1 : (0 : ℝ) < n := pos_of_mul_pos_left h2.1 Real.two_pi_pos.le
    have hn2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, h2.2]
    norm_cast at hn1 hn2
    omega
  have hC : IsClosed C := (isCompact_Icc.image hγ.continuous).isClosed
  refine ⟨O ∩ Cᶜ, (hO.inter hC.isOpen_compl).mem_nhds ⟨hpO, ?_⟩,
    inter_subset_left.trans hOW, ?_⟩
  · rw [← h₀]
    exact hoff σ₀ ⟨by linarith, by linarith⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with τ ⟨t, ht, ⟨v, hv⟩, huniq, _⟩
  have htO : γ t ∈ O := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hδ'δ, min_le_left δ 1])
  refine ⟨γ t, ⟨htO, hoff t ht⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨⟨v', hv'⟩, z, rfl⟩, -, hzC⟩
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z
    set t'' := toIcoMod Real.two_pi_pos (σ₀ - δ') t'
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (σ₀ - δ') t'
    have he : γ t'' = γ t' := hγper.sub_zsmul_eq _
    have hle : t'' ≤ σ₀ + δ' := not_lt.1 fun h =>
      hzC ⟨t'', ⟨h.le, hmem.2.le⟩, he⟩
    rw [mem_singleton_iff, ← huniq t'' ⟨hmem.1, hle⟩ v' (he.trans hv'.symm)]
    exact he.symm
  · rintro _ rfl
    exact ⟨⟨⟨v, hv.symm⟩, ⟨Circle.exp t, rfl⟩⟩, htO, hoff t ht⟩

/-- The sine vanishes at one angle only strictly within a half turn of a zero. -/
theorem sin_ne_zero_of_abs_sub_lt {θ t : ℝ} (hθ : Real.sin θ = 0) (ht : |t - θ| < π)
    (hne : t ≠ θ) : Real.sin t ≠ 0 := by
  intro h
  have hc : Real.cos θ ≠ 0 := fun hc => by
    simpa [hθ, hc] using Real.sin_sq_add_cos_sq θ
  have h' : Real.sin (t - θ) = 0 := by rw [Real.sin_sub, h, hθ]; ring
  exact hne (sub_eq_zero.1
    ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 ht).1 (abs_lt.1 ht).2).1 h'))

variable [PreconnectedSpace S] {d : ℕ}

/-- **The triangle of two sine waves at the zero `θ`** over the angles between `lo` and `hi`. -/
theorem exists_halfRegion {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : Isotopy.IsPositiveAt G 0)
    {a : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a) (m : Fin d) {core : Circle → S}
    (hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => core (Circle.exp θ))
    (hcore : ∀ s : ℝ, core (Circle.exp s) = G (s, 0)) {z : Circle} {u : ℝ}
    (h₀ : a m z = G (u, 0))
    (htr : (conj (velocity (a m) z) * velocity core (Circle.exp u)).im ≠ 0)
    {lo hi θ : ℝ} (hθ : θ ∈ Ioo lo hi) (hlo : θ - π ≤ lo) (hhi : hi ≤ θ + π)
    (hu : u ∈ Ioo lo hi) (hne : u ≠ θ) (hsin : Real.sin θ = 0) :
    ∃ N ∈ 𝓝 (G (u, 0)), ∃ τ₀ > 0, ∀ b b' : ℝ, |b| < τ₀ → |b'| < τ₀ →
      0 < (b' - b) * Real.cos θ → ∀ β γ : Circle → S,
      (∀ t, β (Circle.exp t) = G (t, b * Real.sin t)) →
      (∀ t, γ (Circle.exp t) = G (t, b' * Real.sin t)) →
      ∀ x ∈ range (a m) ∩ range β, x ∈ N → ∀ v ∈ range (a m) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a m) β γ K E Φ Ψ φ ∧
        K ⊆ G '' {q | q.1 ∈ Ioo lo hi ∧ |q.2| ≤ 2 * |b| + |b'| ∧ |q.2| < 1} ∧
        Ψ (-Complex.I) = x ∧ Ψ Complex.I = v ∧ Ψ (-1) = G (θ, 0) := by
  obtain ⟨N, hN, τ₀, hτ₀, hreg⟩ := FarFloer.Signs.exists_translateRegion_pushed hG hpos ha m
    hcore1 hcore h₀ htr (lo := lo) (hi := hi) (θ := θ) (by linarith) hθ hu hne
  refine ⟨N, hN, τ₀, hτ₀, fun b b' hb hb' hpos' β γ hβ hγ x hx hxN v hv hvN => ?_⟩
  have hle : ∀ {c r : ℝ}, |r| ≤ 1 → |c * r| ≤ |c| := fun hr => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  have hd : ∀ c t : ℝ, deriv (fun t => c * Real.sin t) t = c * Real.cos t := fun c t =>
    ((Real.hasDerivAt_sin t).const_mul c).deriv
  have hbne : b' - b ≠ 0 := left_ne_zero_of_mul hpos'.ne'
  obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy⟩ := hreg (fun t => b * Real.sin t)
    (fun t => b' * Real.sin t) (contDiff_const.mul Real.contDiff_sin)
    (contDiff_const.mul Real.contDiff_sin) (fun t => by simp [Real.sin_add_two_pi])
    (fun t => by simp [Real.sin_add_two_pi])
    (fun t => ⟨(hle (Real.abs_sin_le_one t)).trans_lt hb, by
      rw [hd]; exact (hle (Real.abs_cos_le_one t)).trans_lt hb⟩)
    (fun t => ⟨(hle (Real.abs_sin_le_one t)).trans_lt hb', by
      rw [hd]; exact (hle (Real.abs_cos_le_one t)).trans_lt hb'⟩)
    (by simp [hsin]) (by rw [hd, hd]; linarith)
    (fun t ht htθ e => sin_ne_zero_of_abs_sub_lt hsin
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) htθ
      ((mul_eq_zero.1 (show (b' - b) * Real.sin t = 0 by linarith)).resolve_left hbne))
    β γ hβ hγ x hx hxN v hv hvN
  refine ⟨K, E, Φ, Ψ, φ, hR, hK.trans (image_mono fun q hq => ⟨hq.1, hq.2.1.trans ?_, hq.2.2⟩),
    hx', hv', by rw [hy, hsin, mul_zero]⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hle (Real.abs_sin_le_one _)) zero_le_two)
    (hle (Real.abs_sin_le_one _))

end Surface

variable {D : BasedDiagram} {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {B : Set D.Surface} {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η : ℝ}
  {c : Fin D.d → Circle → D.Surface}

/-- **Near a part of a core that stays in the band sum** the band sum is that core and has no
other circle: the part is over the angles from `lo` to `hi`, for the slid circle between
`u₀ + δ` and `u₀ + 2 π - δ` after a whole number of turns. -/
theorem eventually_strip_bandSum (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    (hε : ε < δ) (hη : η < δ) (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (k : Fin D.d) {lo hi : ℝ}
    (hint : k = s → ∃ n : ℤ, u₀ + δ ≤ lo + n * (2 * π) ∧ hi + n * (2 * π) ≤ u₀ + 2 * π - δ) :
    (∀ t ∈ Icc lo hi, G k (t, 0) ∈ range (c k)) ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q ∈ G k '' (Icc lo hi ×ˢ Icc (-(3 * τ)) (3 * τ)),
        ∀ k', q ∈ range (c k') → k' = k ∧ q ∈ range fun t => G k (t, 0) := by
  obtain ⟨g, hgc, -, -, hg, -, hslid⟩ := hc.range_slid
  have hδ := hψ.pos
  have hδ3 := hψ.lt
  set core : Fin D.d → Set D.Surface := fun i => range fun t => G i (t, 0)
  set rest : Set D.Surface := (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
      ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η))
  have hmem : ∀ t ∈ Icc lo hi, G k (t, 0) ∈ range (c k) := fun t ht => by
    by_cases hk : k = s
    · subst hk
      obtain ⟨n, hn1, hn2⟩ := hint rfl
      rw [hslid, ← (hG.isBand k).periodic_int n t 0]
      exact .inl (.inl ⟨t + n * (2 * π), ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩)
    · rw [hc.range_other k hk]
      exact ⟨t, rfl⟩
  refine ⟨hmem, ?_⟩
  -- what has to be avoided
  set R : Set D.Surface := (⋃ k' ∈ ({k}ᶜ : Set (Fin D.d)), range (c k')) ∪
    (if k = s then rest else ∅)
  have hcont : ∀ i, Continuous (c i) := fun i =>
    (hc.isSmoothEmbedding i).isEmbedding.continuous
  obtain ⟨U, hUo, hbox, hψc, -, -⟩ := hψ.chart
  have hstrand : ∀ σ : ℝ, |σ| ≤ 1 → IsCompact ((fun y => ψ (σ * g y, y)) '' Icc 0 (1 - η)) :=
    fun σ hσ => isCompact_Icc.image_of_continuousOn (hψc.continuousOn.comp
      ((continuousOn_const.mul hgc).prodMk continuousOn_id) fun y hy => hbox
        ⟨abs_le.1 (by
          rw [abs_mul, abs_of_pos (hg y hy).1]
          nlinarith [hg y hy, abs_nonneg σ]),
          hy.1, by linarith [hy.2, hc.pos.2]⟩)
  have hRc : IsClosed R := by
    refine IsClosed.union ((toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range (hcont i)).isClosed) ?_
    split_ifs
    · refine ((isCompact_Icc.image ((hG.isBand j).contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))).union (IsCompact.union ?_ ?_)).isClosed
      · simpa using hstrand 1 (by simp)
      · simpa using hstrand (-1) (by simp)
    · exact isClosed_empty
  have hcore : ∀ t ∈ Icc lo hi, G k (t, 0) ∉ R := by
    rintro t ht (h | h)
    · obtain ⟨k', hk', hmem'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hc.disjointCircles hk') hmem' (hmem t ht)
    · split_ifs at h with hk
      swap
      · exact h
      subst hk
      obtain ⟨n, hn1, hn2⟩ := hint rfl
      have hstrand' : ∀ x y : ℝ, y ∈ Icc 0 (1 - η) → |x| ≤ ε → ψ (x, y) ≠ G k (t, 0) := by
        intro x y hy hx e
        have hxδ : |x| ≤ δ := hx.trans hε.le
        rcases le_or_gt y δ with h1 | h1
        · rw [hψ.apply_start x y hxδ (abs_le.2 ⟨by linarith [hy.1], h1⟩)] at e
          obtain ⟨-, l, hl⟩ := (hG.isBand k).injective (u₀ + x, y) (t, 0)
            (by show |y| < 1; rw [abs_of_nonneg hy.1]; linarith) (by simp) e
          simp only at hl
          have hl' : (((l - n) : ℤ) : ℝ) * (2 * π) = u₀ + x - (t + n * (2 * π)) := by
            push_cast; linarith
          have hr : -(2 * π) < (((l - n) : ℤ) : ℝ) * (2 * π) ∧
              (((l - n) : ℤ) : ℝ) * (2 * π) < 0 := by
            rw [hl']
            exact ⟨by linarith [(abs_le.1 hx).1, ht.2], by linarith [(abs_le.1 hx).2, ht.1]⟩
          have h2 : (-1 : ℝ) < ((l - n : ℤ) : ℝ) := by nlinarith [hr.1, Real.pi_pos]
          have h3 : ((l - n : ℤ) : ℝ) < 0 := by nlinarith [hr.2, Real.pi_pos]
          norm_cast at h2 h3
          omega
        rcases lt_or_ge y (1 - δ) with h2 | h2
        · exact hψ.apply_between x y hxδ h1 h2 k (t, 0) (by simpa using hδ.le) e
        · have hy' : |1 - y| ≤ δ := abs_le.2 ⟨by linarith [hy.2, hc.pos.2], by linarith⟩
          have he := hψ.apply_end x (1 - y) hxδ hy'
          rw [sub_sub_cancel] at he
          exact hψ.ne (hG.eq_of_apply_eq k j (t, 0) (w₀ - x, 1 - y) (by simp)
            (hy'.trans_lt (by linarith)) (e.symm.trans he))
      rcases h with ⟨v, -, e⟩ | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
      · exact hψ.ne (hG.eq_of_apply_eq k j (t, 0) (v, η) (by simp)
          (by show |η| < 1; rw [abs_of_pos hc.pos.2]; linarith) e.symm)
      · exact hstrand' _ y hy (by rw [abs_of_pos (hg y hy).1]; exact (hg y hy).2) e
      · exact hstrand' _ y hy (by rw [abs_neg, abs_of_pos (hg y hy).1]; exact (hg y hy).2) e
  obtain ⟨U₁, V, -, hV, hU₁, h0V, hUV⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : ℝ)))
    (hRc.isOpen_compl.preimage (hG.isBand k).contMDiff.continuous)
    (show Icc lo hi ×ˢ {(0 : ℝ)} ⊆ G k ⁻¹' Rᶜ by
      rintro ⟨t, y⟩ ⟨ht, rfl⟩
      exact hcore t ht)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 3 by linarith)),
    self_mem_nhdsWithin] with τ hτ hτ0
  rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ k' hk'
  have hnot : G k (t, y) ∉ R := hUV ⟨hU₁ ht, hrV (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hy.1, hy.2, mem_Iio.1 hτ])⟩
  obtain rfl : k' = k := by
    by_contra hne
    exact hnot (.inl (mem_biUnion (show k' ∈ ({k}ᶜ : Set (Fin D.d)) from hne) hk'))
  refine ⟨rfl, ?_⟩
  by_cases hk : k' = s
  · subst hk
    rw [hslid] at hk'
    rcases hk' with (⟨v, -, e⟩ | h) | h
    · exact ⟨v, e⟩
    · exact absurd (.inr (by rw [if_pos rfl]; exact .inl h)) hnot
    · exact absurd (.inr (by rw [if_pos rfl]; exact .inr h)) hnot
  · rwa [hc.range_other k' hk] at hk'

/-- **The regions of a slide.**  Near a crossing of a lower circle and an upper one, for a narrow
band sum and then a small wave, there is one crossing of the wave with the upper circle, with a
triangle from it to the crossing through the zero at `π`, where the band sum runs along the core,
and one back through the zero at `0`.  They stay over the angles between the crossing and the
zero, up to `ρ`. -/
theorem exists_slideRegions {D : BasedDiagram} {K : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily K G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G (circleSet D.upper) s j ψ u₀ w₀ δ)
    (k m : Fin D.d) {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (huπ : u ≠ π)
    (hx₀ : G k (u, 0) ∈ range (D.upper m)) {W : Set D.Surface} (hW : W ∈ 𝓝 (G k (u, 0)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W₁ ∈ 𝓝 (G k (u, 0)), W₁ ⊆ W ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ y ∈ W₁,
        range (bandCurve G (τ, 0) k) ∩ range (D.upper m) ∩ W₁ = {y} ∧
        (∃ K₁ E₁ Φ Ψ φ, FloerAnalysis.HS.IsTranslateRegion (circleSet D.upper) (D.upper m)
            (bandCurve G (τ, 0) k) (c k) K₁ E₁ Φ Ψ φ ∧
          K₁ ⊆ G k '' (Icc (min u π - ρ) (max u π + ρ) ×ˢ Icc (-(3 * τ)) (3 * τ)) ∧
          (∀ k', (K₁ ∩ range (c k')).Nonempty → k' = k) ∧
          Ψ (-Complex.I) = y ∧ Ψ Complex.I = G k (u, 0) ∧ Ψ (-1) = G k (π, 0)) ∧
        ∃ K₂ E₂ Φ Ψ φ, FloerAnalysis.HS.IsTranslateRegion (circleSet D.upper) (D.upper m)
            (D.lower k) (bandCurve G (τ, 0) k) K₂ E₂ Φ Ψ φ ∧
          K₂ ⊆ G k '' ((if u < π then Icc (-ρ) (u + ρ) else Icc (u - ρ) (2 * π + ρ)) ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
          Ψ (-Complex.I) = G k (u, 0) ∧ Ψ Complex.I = y ∧ Ψ (-1) = G k (0, 0) := by
  have hπ := Real.pi_pos
  have hB := hG.isBand k
  have hup := Diag.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint
  have hlow := Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint
  have hfam : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 → CurveFamily.IsCurveFamily (bandCurve G v) :=
    fun v hv => Diag.isCurveFamily_of_isSmoothEmbedding
      (hG.isCircleSystem_waveGraph hv).isSmoothEmbedding_circleDescent fun i i' hii' => by
        simp only [bandCurve,
          Manifold.range_circleDescent ((hG.isCircleSystem_waveGraph hv).periodic _)]
        exact (hG.isCircleSystem_waveGraph hv).disjoint hii'
  set core := bandCurve G 0 k
  have hcexp : ∀ t : ℝ, core (Circle.exp t) = G k (t, 0) := fun t => by
    simp [core, Finger.bandCurve_exp hG, wave]
  have hcore1 := (hfam 0 (by simp)).contMDiff k
  obtain ⟨z, hz⟩ := hx₀
  have htr : (conj (velocity (D.upper m) z) * velocity core (Circle.exp u)).im ≠ 0 := by
    refine transverse_of_range_eq (D.upper_isSmoothEmbedding m) (D.lower_isSmoothEmbedding k)
      ((hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent k)
      ((hG.range_bandCurve_zero k).trans (hcore k).symm) (fun t t' e h => ?_)
      (hz.trans (hcexp u).symm)
    refine D.transverse k m t' t e.symm ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  -- the margin
  obtain ⟨r, hr0, hrρ, hru, hru', hrπ, hrs⟩ : ∃ r, 0 < r ∧ r ≤ ρ ∧ r ≤ u ∧ r ≤ 2 * π - u ∧
      r ≤ |u - π| ∧ (k = s → max u π + r ≤ u₀ - δ) := by
    have hM : 0 < if k = s then u₀ - δ - max u π else 1 := by
      split_ifs with hk
      · refine sub_pos.2 (max_lt (not_le.1 fun hle => hψ.gap u ⟨hle, hu.2.le⟩
          (mem_iUnion.2 ⟨m, z, by rw [hz, hk]⟩)) hψ.start.1)
      · exact one_pos
    refine ⟨min (min ρ (if k = s then u₀ - δ - max u π else 1))
        (min (min u (2 * π - u)) |u - π|),
      lt_min (lt_min hρ hM) (lt_min (lt_min hu.1 (by linarith [hu.2]))
        (abs_pos.2 (sub_ne_zero.2 huπ))), ?_, ?_, ?_, ?_, fun hk => ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · have h := (min_le_left _ _).trans (min_le_right ρ (if k = s then u₀ - δ - max u π else 1))
        (a := min (min ρ (if k = s then u₀ - δ - max u π else 1))
          (min (min u (2 * π - u)) |u - π|))
      rw [if_pos hk] at h ⊢
      linarith
  have hru₁ : r ≤ min u π := le_min hru (hrπ.trans (abs_le.2 ⟨by linarith [hu.1],
    by linarith [hu.2]⟩))
  obtain ⟨lo₂, hi₂, θ, hsinθ, hcosθ, hθp, hI₂, hu₂, hne₂, hb₂, hb₂', hsub₂⟩ :
      ∃ lo₂ hi₂ θ : ℝ, Real.sin θ = 0 ∧ Real.cos θ = 1 ∧ G k (θ, 0) = G k (0, 0) ∧
      θ ∈ Ioo lo₂ hi₂ ∧ u ∈ Ioo lo₂ hi₂ ∧ u ≠ θ ∧ θ - π ≤ lo₂ ∧ hi₂ ≤ θ + π ∧
      Ioo lo₂ hi₂ ⊆ if u < π then Icc (-ρ) (u + ρ) else Icc (u - ρ) (2 * π + ρ) := by
    rcases lt_or_gt_of_ne huπ with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hrπ
      refine ⟨-r, u + r, 0, Real.sin_zero, Real.cos_zero, rfl,
        ⟨by linarith, by linarith [hu.1]⟩, ⟨by linarith [hu.1], by linarith⟩, hu.1.ne',
        by linarith, by linarith, ?_⟩
      rw [if_pos hlt]
      exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [abs_of_pos (sub_pos.2 hgt)] at hrπ
      refine ⟨u - r, 2 * π + r, 2 * π, Real.sin_two_pi, Real.cos_two_pi,
        by simpa using hB.periodic 0 0, ⟨by linarith [hu.2], by linarith⟩,
        ⟨by linarith, by linarith [hu.2]⟩, hu.2.ne, by linarith, by linarith, ?_⟩
      rw [if_neg hgt.le.not_gt]
      exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨N₁, hN₁, τ₁, hτ₁, hreg₁⟩ := exists_halfRegion hB (hψ.positive k) hup m hcore1 hcexp hz
    htr (lo := min u π - r) (hi := max u π + r) (θ := π)
    ⟨by linarith [min_le_right u π], by linarith [le_max_right u π]⟩ (by linarith)
    (by rcases max_cases u π with h | h <;> linarith [hu.2])
    ⟨by linarith [min_le_left u π], by linarith [le_max_left u π]⟩ huπ Real.sin_pi
  obtain ⟨N₂, hN₂, τ₂, hτ₂, hreg₂⟩ := exists_halfRegion hB (hψ.positive k) hup m hcore1 hcexp hz
    htr hI₂ hb₂ hb₂' hu₂ hne₂ hsinθ
  obtain ⟨W₁, hW₁, hW₁sub, hev⟩ := exists_unique_crossing hB (D.upper_isSmoothEmbedding m) hcore1
    hcexp hz htr (inter_mem hW (inter_mem hN₁ hN₂))
  refine ⟨W₁, hW₁, hW₁sub.trans inter_subset_left, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with ε hε
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with η hη c hc
  obtain ⟨hmem, hstrip⟩ := eventually_strip_bandSum hG hψ hε hη hc k
    (lo := min u π - r) (hi := max u π + r) fun hk => ⟨1, by
      push_cast; linarith [hψ.start.2, hru₁], by push_cast; linarith [hrs hk]⟩
  have hcfam := Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjointCircles
  filter_upwards [hev, hstrip, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hτ₁ hτ₂)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))]
    with τ ⟨y, hyW, hy⟩ hcl hτ0 hττ hτ3
  rw [mem_Iio, lt_min_iff] at hττ
  rw [mem_Iio] at hτ3
  rw [mem_Ioi] at hτ0
  have hexp : ∀ t : ℝ, bandCurve G (τ, 0) k (Circle.exp t) = G k (t, τ * Real.sin t) :=
    fun t => by simp [Finger.bandCurve_exp hG, wave]
  have hrange : range (bandCurve G (τ, 0) k) = range fun t => G k (t, τ * Real.sin t) := by
    simp [hG.range_bandCurve, wave]
  rw [← hrange] at hy
  obtain ⟨⟨hyb, hya⟩, -⟩ : y ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper m) ∩ W₁ :=
    hy.symm ▸ mem_singleton y
  have hpW := mem_of_mem_nhds hW₁
  have hpa : G k (u, 0) ∈ range (D.upper m) ∩ range core := ⟨⟨z, hz⟩, _, hcexp u⟩
  have hcexp' : ∀ t : ℝ, core (Circle.exp t) = G k (t, 0 * Real.sin t) := fun t => by
    rw [zero_mul, hcexp]
  have habs : |τ| = τ := abs_of_pos hτ0
  have hsmall : ∀ t, |τ * Real.sin t| < 1 := fun t => by
    rw [abs_mul, habs]
    linarith [mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)]
  have hτfam := hfam (τ, 0) (by show |τ| + |(0 : ℝ)| < 1; rw [abs_zero, habs]; linarith)
  have hsd : Differentiable ℝ fun t => τ * Real.sin t := Real.differentiable_sin.const_mul _
  have hsp : Periodic (fun t => τ * Real.sin t) (2 * π) := fun t => by
    simp [Real.sin_add_two_pi]
  refine ⟨y, hyW, hy, ?_, ?_⟩
  · obtain ⟨K₁, E₁, Φ, Ψ, φ, hR, hK, hx', hv', hy'⟩ := hreg₁ τ 0 (by rw [habs]; exact hττ.1)
      (by rw [abs_zero]; exact hτ₁) (by rw [Real.cos_pi]; linarith) _ core hexp hcexp' y
      ⟨hya, hyb⟩ (hW₁sub hyW).2.1 _ hpa (hW₁sub hpW).2.1
    have hKb : K₁ ⊆ G k '' (Icc (min u π - r) (max u π + r) ×ˢ Icc (-(3 * τ)) (3 * τ)) :=
      hK.trans (image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, abs_le.1 (by
        linarith [hq.2.1, habs, abs_zero (α := ℝ)])⟩)
    refine ⟨K₁, E₁, Φ, Ψ, φ, ?_, hKb.trans (image_mono (prod_mono (Icc_subset_Icc
      (by linarith) (by linarith)) subset_rfl)),
      fun k' ⟨q, hq, hq'⟩ => (hcl q (hKb hq) k' hq').1, hx', hv', hy'⟩
    refine isTranslateRegion_of_arcs hB (hψ.positive k) hR hsd hsp hsmall
      (differentiable_const 0) (fun _ => rfl) (by simp) hexp hcexp isOpen_Ioo
      (hK.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) hτfam hcfam (fun t _ => ⟨_, hexp t⟩)
      (fun t ht => hmem t (Ioo_subset_Icc_self ht)) fun q hq hq' => hq'.imp id fun h => ?_
    obtain ⟨t, rfl⟩ := (hcl q (hKb hq) k h).2
    exact ⟨_, hcexp t⟩
  · obtain ⟨K₂, E₂, Φ, Ψ, φ, hR, hK, hx', hv', hy'⟩ := hreg₂ 0 τ (by rw [abs_zero]; exact hτ₂)
      (by rw [habs]; exact hττ.2) (by rw [hcosθ]; linarith) core _ hcexp' hexp _ hpa
      (hW₁sub hpW).2.2 y ⟨hya, hyb⟩ (hW₁sub hyW).2.2
    refine ⟨K₂, E₂, Φ, Ψ, φ, ?_, hK.trans (image_mono fun q hq => ⟨hsub₂ hq.1, abs_le.1 (by
      linarith [hq.2.1, habs, abs_zero (α := ℝ)])⟩), hx', hv', hy'.trans hθp⟩
    refine isTranslateRegion_of_arcs hB (hψ.positive k) hR (differentiable_const 0)
      (fun _ => rfl) (by simp) hsd hsp hsmall hcexp hexp isOpen_Ioo
      (hK.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) hlow hτfam
      (fun t _ => (hcore k).ge ⟨t, rfl⟩) (fun t _ => ⟨_, hexp t⟩) fun q _ hq => hq.imp ?_ id
    rw [hcore k, ← hG.range_bandCurve_zero]
    exact id

end FloerTheory.BorderedUniqueness.Lower

end
