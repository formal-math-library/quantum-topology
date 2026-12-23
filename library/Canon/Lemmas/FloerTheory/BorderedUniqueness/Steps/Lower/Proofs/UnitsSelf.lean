/-
Lemmas only: the slide of lower circles that is not seen, matched.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Units
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Shifts

/-!
# A slide that is not seen

When each circle after the slide has the points of a lower circle, as on a piece that does not
have the circle slid, there are no pairs.  A small wave has copies of the generators near the
crossings, with one triangle each way through the zeros at `π` and at `0`, and since both steps
join small shifts of the lower circles no domains of them form a cycle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_coreRegions`: the two regions at a crossing.
* `FloerTheory.BorderedUniqueness.Lower.eventually_isSlideMatched_self`: the matched slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.HS (IsTriangleDomain)
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsCircleWitness bandCurve wave)
open FarFloer.Based (BasedDiagram AnalyticData MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The regions at a crossing, the lower circles kept**: for a small wave each crossing of it
with the upper circle near the crossing has a triangle through the zero at `π` and one through the
zero at `0`, over the angles between, up to `ρ`. -/
theorem exists_coreRegions (hG : IsBandFamily (range D.w ∪ Q) G)
    (hpos : ∀ k, Isotopy.IsPositiveAt (G k) 0)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) (k m : Fin D.d) {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * π)) (huπ : u ≠ π) (hx₀ : G k (u, 0) ∈ range (D.upper m)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ W ∈ 𝓝 (G k (u, 0)), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ y ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper m), y ∈ W →
        (∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper m)
            (bandCurve G (τ, 0) k) (D.lower k) K E Φ Ψ φ ∧
          K ⊆ G k '' (Icc (min u π - ρ) (max u π + ρ) ×ˢ Icc (-(3 * τ)) (3 * τ)) ∧
          Ψ (-Complex.I) = y ∧ Ψ Complex.I = G k (u, 0) ∧ Ψ (-1) = G k (π, 0)) ∧
        ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper m)
            (D.lower k) (bandCurve G (τ, 0) k) K E Φ Ψ φ ∧
          K ⊆ G k '' ((if u < π then Icc (-ρ) (u + ρ) else Icc (u - ρ) (2 * π + ρ)) ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
          Ψ (-Complex.I) = G k (u, 0) ∧ Ψ Complex.I = y ∧ Ψ (-1) = G k (0, 0) := by
  have hπ := Real.pi_pos
  have hB := hG.isBand k
  have hup := D.isCurveFamily_upper
  have hlow := D.isCurveFamily_lower
  set core := bandCurve G 0 k
  have hcexp : ∀ t : ℝ, core (Circle.exp t) = G k (t, 0) := fun t => by
    simp [core, Finger.bandCurve_exp hG, wave]
  have hcexp' : ∀ t : ℝ, core (Circle.exp t) = G k (t, 0 * Real.sin t) := fun t => by
    rw [zero_mul, hcexp]
  have hcore1 := (hG.isCurveFamily_bandCurve (v := 0) (by simp)).contMDiff k
  obtain ⟨z, hz⟩ := hx₀
  have htr : (conj (velocity (D.upper m) z) * velocity core (Circle.exp u)).im ≠ 0 := by
    refine HS.transverse_of_range_eq (D.upper_isSmoothEmbedding m) (D.lower_isSmoothEmbedding k)
      ((hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent k)
      ((hG.range_bandCurve_zero k).trans (hcore k).symm) (fun t t' e h => ?_)
      (hz.trans (hcexp u).symm)
    refine D.transverse k m t' t e.symm ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  -- the margin
  set r := min ρ (min (min u (2 * π - u)) |u - π|)
  have hr0 : 0 < r := lt_min hρ (lt_min (lt_min hu.1 (by linarith [hu.2]))
    (abs_pos.2 (sub_ne_zero.2 huπ)))
  have hrρ : r ≤ ρ := min_le_left _ _
  obtain ⟨hru, hru', hrπ⟩ : r ≤ u ∧ r ≤ 2 * π - u ∧ r ≤ |u - π| :=
    ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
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
  obtain ⟨N₁, hN₁, τ₁, hτ₁, hreg₁⟩ := exists_halfRegion hB (hpos k) hup m hcore1 hcexp hz
    htr (lo := min u π - r) (hi := max u π + r) (θ := π)
    ⟨by linarith [min_le_right u π], by linarith [le_max_right u π]⟩
    (by rcases min_cases u π with h | h <;> linarith [hu.1])
    (by rcases max_cases u π with h | h <;> linarith [hu.2])
    ⟨by linarith [min_le_left u π], by linarith [le_max_left u π]⟩ huπ Real.sin_pi
  obtain ⟨N₂, hN₂, τ₂, hτ₂, hreg₂⟩ := exists_halfRegion hB (hpos k) hup m hcore1 hcexp hz
    htr hI₂ hb₂ hb₂' hu₂ hne₂ hsinθ
  refine ⟨N₁ ∩ N₂, inter_mem hN₁ hN₂, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hτ₁ hτ₂), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by
    norm_num)] with τ hττ hτ3 y hy hyW
  have hτ0 := hττ.1
  have hττ := lt_min_iff.1 hττ.2
  have hexp : ∀ t : ℝ, bandCurve G (τ, 0) k (Circle.exp t) = G k (t, τ * Real.sin t) :=
    fun t => by simp [Finger.bandCurve_exp hG, wave]
  have hpa : G k (u, 0) ∈ range (D.upper m) ∩ range core := ⟨⟨z, hz⟩, _, hcexp u⟩
  have habs : |τ| = τ := abs_of_pos hτ0
  have hsmall : ∀ t, |τ * Real.sin t| < 1 := fun t => by
    rw [abs_mul, habs]
    linarith [mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t), hτ3.2]
  have hτfam := hG.isCurveFamily_bandCurve (v := (τ, 0))
    (by show |τ| + |(0 : ℝ)| < 1; rw [abs_zero, habs]; linarith [hτ3.2])
  have hsd : Differentiable ℝ fun t => τ * Real.sin t := Real.differentiable_sin.const_mul _
  have hsp : Periodic (fun t => τ * Real.sin t) (2 * π) := fun t => by
    simp [Real.sin_add_two_pi]
  have hside : ∀ q, q ∈ range (D.lower k) → q ∈ range core := fun q hq => by
    rwa [hcore k, ← hG.range_bandCurve_zero] at hq
  have hmem : ∀ t, G k (t, (0 : ℝ)) ∈ range (D.lower k) := fun t => (hcore k).ge ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy'⟩ := hreg₁ τ 0 (by rw [habs]; exact hττ.1)
      (by rw [abs_zero]; exact hτ₁) (by rw [Real.cos_pi]; linarith) _ core hexp hcexp' y
      ⟨hy.2, hy.1⟩ hyW.1 _ hpa (mem_of_mem_nhds hN₁)
    refine ⟨K, E, Φ, Ψ, φ, ?_, hK.trans (image_mono fun q hq => ⟨Icc_subset_Icc (by linarith)
      (by linarith) (Ioo_subset_Icc_self hq.1), abs_le.1 (by
        linarith [hq.2.1, habs, abs_zero (α := ℝ)])⟩), hx', hv', hy'⟩
    exact isTranslateRegion_of_arcs hB (hpos k) hR hsd hsp hsmall (differentiable_const 0)
      (fun _ => rfl) (by simp) hexp hcexp isOpen_Ioo
      (hK.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) hτfam hlow (fun t _ => ⟨_, hexp t⟩)
      (fun t _ => hmem t) fun q _ hq => hq.imp id (hside q)
  · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy'⟩ := hreg₂ 0 τ (by rw [abs_zero]; exact hτ₂)
      (by rw [habs]; exact hττ.2) (by rw [hcosθ]; linarith) core _ hcexp' hexp _ hpa
      (mem_of_mem_nhds hN₂) y ⟨hy.2, hy.1⟩ hyW.2
    refine ⟨K, E, Φ, Ψ, φ, ?_, hK.trans (image_mono fun q hq => ⟨hsub₂ hq.1, abs_le.1 (by
      linarith [hq.2.1, habs, abs_zero (α := ℝ)])⟩), hx', hv', hy'.trans hθp⟩
    exact isTranslateRegion_of_arcs hB (hpos k) hR (differentiable_const 0) (fun _ => rfl)
      (by simp) hsd hsp hsmall hcexp hexp isOpen_Ioo
      (hK.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) hlow hτfam (fun t _ => hmem t)
      (fun t _ => ⟨_, hexp t⟩) fun q _ hq => hq.imp (hside q) id

/-- A triangle domain read from its third family. -/
theorem isTriangleDomain_rotate {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {f : S → ℤ}
    (h : IsTriangleDomain a b c x y v f) : IsTriangleDomain c a b v x y f := by
  have e : (univ \ (circleSet c ∪ circleSet a)) \ circleSet b =
      (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    ext u
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  exact ⟨by rw [e]; exact h.const, h.third, union_comm (circleSet b) (circleSet c) ▸ h.lower,
    union_comm (circleSet a) (circleSet c) ▸ h.upper⟩

/-- **The slide that is not seen is matched**: for small waves the circles with the points of the
lower circles have no pairs, and their partners are on the same circles in given neighbourhoods of
the crossings. -/
theorem eventually_isSlideMatched_self (hG : IsBandFamily (range D.w ∪ Q) G)
    (hpos : ∀ k, Isotopy.IsPositiveAt (G k) 0)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hzero : ∀ k, G k (0, 0) ∉ circleSet D.upper ∧ G k (π, 0) ∉ circleSet D.upper)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ∈ 𝓝 p) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (c : Fin D.d → Circle → D.Surface),
      (∀ k, range (c k) = range (D.lower k)) →
      ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0))) (hc : IsDiagramFamily D c)
        (hMβ : CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper)
        (hcβ : CurveFamily.Crosses c D.upper)
        (hMc : CurveFamily.Crosses (bandCurve G (τ, 0)) c)
        (hlM : CurveFamily.Crosses D.lower (bandCurve G (τ, 0)))
        (hlu : CurveFamily.Crosses D.lower D.upper)
        (h₁ : circleSet (bandCurve G (τ, 0)) ∩ circleSet c ∩ circleSet D.upper = ∅)
        (h₂ : circleSet D.lower ∩ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper = ∅),
        ∃ (σ : D.Generator ≃ WaveGenerator hM hMβ)
          (e : D.Generator ⊕ (Empty ⊕ Empty) ≃ SlidGenerator hc hcβ),
          IsSlideMatched σ e hMc hlM hlu h₁ h₂ ∧ ∀ x, (e (.inl x)).1 = x.1 ∧
            ∃ (π' : Equiv.Perm (Fin D.d)) (p y : Fin D.d → D.Surface),
              x.1 = SymmetricProductSpace.mk p ∧ (σ x).1 = SymmetricProductSpace.mk y ∧
              ∀ k, p k ∈ range (D.lower k) ∩ range (D.upper (π' k)) ∧
                y k ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper (π' k)) ∩ U (p k) := by
  classical
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have : T2Space D.Surface := RiemannSurface.toT2Space
  have hπ := Real.pi_pos
  have ha := D.isCurveFamily_upper
  have hb := D.isCurveFamily_lower
  -- the cores as circles with the angles of the bands
  set b₀ := bandCurve G 0
  have hb₀ : CurveFamily.IsCurveFamily b₀ := hG.isCurveFamily_bandCurve (by simp)
  have hrange : ∀ k, range (b₀ k) = range (D.lower k) := fun k =>
    (hG.range_bandCurve_zero k).trans (hcore k).symm
  have hset : circleSet b₀ = circleSet D.lower := iUnion_congr hrange
  have hab : CurveFamily.Crosses D.upper b₀ := fun i k t t' e =>
    HS.transverse_of_range_eq (D.upper_isSmoothEmbedding i) (D.lower_isSmoothEmbedding k)
      ((hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent k)
      (hrange k) (fun t t' e h => by
        refine D.transverse k i t' t e.symm ?_
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        linarith) e
  -- the windows and the regions at the crossings
  set X := circleSet D.lower ∩ circleSet D.upper
  have : Finite X := (FloerAnalysis.finite_curves_inter hb ha D.crosses).to_subtype
  choose ki mi ui hui huiπ hpi hmi using fun p : X => exists_crossing_angle hG hcore hzero p.2
  choose ρ hρ hρ0 hρπ using fun p : X => exists_window_margin (hui p) (huiπ p)
  choose W hW hreg using fun p : X => exists_coreRegions hG hpos hcore (ki p) (mi p) (hui p)
    (huiπ p) ((hpi p).symm ▸ hmi p) (hρ p)
  set U' : D.Surface → Set D.Surface :=
    fun p => U p ∩ if h : p ∈ X then W ⟨p, h⟩ else univ with hU'
  obtain ⟨Qf, Kf, circ, lo, hi, ch, q, hwQ, hfar⟩ := HS.exists_farData ha hb₀ hab
    (finite_range D.w) (by
      rintro _ ⟨k, rfl⟩
      exact ⟨trivial, fun h => D.w_notMem k (h.symm.imp_left fun h => hset.subset h)⟩)
  obtain ⟨τ₀, hτ₀, htrans⟩ := HS.exists_translate ha hb₀ hab hG.isBand
    (fun k t => by simp [b₀, Finger.bandCurve_exp hG, wave]) hG.eq_of_apply_eq hfar
    (U := U') fun p hp => by
      have hpX : p ∈ X := ⟨hset.subset hp.2, hp.1⟩
      refine inter_mem (hU p hpX) ?_
      rw [dif_pos hpX]
      simpa only [hpi ⟨p, hpX⟩] using hW ⟨p, hpX⟩
  filter_upwards [eventually_all.2 hreg, Ioo_mem_nhdsGT hτ₀,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hregτ hτ hτ4
  intro c hcr hM hc hMβ hcβ hMc hlM hlu h₁ h₂
  have hrc : range ∘ c = range ∘ D.lower := funext hcr
  have hsc : circleSet c = circleSet D.lower := iUnion_congr hcr
  have hMl : CurveFamily.Crosses (bandCurve G (τ, 0)) D.lower :=
    FloerAnalysis.Isotopy.crosses_swap hlM
  have h₁' : circleSet (bandCurve G (τ, 0)) ∩ circleSet D.lower ∩ circleSet D.upper = ∅ :=
    hsc ▸ h₁
  have hτ0 := hτ.1
  have hMf : CurveFamily.IsCurveFamily (bandCurve G (τ, 0)) :=
    D.isCurveFamily_of_isSmoothEmbedding hM.isSmoothEmbedding hM.disjoint
  obtain ⟨hMK, T, hT, hTU, hTidx⟩ := htrans (fun _ t => τ * Real.sin t)
    (fun _ => Real.differentiable_sin.const_mul _) (fun _ t => by simp [Real.sin_add_two_pi])
    (fun _ t => by
      rw [abs_mul, abs_of_pos hτ0]
      exact (mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)).trans_lt hτ.2)
    (fun _ t => by
      rw [deriv_const_mul _ (Real.differentiable_sin t), Real.deriv_sin, abs_mul, abs_of_pos hτ0]
      exact (mul_le_of_le_one_right hτ0.le (Real.abs_cos_le_one t)).trans_lt hτ.2)
    _ hMf fun k t => by simp [Finger.bandCurve_exp hG, wave]
  obtain ⟨σ₀, hσ₀⟩ := HS.exists_generatorEquiv (A := range ∘ D.upper) (B := range ∘ b₀)
    (C := range ∘ bandCurve G (τ, 0)) ha.disjoint hMf.disjoint hT
    fun p hp k => ⟨(hTidx p hp k).1, (hTidx p hp k).2.1⟩
  have htor : torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) =
      torus (range ∘ D.upper) ∩ torus (range ∘ b₀) := by
    rw [inter_comm, show range ∘ b₀ = range ∘ D.lower from funext hrange]
  set σ : D.Generator ≃ WaveGenerator hM hMβ :=
    (Equiv.setCongr htor).trans (σ₀.trans (Equiv.setCongr (inter_comm _ _)))
  set e : D.Generator ⊕ (Empty ⊕ Empty) ≃ SlidGenerator hc hcβ :=
    (Equiv.sumEmpty D.Generator (Empty ⊕ Empty)).trans (Equiv.setCongr
      (congrArg (fun A => torus A ∩ torus (range ∘ D.upper)) hrc.symm))
  -- a generator by its points on the upper circles and their angles
  have hgen : ∀ x : D.Generator, ∃ (π' : Equiv.Perm (Fin D.d)) (q : Fin D.d → D.Surface)
      (θ θ' : Fin D.d → ℝ), SymmetricProductSpace.mk q = x.1 ∧
      (∀ l, q l ∈ range (D.upper l) ∩ range (b₀ (π' l))) ∧
      (σ x).1 = SymmetricProductSpace.mk (T ∘ q) ∧
      (∀ l, D.upper l (Circle.exp (θ l)) = q l) ∧ ∀ l, D.upper l (Circle.exp (θ' l)) = T (q l) := by
    intro x
    obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
    obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
    have hqb : ∀ l, q l ∈ range (b₀ (π'.symm l)) := fun l => by
      rw [hrange]
      have := hp (π'.symm l)
      simpa [hπ'] using this
    have hθ : ∀ l, ∃ θ, D.upper l (Circle.exp θ) = q l := fun l => by
      obtain ⟨z, hz⟩ := hq l
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, hz⟩
    have hθ' : ∀ l, ∃ θ, D.upper l (Circle.exp θ) = T (q l) := fun l => by
      obtain ⟨z, hz⟩ := (hTidx (q l) ⟨mem_iUnion.2 ⟨l, hq l⟩,
        mem_iUnion.2 ⟨π'.symm l, hqb l⟩⟩ l).1 (hq l)
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, hz⟩
    choose θ hθ using hθ
    choose θ' hθ' using hθ'
    exact ⟨π'.symm, q, θ, θ', hqx, fun l => ⟨hq l, hqb l⟩, hσ₀ _ q hq hqx, hθ, hθ'⟩
  choose πg q θ θ' hqx hq hσq hθ hθ' using hgen
  have hqX : ∀ x l, q x l ∈ circleSet D.upper ∩ circleSet b₀ := fun x l =>
    ⟨mem_iUnion.2 ⟨l, (hq x l).1⟩, mem_iUnion.2 ⟨πg x l, (hq x l).2⟩⟩
  -- the partners, numbered by the lower circles
  have hpartner : ∀ x, ∃ (π' : Equiv.Perm (Fin D.d)) (p y : Fin D.d → D.Surface),
      x.1 = SymmetricProductSpace.mk p ∧ (σ x).1 = SymmetricProductSpace.mk y ∧
      ∀ k, p k ∈ range (D.lower k) ∩ range (D.upper (π' k)) ∧
        y k ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper (π' k)) ∩ U' (p k) := fun x => by
    have hperm : ∀ f : Fin D.d → D.Surface,
        (SymmetricProductSpace.mk f : SymmetricProductSpace D.Surface D.d) =
          SymmetricProductSpace.mk fun k => f ((πg x).symm k) := fun f =>
      (SymmetricProductSpace.mk_eq_mk_iff f _).2 ⟨(πg x).symm, rfl⟩
    refine ⟨(πg x).symm, _, _, (hqx x).symm.trans (hperm _), (hσq x).trans (hperm _),
      fun k => ?_⟩
    have h2 := (hq x ((πg x).symm k)).2
    rw [Equiv.apply_symm_apply] at h2
    exact ⟨⟨hrange k ▸ h2, (hq x _).1⟩, ⟨(hTidx _ (hqX x _) k).2.1 h2,
      (hTidx _ (hqX x _) _).1 (hq x _).1⟩, hTU _ (hqX x _)⟩
  have hdata : ∀ x : D.Generator, ∃ (π' : Equiv.Perm (Fin D.d)) (r : Fin D.d → X)
      (y : Fin D.d → D.Surface), x.1 = SymmetricProductSpace.mk (fun k => (r k).1) ∧
      (σ x).1 = SymmetricProductSpace.mk y ∧ ∀ k, ki (r k) = k ∧ mi (r k) = π' k ∧
        y k ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper (π' k)) ∧ y k ∈ W (r k) := by
    intro x
    obtain ⟨π', p, y, hxp, hxy, hpy⟩ := hpartner x
    have hpX : ∀ k, p k ∈ X := fun k =>
      ⟨mem_iUnion.2 ⟨k, (hpy k).1.1⟩, mem_iUnion.2 ⟨_, (hpy k).1.2⟩⟩
    refine ⟨π', fun k => ⟨p k, hpX k⟩, y, hxp, hxy, fun k => ⟨?_, ?_, (hpy k).2.1, ?_⟩⟩
    · obtain ⟨u, hu⟩ := (hcore k).subset (hpy k).1.1
      exact hG.eq_of_apply_eq _ k (_, 0) (u, 0) (by simp) (by simp)
        ((hpi ⟨p k, hpX k⟩).trans hu.symm)
    · exact by_contra fun hne =>
        disjoint_left.1 (D.upper_disjoint hne) (hmi ⟨p k, hpX k⟩) (hpy k).1.2
    · simpa only [hU', dif_pos (hpX k)] using (hpy k).2.2.2
  refine ⟨σ, e, ⟨fun Δ J hJ hJlim T' hT' F hF hFlim => ?_,
    fun Δ J hJ hJlim T' hT' F hF hFlim => ?_, fun A => Eventually.of_forall fun J i => i.elim,
    fun p => ?_⟩, fun x => ⟨rfl, ?_⟩⟩
  · have := D.finite_generator
    refine eventually_all.2 fun x => ?_
    obtain ⟨π', r, y, hxp, hxy, hr⟩ := hdata x
    have hK : ∀ k, ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper (π' k))
        (bandCurve G (τ, 0) k) (D.lower k) K E Φ Ψ φ ∧
        K ⊆ G k '' (Icc (min (ui (r k)) π - ρ (r k)) (max (ui (r k)) π + ρ (r k)) ×ˢ
          Icc (-(3 * τ)) (3 * τ)) ∧
        Ψ (-Complex.I) = y k ∧ Ψ Complex.I = (r k).1 ∧ Ψ (-1) = G k (π, 0) := fun k => by
      obtain ⟨h1, h2, h3, h4⟩ := hr k
      have h := (hregτ (r k) (y k) (by rw [h1, h2]; exact h3) h4).1
      rw [hpi, h1, h2] at h
      exact h
    choose K E' Φ Ψ φ hK1 hK2 hK4 hK5 hK6 using hK
    have hstrip : ∀ k (I : Set ℝ),
        G k '' (I ×ˢ Icc (-(3 * τ)) (3 * τ)) ⊆ G k '' {p | |p.2| < 1} := fun k I =>
      image_mono fun p hp => show |p.2| < 1 from
        abs_lt.2 ⟨by linarith [hp.2.1, hτ4.2], by linarith [hp.2.2, hτ4.2]⟩
    -- data for `c` are data for the lower circles
    let T₁ := withTriple hM hc (isDiagramFamily_upper D) hMc hcβ hMβ h₁
    let T₂ := withTriple hM (isDiagramFamily_lower D) (isDiagramFamily_upper D) hMl hlu hMβ h₁'
    have hcur : ∀ i, range ∘ T₂.curve i = range ∘ T₁.curve i := fun i => by
      fin_cases i
      exacts [rfl, hrc.symm, rfl]
    have hcurs : (⋃ i, ⋃ k, range (T₂.curve i k)) = ⋃ i, ⋃ k, range (T₁.curve i k) :=
      iUnion_congr fun i => iUnion_congr fun k => congrFun (hcur i) k
    let Δ' : MultiAnalyticData T₂ :=
      { marked := Δ.marked
        nearDiagonal := Δ.nearDiagonal
        metric := Δ.metric
        exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun J hJ i i' => by
          rw [hcur, hcur]
          exact hJ i i'
        meetsEveryRegion := fun z hz => by
          rw [hcurs] at hz ⊢
          exact Δ.meetsEveryRegion z hz
        w_mem := Δ.w_mem
        disjoint_closure := fun i => by
          rw [hcur]
          exact Δ.disjoint_closure i }
    simp only [hrc] at hF ⊢
    exact eventually_ncard_of_bandRegions Δ' (j := 0) (l := 1) (by decide) (by decide) (by decide)
      hwit hG hτ0 (by linarith [hτ4.2]) (fun k => range_wave_eq hG k)
      (fun k t h => sin_eq_zero_of_mem_lower hG hcore hτ0 (by linarith [hτ4.2]) h)
      (fun k θ _ => eventually_mem_lower_iff hG hcore k θ) ⟨0, D.d_pos⟩
      (R := fun _ => ∅) (fun _ _ => rfl) (fun _ => by simp) (fun _ _ _ _ => by simp)
      (fun k t h => absurd ((mem_circleSet_lower_band hG hcore (by simp)).2 rfl) h)
      (fun _ _ _ _ => ⟨False, by simp⟩) Real.sin_zero (by simp) π' hK1
      (r := fun _ => 3 * τ) (fun _ => by linarith [hτ4.2]) hK2 (fun k m => hρ0 (r k) m)
      (fun k => circleSet_inter_band_subset hG
        (range_wave_subset_band hG hτ0 (by linarith [hτ4.2])) ((hK2 k).trans (hstrip k _)))
      (fun k => circleSet_inter_band_subset hG
        (fun k' => (hcore k').trans_subset (range_subset_iff.2 fun u =>
          mem_image_of_mem (G k') (show |((u, 0) : ℝ × ℝ).2| < 1 by simp)))
        ((hK2 k).trans (hstrip k _)))
      (congrArg SymmetricProductSpace.mk (funext fun k => (hK6 k).symm))
      (hxp.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hK5 k).symm)))
      (hxy.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hK4 k).symm)))
      hT' hJ (hJlim 1) hF hFlim
  · have := D.finite_generator
    refine eventually_all.2 fun x => ?_
    obtain ⟨π', r, y, hxp, hxy, hr⟩ := hdata x
    refine eventually_ncard_startRegions hG hcore hwit hτ0 hτ4.2 Δ π' (fun k => hρπ (r k))
      (fun k => ?_) hxy hxp hT' hJ (hJlim 1) hF hFlim
    obtain ⟨h1, h2, h3, h4⟩ := hr k
    have h := (hregτ (r k) (y k) (by rw [h1, h2]; exact h3) h4).2
    rw [hpi, h1, h2] at h
    exact h
  · -- both steps join shifts of the lower circles
    set c' : Fin 3 → Fin D.d → Circle → D.Surface := ![D.lower, c, bandCurve G (τ, 0)] with hc'
    set pt : Fin 3 → D.Generator → SymmetricProductSpace D.Surface D.d :=
      ![fun x => x.1, fun x => x.1, fun x => (σ x).1] with hpt
    have hadm : IsAdmissibleDiagram univ D.upper b₀ (range D.w) := by
      have h := FarFloer.Based.BasedDiagram.isAdmissible_dual
        (FarFloer.Based.isAdmissible_of_isCircleWitness hwit)
      unfold IsAdmissibleDiagram at h ⊢
      rw [hset]
      exact h
    let toGen : D.Generator ⊕ Empty → D.Generator := Sum.elim id fun i => i.elim
    intro hp
    refine not_transGen_self_of_shifts ha hb₀ (c := c') (fun i => ?_) hfar hwQ (fun i => ?_) hadm
      (pt := pt) (pos := θ) (par := fun i x => (![θ x, θ x, θ' x] : Fin 3 → Fin D.d → ℝ) i)
      (fun i x => ?_) (fun i x p hp => ?_) (fun x x' hxx => Subtype.ext ?_)
      (r := fun x x' => x ≠ x' ∧ ∃ k l z f, IsTriangleDomain D.upper (c' k) (c' l) (pt k x) z
        (pt l x') f ∧ (∀ u ∈ range D.w, f u = 0) ∧
          ∀ u ∈ (univ \ (circleSet D.upper ∪ circleSet (c' k))) \ circleSet (c' l), 0 ≤ f u)
      (fun _ _ h => h) (toGen p) (Relation.transGen_swap.1 (Relation.TransGen.lift toGen ?_ _ _ hp))
    · fin_cases i
      exacts [hb, D.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint, hMf]
    · fin_cases i
      exacts [hset ▸ hfar.disjoint.symm, (hsc.trans hset.symm) ▸ hfar.disjoint.symm, hMK]
    · fin_cases i
      · exact (congrArg SymmetricProductSpace.mk (funext (hθ x))).trans (hqx x)
      · exact (congrArg SymmetricProductSpace.mk (funext (hθ x))).trans (hqx x)
      · exact (congrArg SymmetricProductSpace.mk (funext (hθ' x))).trans (hσq x).symm
    · fin_cases i
      exacts [rfl, rfl, (hTidx _ (hqX x (circ p)) (circ p)).2.2 _ _ (hθ x _) (hθ' x _) p hp rfl]
    · rw [← hqx, ← hqx, ← funext (hθ x), ← funext (hθ x')]
      exact congrArg SymmetricProductSpace.mk (funext fun l => congrArg (D.upper l)
        (HS.eq_of_windowCount_eq hfar ha (fun l => (hθ x l).symm ▸ (hqX x l).2)
          (fun l => (hθ x' l).symm ▸ (hqX x' l).2) hxx l))
    · -- a step is a shift triangle backwards
      rintro (x | i) (x' | i') ⟨hne, h⟩
      rotate_left
      · exact i'.elim
      · exact i.elim
      · exact i.elim
      rcases h with ⟨y, f, hy, hdom, hfree⟩ | ⟨y, y', f, hy, hy', hdom, hfree⟩ | ⟨i, -⟩
      · cases hy
        refine ⟨fun hh => hne (congrArg Sum.inl hh.symm), 2, 1, _, f,
          isTriangleDomain_rotate hdom, hfree.1, fun u hu => hfree.2 u ?_⟩
        simp only [hc', Matrix.cons_val, Set.mem_sdiff, mem_univ, true_and, mem_union] at hu ⊢
        tauto
      · cases hy
        cases hy'
        refine ⟨fun hh => hne (congrArg Sum.inl hh.symm), 0, 2, _, f,
          isTriangleDomain_rotate hdom, hfree.1, fun u hu => hfree.2 u ?_⟩
        simp only [hc', Matrix.cons_val, Set.mem_sdiff, mem_univ, true_and, mem_union] at hu ⊢
        tauto
      · exact i.elim
  · obtain ⟨π', p, y, hxp, hxy, hpy⟩ := hpartner x
    exact ⟨π', p, y, hxp, hxy, fun k => ⟨(hpy k).1, (hpy k).2.1, (hpy k).2.2.1⟩⟩

end FloerTheory.BorderedUniqueness.Lower

end
