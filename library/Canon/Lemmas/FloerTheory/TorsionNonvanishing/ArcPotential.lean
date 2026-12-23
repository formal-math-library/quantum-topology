/-
Functions on regions along an arc that crosses a band from one side to the other.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# The potential of an arc in a band

Let a curve run in a positive band as `t ↦ G (σ t, t)`, upwards, and let a function constant off
the curves jump by `J` across it.  Then along any preconnected set of band coordinates that meets
the curves only in that arc, the function plus `J` times the number of periods between `σ t` and
the angle is constant.  So the function changes along a radius by `J` times the turns of the arc,
however often and however it crosses the radius.

## Main definitions

* `FloerTheory.TorsionNonvanishing.turnIndex`: the number of periods from the arc to an angle.

## Main results

* `FloerTheory.TorsionNonvanishing.add_mul_turnIndex_eq`: the potential is constant.
* `FloerTheory.TorsionNonvanishing.abs_turnIndex_add_le`: the index in turns.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- The number of whole periods from the arc at the height of `p` to the angle of `p`. -/
def turnIndex (σ : ℝ → ℝ) (p : ℝ × ℝ) : ℤ :=
  ⌊(p.1 - σ p.2) / (2 * π)⌋

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}
  {C : Set S} {f : S → ℤ} {c : Circle → S} {σ ρ : ℝ → ℝ} {J : ℤ} {U : Set (ℝ × ℝ)}

/-- The arc runs with the velocity of its band coordinates, upwards: a step to greater angles
crosses it from the left to the right. -/
theorem im_conj_velocity_lt_zero (hG : IsBand G)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {p : ℝ × ℝ} {k : ℤ}
    (hpk : p.1 = σ p.2 + k * (2 * π))
    (hpos : 0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))))
    (harc : ∀ᶠ t in 𝓝 p.2, c (Circle.exp (ρ t)) = G (σ t, t))
    (hσ : DifferentiableAt ℝ σ p.2) (hρ : DifferentiableAt ℝ ρ p.2) (hρ' : 0 < deriv ρ p.2) :
    c (Circle.exp (ρ p.2)) = G p ∧
      (conj (coordVelocity c (G p) (Circle.exp (ρ p.2))) * bandDeriv G p ((1 : ℝ), (0 : ℝ))).im
        < 0 := by
  have hp : G p = G (σ p.2, p.2) := by
    rw [← hG.periodic_int k (σ p.2) p.2, ← hpk]
  have hcp : c (Circle.exp (ρ p.2)) = G p := by rw [hp, harc.self_of_nhds]
  refine ⟨hcp, ?_⟩
  have h₁ : HasDerivAt (fun t => chartAt ℂ (G p) (c (Circle.exp (ρ t))))
      (deriv ρ p.2 • velocity c (Circle.exp (ρ p.2))) p.2 := by
    have := CurveFamily.hasDerivAt_velocity hc (ρ p.2)
    rw [hcp] at this
    exact this.scomp p.2 hρ.hasDerivAt
  have hq : HasDerivAt (fun t => (σ t + k * (2 * π), t)) (deriv σ p.2, 1) p.2 :=
    (hσ.hasDerivAt.add_const _).prodMk (hasDerivAt_id _)
  have h₂ : HasDerivAt (fun t => chartAt ℂ (G p) (G (σ t + k * (2 * π), t)))
      (bandDeriv G p (deriv σ p.2, 1)) p.2 :=
    (hG.hasFDerivAt_bandDeriv p).comp_hasDerivAt_of_eq p.2 hq (Prod.ext hpk rfl)
  have he : deriv ρ p.2 • velocity c (Circle.exp (ρ p.2)) = bandDeriv G p (deriv σ p.2, 1) :=
    h₁.unique <| h₂.congr_of_eventuallyEq <| harc.mono fun t ht => by
      simp only
      rw [ht, hG.periodic_int]
  have hv : coordVelocity c (G p) (Circle.exp (ρ p.2)) = velocity c (Circle.exp (ρ p.2)) := by
    rw [← hcp]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hA : signedArea (deriv ρ p.2 • velocity c (Circle.exp (ρ p.2)))
      (bandDeriv G p ((1 : ℝ), (0 : ℝ))) =
      -signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) := by
    rw [he, Isotopy.signedArea_map]
    ring
  simp only [signedArea, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hA hpos
  rw [hv, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  by_contra hcon
  nlinarith [mul_nonneg hρ'.le (not_lt.1 hcon)]

/-- **The potential of an arc** is constant on a preconnected set of band coordinates. -/
theorem add_mul_turnIndex_eq (hG : IsBand G) (hC : IsClosed C)
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) (hcC : range c ⊆ C) (hU : IsPreconnected U)
    (hband : ∀ p ∈ U, |p.2| < 1)
    (hpos : ∀ p ∈ U,
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))))
    (hσ : ∀ p ∈ U, ∀ᶠ t in 𝓝 p.2, ContinuousAt σ t)
    (harc : ∀ p ∈ U, ∀ᶠ t in 𝓝 p.2, c (Circle.exp (ρ t)) = G (σ t, t))
    (hdiff : ∀ p ∈ U, G p ∈ C →
      DifferentiableAt ℝ σ p.2 ∧ DifferentiableAt ℝ ρ p.2 ∧ 0 < deriv ρ p.2)
    (hloc : ∀ p ∈ U, G p ∈ C → ∀ᶠ q in 𝓝 p, G q ∈ C → ∃ k : ℤ, q.1 = σ q.2 + k * (2 * π))
    (hjump : ∀ p ∈ U, G p ∈ C → HasJump f c (ρ p.2) J)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) (hpC : G p ∉ C) (hqC : G q ∉ C) :
    f (G p) + J * turnIndex σ p = f (G q) + J * turnIndex σ q := by
  have hπ := Real.two_pi_pos
  have local_const : ∀ r ∈ U, ∃ a : ℤ,
      (∀ᶠ w in 𝓝 r, G w ∉ C → f (G w) + J * turnIndex σ w = a) ∧ ∃ᶠ w in 𝓝 r, G w ∉ C := by
    intro r hr
    have hσr : ContinuousAt (fun w : ℝ × ℝ => (w.1 - σ w.2) / (2 * π)) r :=
      (continuousAt_fst.sub ((hσ r hr).self_of_nhds.comp continuousAt_snd)).div_const _
    by_cases hrC : G r ∈ C
    · obtain ⟨k, hk⟩ := (hloc r hr hrC).self_of_nhds hrC
      have hr0 : (r.1 - σ r.2) / (2 * π) = k := by rw [hk]; field_simp; ring
      have e1 : ∀ᶠ w in 𝓝 r, (G w ∈ C ↔ w.1 = σ w.2 + k * (2 * π)) ∧
          |(w.1 - σ w.2) / (2 * π) - k| < 1 / 2 ∧ ContinuousAt σ w.2 := by
        have hnear : ∀ᶠ w in 𝓝 r, |(w.1 - σ w.2) / (2 * π) - k| < 1 / 2 :=
          (hσr.sub continuousAt_const).abs.eventually
            (gt_mem_nhds (by simp only [Pi.sub_apply]; rw [hr0]; norm_num))
        filter_upwards [hloc r hr hrC, hnear, continuousAt_snd.eventually (harc r hr),
          continuousAt_snd.eventually (hσ r hr)] with w h1 h2 h3 h4
        refine ⟨⟨fun hw => ?_, fun hw => ?_⟩, h2, h4⟩
        · obtain ⟨l, hl⟩ := h1 hw
          have : (w.1 - σ w.2) / (2 * π) = l := by rw [hl]; field_simp; ring
          rw [this] at h2
          have h5 : |((l - k : ℤ) : ℝ)| < 1 := by push_cast; linarith
          have h6 : |l - k| < 1 := by exact_mod_cast h5
          rwa [show k = l by have := abs_lt.1 h6; omega]
        · refine hcC ⟨Circle.exp (ρ w.2), ?_⟩
          rw [h3, ← hG.periodic_int k, ← hw]
      set Ψ : ℝ × ℝ → ℝ × ℝ := fun a => (σ a.2 + k * (2 * π) + a.1, a.2) with hΨ
      have hΨr : Ψ (0, r.2) = r := Prod.ext (by simp [hΨ, hk]) rfl
      have hΨc : ContinuousAt Ψ (0, r.2) :=
        ((((hσ r hr).self_of_nhds).comp (x := ((0 : ℝ), r.2)) continuousAt_snd).add
          continuousAt_const).add continuousAt_fst |>.prodMk continuousAt_snd
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (hΨc.eventually (hΨr.symm ▸ e1))
      have hmem : ∀ a : ℝ × ℝ, |a.1| < δ → |a.2 - r.2| < δ →
          (G (Ψ a) ∈ C ↔ a.1 = 0) ∧ ContinuousAt σ a.2 ∧ |a.1 / (2 * π)| < 1 / 2 := by
        intro a ha₁ ha₂
        obtain ⟨h1, h2, h3⟩ := hball (y := a) (by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
          exact ⟨ha₁, ha₂⟩)
        refine ⟨h1.trans ⟨fun h => ?_, fun h => ?_⟩, h3, ?_⟩
        · simp only [hΨ] at h; linarith
        · simp only [hΨ]; linarith
        · rwa [show ((Ψ a).1 - σ (Ψ a).2) / (2 * π) - k = a.1 / (2 * π) by
            simp only [hΨ]; field_simp; ring] at h2
      have hconst : ∀ (I : Set ℝ), IsPreconnected I → (∀ s ∈ I, |s| < δ ∧ s ≠ 0) →
          ∀ a ∈ I ×ˢ Ioo (r.2 - δ) (r.2 + δ), ∀ b ∈ I ×ˢ Ioo (r.2 - δ) (r.2 + δ),
            f (G (Ψ a)) = f (G (Ψ b)) := by
        intro I hI hI0 a ha b hb
        have h' : ∀ w ∈ I ×ˢ Ioo (r.2 - δ) (r.2 + δ), |w.2 - r.2| < δ := fun w hw =>
          abs_lt.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
        have hoff : ∀ w ∈ I ×ˢ Ioo (r.2 - δ) (r.2 + δ), G (Ψ w) ∉ C := fun w hw h =>
          (hI0 _ hw.1).2 ((hmem w (hI0 _ hw.1).1 (h' w hw)).1.1 h)
        refine hf _ (hoff b hb) _ (((hI.prod isPreconnected_Ioo).image (G ∘ Ψ) ?_)
          |>.subset_connectedComponentIn ⟨b, hb, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hoff w hw)
            ⟨a, ha, rfl⟩)
        exact fun w hw => (hG.contMDiff.continuous.continuousAt.comp <|
          ((((hmem w (hI0 _ hw.1).1 (h' w hw)).2.1).comp continuousAt_snd).add
            continuousAt_const).add continuousAt_fst |>.prodMk
              continuousAt_snd).continuousWithinAt
      -- the two sides differ by the jump
      obtain ⟨hd₁, hd₂, hd₃⟩ := hdiff r hr hrC
      obtain ⟨hcr, him⟩ :=
        im_conj_velocity_lt_zero hG hc hk (hpos r hr) (harc r hr) hd₁ hd₂ hd₃
      have hlocS : ∀ᶠ y in 𝓝 (c (Circle.exp (ρ r.2))), y ∈ C → y ∈ range c := by
        have hd := hG.isLocalDiffeomorphAt r (hband r hr)
        have hsrc := hd.localInverse_mem_source
        have hinv : hd.localInverse (G r) = r :=
          hd.localInverse_eqOn_left hd.localInverse_mem_target
        have ht : Tendsto hd.localInverse (𝓝 (G r)) (𝓝 r) := by
          have := hd.contmdiffOn_localInverse.continuousOn.continuousAt
            (hd.localInverse_open_source.mem_nhds hsrc)
          rwa [ContinuousAt, hinv] at this
        rw [hcr]
        filter_upwards [ht.eventually (e1.and (continuousAt_snd.eventually (harc r hr))),
          hd.localInverse_open_source.mem_nhds hsrc] with y hy hys hyC
        rw [← hd.localInverse_right_inv hys] at hyC ⊢
        exact ⟨Circle.exp (ρ _), by rw [hy.2, ← hG.periodic_int k, ← hy.1.1.1 hyC]⟩
      have hδ' : (0 : ℝ) < δ / 2 := by linarith
      have hΨu : ∀ u : ℝ, Ψ (u, r.2) = (r.1 + u, r.2) := fun u => by simp [hΨ, hk]
      have hside := (HS.sub_eq_of_crossing_path hC hf hinj hc hv (hjump r hr hrC) hlocS
        (x₀ := G r) (by rw [hcr]; exact mem_chart_source ℂ _) hδ'
        (σ := fun u => G (r.1 + u, r.2)) (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
        (by simp [hcr])
        (fun u hu hu0 h => hu0 ((hmem (u, r.2)
          ((abs_le.2 hu).trans_lt (half_lt_self hδ)) (by simpa using hδ)).1.1 (by rwa [hΨu])))
        (w := bandDeriv G r ((1 : ℝ), (0 : ℝ))) ?_).2 him
      · refine ⟨f (G (Ψ (δ / 2, r.2))) + J * k, ?_, ?_⟩
        · have hΦc : ContinuousAt (fun w : ℝ × ℝ => (w.1 - σ w.2 - k * (2 * π), w.2)) r :=
            ((continuousAt_fst.sub ((hσ r hr).self_of_nhds.comp continuousAt_snd)).sub
              continuousAt_const).prodMk continuousAt_snd
          filter_upwards [hΦc.eventually (Metric.ball_mem_nhds _ hδ)] with w hw hwC
          set a : ℝ × ℝ := (w.1 - σ w.2 - k * (2 * π), w.2)
          have ha : Ψ a = w := Prod.ext (by simp [hΨ, a]) rfl
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hw
          simp only [hk, add_sub_cancel_left, sub_self, sub_zero] at hw
          obtain ⟨h1, -, h2⟩ := hmem a hw.1 hw.2
          rw [ha] at h1
          have hai : a.2 ∈ Ioo (r.2 - δ) (r.2 + δ) :=
            ⟨by linarith [abs_lt.1 hw.2], by linarith [abs_lt.1 hw.2]⟩
          have hri : r.2 ∈ Ioo (r.2 - δ) (r.2 + δ) := ⟨by linarith, by linarith⟩
          have hx : (w.1 - σ w.2) / (2 * π) = k + a.1 / (2 * π) := by
            simp only [a]; field_simp; ring
          rw [abs_lt] at h2
          rcases lt_trichotomy a.1 0 with hneg | h0 | hgt
          · have := hconst (Ioo (-δ) 0) isPreconnected_Ioo
              (fun s hs => ⟨abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩, hs.2.ne⟩)
              a ⟨⟨by linarith [abs_lt.1 hw.1], hneg⟩, hai⟩ (-(δ / 2), r.2)
              ⟨⟨by simp only; linarith, by simp only; linarith⟩, hri⟩
            rw [ha] at this
            have hi : turnIndex σ w = k - 1 := Int.floor_eq_iff.2 (by
              rw [hx]; push_cast
              exact ⟨by linarith, by linarith [div_neg_of_neg_of_pos hneg hπ]⟩)
            rw [this, hi, hΨu, hΨu]
            linarith
          · exact absurd (h1.2 h0) hwC
          · have := hconst (Ioo 0 δ) isPreconnected_Ioo
              (fun s hs => ⟨abs_lt.2 ⟨by linarith [hs.1], hs.2⟩, hs.1.ne'⟩)
              a ⟨⟨hgt, (abs_lt.1 hw.1).2⟩, hai⟩ (δ / 2, r.2)
              ⟨⟨hδ', half_lt_self hδ⟩, hri⟩
            rw [ha] at this
            have hi : turnIndex σ w = k := Int.floor_eq_iff.2 (by
              rw [hx]; exact ⟨by linarith [div_pos hgt hπ], by linarith⟩)
            rw [this, hi]
        · rw [Metric.nhds_basis_ball.frequently_iff]
          intro ε hε
          set u := min (ε / 2) (δ / 2)
          have hu : 0 < u := lt_min (by linarith) hδ'
          have hu' : u ≤ δ / 2 := min_le_right _ _
          refine ⟨Ψ (u, r.2), ?_, fun h => hu.ne'
            ((hmem (u, r.2) (abs_lt.2 ⟨by linarith, by linarith⟩) (by simpa using hδ)).1.1 h)⟩
          rw [hΨu, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hu]
          exact ⟨(min_le_left _ _).trans_lt (by linarith), hε⟩
      · have h := (hG.hasFDerivAt_bandDeriv r).comp_hasDerivAt_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).const_add r.1).prodMk (hasDerivAt_const _ r.2)) (by simp)
        simpa [comp_def] using h
    · refine ⟨f (G r) + J * turnIndex σ r, ?_, Eventually.frequently ?_⟩
      · have hnot : ∀ l : ℤ, (r.1 - σ r.2) / (2 * π) ≠ l := fun l hl => hrC <| hcC
          ⟨Circle.exp (ρ r.2), by
            rw [(harc r hr).self_of_nhds, ← hG.periodic_int l (σ r.2)]
            congr 1
            refine Prod.ext ?_ rfl
            rw [div_eq_iff hπ.ne'] at hl
            simp only; linarith⟩
        have hfl : ∀ᶠ w in 𝓝 r, turnIndex σ w = turnIndex σ r := by
          refine (hσr.eventually (Ioo_mem_nhds
            ((Int.floor_le _).lt_of_ne (hnot _).symm) (Int.lt_floor_add_one _))).mono fun w hw => ?_
          exact Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩
        filter_upwards [hfl, hG.contMDiff.continuous.continuousAt.eventually
          (HS.eventually_eq_of_components hC hf hrC)] with w h1 h2 _
        rw [h1, h2]
      · exact (hG.contMDiff.continuous.continuousAt.eventually
          (hC.isOpen_compl.mem_nhds hrC))
  choose ψ hψ hψ' using local_const
  have hlc : IsLocallyConstant fun w : U => ψ w w.2 := IsLocallyConstant.iff_eventually_eq _ |>.2
    fun w => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_eventually_nhds.2 (hψ w w.2))] with v hv
      obtain ⟨u, h1, h2, h3⟩ := ((hψ' v v.2).and_eventually ((hψ v v.2).and hv)).exists
      exact (h2 h1).symm.trans (h3 h1)
  have := Subtype.preconnectedSpace hU
  rw [(hψ p hp).self_of_nhds hpC, (hψ q hq).self_of_nhds hqC]
  exact hlc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

/-- The periods from the arc to an angle in the first turn are the turns of the arc, reversed, up
to one. -/
theorem abs_turnIndex_add_le {u τ : ℝ} {p : ℝ × ℝ} (hp : |p.1| ≤ 2 * π * u)
    (hσ : |σ p.2 - 2 * π * τ| ≤ 2 * π * u) : |(turnIndex σ p : ℝ) + τ| ≤ 2 * u + 1 := by
  have hπ := Real.two_pi_pos
  have e : (p.1 - σ p.2) / (2 * π) + τ = (p.1 - (σ p.2 - 2 * π * τ)) / (2 * π) := by
    field_simp; ring
  have hb : |(p.1 - σ p.2) / (2 * π) + τ| ≤ 2 * u := by
    rw [e, abs_div, abs_of_pos hπ, div_le_iff₀ hπ]
    linarith [abs_sub p.1 (σ p.2 - 2 * π * τ)]
  have hl := Int.floor_le ((p.1 - σ p.2) / (2 * π))
  have hu := Int.lt_floor_add_one ((p.1 - σ p.2) / (2 * π))
  rw [abs_le] at hb ⊢
  simp only [turnIndex]
  constructor <;> linarith [hb.1, hb.2]

end FloerTheory.TorsionNonvanishing
