/-
A finger follows when the waves before it are first pushed by sines.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Fingers from pushed waves

Bands around a wave `s` of given bands, of half the width, have the wave `s + t / 2` as their wave
`t`.  So a property that does not see small translates does not see a finger from the wave `-c a`
to the wave `c a` as soon as it agrees at the second and at some small push of the first.

## Main definitions

* `FloerTheory.BorderedUniqueness.Finger.tiltedBands`: the bands around a wave.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.isFingerInvariant_of_pushed`: the reduction.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave waveGraph)
open FarFloer.Signs (IsTangencyAt)
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

section Bands

variable {S : Type*} {n : Type*}

/-- The bands of half the width around the wave `s` by the sine. -/
def tiltedBands (G : n → ℝ × ℝ → S) (s : ℝ) : n → ℝ × ℝ → S :=
  fun i p => G i (p.1, s * Real.sin p.1 + 1 / 2 * p.2)

/-- Their waves are waves of the bands. -/
theorem bandCurve_tiltedBands (G : n → ℝ × ℝ → S) (s t : ℝ) :
    bandCurve (tiltedBands G s) (t, 0) = bandCurve G (s + t / 2, 0) :=
  funext fun i => congrArg Manifold.circleDescent (funext fun u => congrArg (G i) (Prod.ext rfl (by
    simp only [wave]
    ring)))

/-- Their cores are the wave. -/
theorem bandCurve_tiltedBands_zero (G : n → ℝ × ℝ → S) (s : ℝ) :
    bandCurve (tiltedBands G s) 0 = bandCurve G (s, 0) :=
  (bandCurve_tiltedBands G s 0).trans (by rw [zero_div, add_zero])

/-- At the zeros of the sine their cores are on the cores. -/
theorem tiltedBands_of_sin_eq_zero (G : n → ℝ × ℝ → S) (s : ℝ) (i : n) {u : ℝ}
    (h : Real.sin u = 0) : tiltedBands G s i (u, 0) = G i (u, 0) := by
  simp [tiltedBands, h]

/-- They are bands, for small `s`. -/
theorem isBandFamily_tiltedBands [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    IsBandFamily K (tiltedBands G s) :=
  FarFloer.Signs.isBandFamily_shear hG (f := fun _ u => s * Real.sin u) (g := fun _ _ => 1 / 2)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ u => by simp [Real.sin_add_two_pi]) (fun _ _ => rfl)
    (fun _ _ => by norm_num) fun _ u y hy => by
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [(mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sin_le_one u)).trans hs]

end Bands

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {P : AnalyticBorderedDiagram W → Prop}

/-- **Fingers from pushed waves.** -/
theorem isFingerInvariant_of_pushed (hT : IsTranslateInvariant L P)
    (hstep : ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
      (G : Fin H.genus → ℝ × ℝ → GluedSurface L H) (a : ℝ) (i₀ : Fin H.genus) (u₀ : ℝ)
      (q : ℝ → ℝ) (ρ : ℝ), Q.Finite → IsBandFamily (fixedSide L H ∪ Q) G →
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
        (upperWith L H (bandCurve G 0)) →
      IsTangencyAt G (fun _ u => a * Real.sin u)
        (fun i => (gluedBased L H).lower i ∘ Circle.exp) i₀ u₀ q ρ →
      ∀ᶠ c in 𝓝[>] (0 : ℝ), IsRightNode L H Q (bandCurve G (-(c * a), 0)) →
        ∀ h₂ : IsRightNode L H Q (bandCurve G (c * a, 0)), ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          ∃ h : IsRightNode L H Q (bandCurve (tiltedBands G (-(c * a))) (t, 0)),
            (P h.diagram ↔ P h₂.diagram)) :
    IsFingerInvariant L P := by
  intro H Q G a i₀ u₀ q ρ hQ hG _ hwit W'
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |-(c * a)| ≤ 1 / 2 :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun c : ℝ => |-(c * a)|) (by fun_prop) 0 0
      (by simp)).eventually_le_const (by norm_num))
  filter_upwards [hstep H Q G a i₀ u₀ q ρ hQ hG hwit W', hsmall] with c hc hca h₁ h₂
  have hcong : ∀ {v v' : Fin H.genus → Circle → GluedSurface L H} (_ : v = v')
      (h : IsRightNode L H Q v) (h' : IsRightNode L H Q v'), h.diagram = h'.diagram := by
    rintro v _ rfl h h'
    rfl
  have e₀ := bandCurve_tiltedBands_zero G (-(c * a))
  have h₀ : IsRightNode L H Q (bandCurve (tiltedBands G (-(c * a))) 0) := e₀.symm ▸ h₁
  obtain ⟨t, ⟨h, hh₂⟩, hiff⟩ := ((hc h₁ h₂).and (hT H Q _ hQ
    (isBandFamily_tiltedBands hG hca) h₀ fun i u hu hmem => by
      rw [tiltedBands_of_sin_eq_zero G _ i hu] at hmem
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hmem
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
      exact W'.ne_of_eq_zero i j σ u (by simp [hu]) hz)).exists
  rw [← hcong e₀ h₀ h₁]
  exact (hiff h).trans hh₂

end FloerTheory.BorderedUniqueness.Finger

end
