/-
Lemmas only: the triples of a slide of lower circles are admissible.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsDomains
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsSlab
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Waves

/-!
# Admissibility of the triples of a slide

Let bands have the lower circles as cores and keep off a witness.  A small wave between the lower
and the upper circles gives an admissible triple, and so does, below the height of a band sum,
the wave with the band sum and the upper circles: the lenses and the slab of the band sum are
lifts of the wave.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isAdmissible_coreWaveTriple`: lower, wave, upper.
* `FloerTheory.BorderedUniqueness.Lower.isAdmissible_waveSlidTriple`: wave, band sum, upper.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open scoped Manifold Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  (hG : IsBandFamily (range D.w ∪ Q) G) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1 / 2)
  (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
  (hMβ : CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper)

include hG in
/-- The wave as a graph in its band. -/
theorem range_wave_eq (k : Fin D.d) :
    range (bandCurve G (τ, 0) k) = range fun t => G k (t, τ * Real.sin t) := by
  rw [← Circle.exp_surjective.range_comp (bandCurve G (τ, 0) k)]
  exact congrArg range (funext fun t => by
    simp [Finger.bandCurve_exp hG, FloerAnalysis.Isotopy.wave])

include hG hτ hτ1

/-- **The triple of the lower circles, a small wave and the upper circles is admissible.** -/
theorem isAdmissible_coreWaveTriple (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hlM : CurveFamily.Crosses D.lower (bandCurve G (τ, 0)))
    (hlu : CurveFamily.Crosses D.lower D.upper)
    (h₂ : circleSet D.lower ∩ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper = ∅) :
    (withTriple (isDiagramFamily_lower D) hM (isDiagramFamily_upper D) hlM hMβ hlu
      h₂).IsAdmissible := by
  have habs : ∀ t, |τ * Real.sin t| < 1 := fun t => by
    rw [abs_mul, abs_of_pos hτ]
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
  have hmem : ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ circleSet D.lower → p.2 = 0 := by
    intro k p hp h
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨u, hu⟩ := (hcore k').subset hk'
    obtain rfl := hG.eq_of_apply_eq k' k (u, 0) p (by simp) hp hu
    exact ((hG.isBand k').injective (u, 0) p (by simp) hp hu).1.symm
  refine isAdmissible_of_nonneg fun φ hφ hpos x hx =>
    eq_zero_of_bands (M := withTriple (isDiagramFamily_lower D) hM (isDiagramFamily_upper D) hlM
      hMβ hlu h₂) (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide)
      hwit isClosed_empty (disjoint_empty Q) hG hτ hτ1
      (fun k => range_wave_eq hG k) (fun k t h => ?_) (fun k θ hθ => ?_) ⟨0, D.d_pos⟩
      (R := fun _ => ∅) (fun _ _ => rfl) (fun _ => by simp) (fun _ _ _ _ => by simp)
      (fun k t h => absurd (mem_iUnion.2 ⟨k, (hcore k).superset ⟨t, rfl⟩⟩) h)
      (fun _ _ _ _ => ⟨False, by simp⟩) Real.sin_zero (fun _ => notMem_empty _) (by simp)
      hφ (fun x hx _ => hpos x hx) hx
  · exact (mul_eq_zero.1 (hmem k _ (habs t) h)).resolve_left hτ.ne'
  · filter_upwards [(continuous_snd.abs.tendsto (θ, (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with p hp
    exact ⟨hmem k p hp, fun h =>
      mem_iUnion.2 ⟨k, (hcore k).superset ⟨p.1, congrArg (G k) (Prod.ext rfl h.symm)⟩⟩⟩

/-- **The triple of a small wave, a band sum and the upper circles is admissible.** -/
theorem isAdmissible_waveSlidTriple {B : Set D.Surface} {s j : Fin D.d}
    {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η : ℝ} (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    (hψK : Disjoint (pathRect ψ δ 1) (range D.w ∪ Q)) {c : Fin D.d → Circle → D.Surface}
    (hsum : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) (hτη : τ < η)
    (hwit : IsCircleWitness (range D.w) Q c D.upper)
    (hc : IsDiagramFamily D c) (hMc : CurveFamily.Crosses (bandCurve G (τ, 0)) c)
    (hcβ : CurveFamily.Crosses c D.upper)
    (h₁ : circleSet (bandCurve G (τ, 0)) ∩ circleSet c ∩ circleSet D.upper = ∅) :
    (withTriple hM hc (isDiagramFamily_upper D) hMc hcβ hMβ h₁).IsAdmissible := by
  classical
  obtain ⟨R, hcl, hR₁, hR₂, hR₃⟩ := exists_slab hG hψ hsum hε hη
  have hη1 : η < 1 := by linarith [hψ.lt]
  set S : Fin D.d → Set D.Surface := fun k => if k = s then R else ∅ with hS
  have hSs : ∀ k, k ≠ s → S k = ∅ := fun k hk => by simp [hS, hk]
  have hself : S s = R := by simp [hS]
  refine isAdmissible_of_nonneg fun φ hφ hpos x hx =>
    eq_zero_of_bands (M := withTriple hM hc (isDiagramFamily_upper D) hMc hcβ hMβ h₁)
      (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide)
      hwit isClosed_empty (disjoint_empty Q) hG hτ hτ1 (fun k => range_wave_eq hG k)
      (fun k t h => bandSum_mem_graph hG hψ hsum hε hη hτ hτη h)
      (fun k θ hθ => eventually_mem_bandSum_iff hG hψ hsum hε hη k hθ)
      s (R := S) hSs (fun k => ?_) (fun k x hx hne => ?_) (fun k t h => ?_)
      (fun k k' θ hθ => ?_) Real.sin_zero (fun _ => notMem_empty _) (fun h => ?_)
      hφ (fun x hx _ => hpos x hx) hx
  · rcases eq_or_ne k s with rfl | hk
    · refine hself.symm ▸ disjoint_right.2 fun q hq hqQ => (hcl hq).elim
        (fun h => disjoint_left.1 hψK h hqQ) ?_
      rintro ⟨p, hp, rfl⟩
      exact hG.notMem j p (lt_of_le_of_lt hp hη1) hqQ
    · simp [hSs k hk]
  · rcases eq_or_ne k s with rfl | hk
    · exact hself.symm ▸ hR₁ x hx hne
    · simp [hSs k hk]
  · rcases eq_or_ne k s with rfl | hk
    · exact hself.symm ▸ hR₂ t h
    · exact absurd ((core_mem_bandSum hG hψ hsum hε k t).resolve_right fun h' => hk h'.1) h
  · rcases eq_or_ne k s with rfl | hk
    · exact ⟨k' = j, hself.symm ▸ (hR₃ k' θ hθ).mono fun p hp _ => hp⟩
    · exact ⟨False, by simp [hSs k hk]⟩
  · rcases hcl (hself ▸ h) with ⟨⟨y, z⟩, hyz, e⟩ | ⟨p, hp, e⟩
    · have hy : |y| ≤ δ := abs_le.2 hyz.1
      rcases band_eq_path hG hψ (p := ((0 : ℝ), (0 : ℝ))) (by simpa using hψ.pos.le) hy hyz.2
        e.symm with ⟨-, -, m, hm⟩ | ⟨hsj, -⟩
      · have := sin_neg_of_start hψ hy m
        rw [← hm] at this
        simp at this
      · exact hψ.ne hsj
    · exact hψ.ne (hG.eq_of_apply_eq j s p _ (lt_of_le_of_lt hp hη1) (by simp) e).symm

end FloerTheory.BorderedUniqueness.Lower

end
