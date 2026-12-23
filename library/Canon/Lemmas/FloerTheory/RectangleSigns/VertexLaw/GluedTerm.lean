/-
The gauged fields of a chart family that is locally a translate of another.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedEnds
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation

/-!
# Gauged fields are local

Where a chart family, a section and a field of frames are near a point those of another moved in
time, the fibre derivative, the scaled structures in the frame and the term of order zero in it
are those of the other at the moved point.

## Main results

* `FloerTheory.RectangleSigns.fibreDeriv_congr_translate`: the fibre derivative.
* `FloerTheory.RectangleSigns.stripStructure_congr_translate`,
  `FloerTheory.RectangleSigns.stripTerm_congr_translate`: the fields in the frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {τ : ℝ} {q : (ℝ × ℝ) × (Fin d → ℂ)}

/-- Translated chart families have the translated fibre derivative. -/
theorem fibreDeriv_congr_translate
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q.1 + (0, τ), q.2))
    (h : Φ' =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2)) :
    fibreDeriv Φ' q = fibreDeriv Φ (q.1 + (0, τ), q.2) :=
  ContinuousLinearMap.ext fun _ => mfderiv_congr_translate hΦ h _

/-- Translated chart families read the multiplication by `i` alike. -/
theorem chartI_congr_translate
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q.1 + (0, τ), q.2))
    (h : Φ' =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2)) :
    chartI Φ' q = chartI Φ (q.1 + (0, τ), q.2) := by
  rw [chartI_eq, chartI_eq, fibreDeriv_congr_translate hΦ h]

variable {p : ℝ × ℝ} {f f' : ℝ × ℝ → Fin d → ℂ} {G G' : ℝ × ℝ → RealLinearMaps d}
  {J J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The scaled structures in the frame** at a translated point. -/
theorem stripStructure_congr_translate {Dom Dom' : Set (ℝ × ℝ)} (hp : p ∈ Dom')
    (hp' : p + (0, τ) ∈ Dom) (hJ : J' p = J (p + (0, τ))) (hG : G' p = G (p + (0, τ)))
    (hf : f' p = f (p + (0, τ)))
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (p + (0, τ), f (p + (0, τ))))
    (h : Φ' =ᶠ[𝓝 (p, f' p)] fun q => Φ (q.1 + (0, τ), q.2)) (σ : ℝ) :
    stripStructure Dom' Φ' (fun q => G' q.1) J' f' (σ, p) =
      stripStructure Dom Φ (fun q => G q.1) J f (σ, p + (0, τ)) := by
  rw [stripStructure, stripStructure, if_pos hp, if_pos hp']
  simp only [scaledFrame, hJ, hG]
  rw [chartA_congr_translate (τ := τ) (q := (p, f' p)) (by simpa [hf] using hΦ) h]
  simp only [hf]

/-- **The term of order zero in the frame** at a translated point inside the strip. -/
theorem stripTerm_congr_translate (hp : p ∈ interior strip) (hp0 : p ≠ (0, 0))
    (hp0' : p + (0, τ) ≠ (0, 0)) (hJ : J' p = J (p + (0, τ)))
    (hG : G' =ᶠ[𝓝 p] fun x => G (x + (0, τ))) (hf : f' =ᶠ[𝓝 p] fun x => f (x + (0, τ)))
    (hΦ : ∀ᶠ a in 𝓝 (p + (0, τ), f (p + (0, τ))),
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ a)
    (h : Φ' =ᶠ[𝓝 (p, f' p)] fun q => Φ (q.1 + (0, τ), q.2)) :
    stripTerm Φ' (fun q => G' q.1) J' f' p = stripTerm Φ (fun q => G q.1) J f (p + (0, τ)) := by
  have hmem : ∀ {x : ℝ × ℝ}, x ∈ interior strip → x ≠ (0, 0) → triangleStrip ∈ 𝓝 x :=
    fun {x} hx hne => mem_of_superset
      (inter_mem (isOpen_interior.mem_nhds hx) (isOpen_compl_singleton.mem_nhds hne))
      fun y hy => ⟨interior_subset hy.1, hy.2⟩
  have hpi : p + (0, τ) ∈ interior strip := by
    rw [strip, interior_prod_eq, interior_univ, mem_prod] at hp ⊢
    exact ⟨by simpa using hp.1, mem_univ _⟩
  have hdw : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g g' : ℝ × ℝ → V},
      g' =ᶠ[𝓝 p] (fun x => g (x + (0, τ))) →
      fderivWithin ℝ g' triangleStrip p = fderivWithin ℝ g triangleStrip (p + (0, τ)) :=
    fun {V} _ _ {g g'} he => by
      rw [fderivWithin_of_mem_nhds (hmem hp hp0), fderivWithin_of_mem_nhds (hmem hpi hp0'),
        he.fderiv_eq, fderiv_comp_add_right]
  have hfp := hf.eq_of_nhds
  have hpair : Tendsto (fun w : Fin d → ℂ => (p, w)) (𝓝 (f' p)) (𝓝 (p, f' p)) :=
    (Continuous.prodMk_right p).tendsto _
  have hpair' : Tendsto (fun w : Fin d → ℂ => (p + (0, τ), w)) (𝓝 (f' p))
      (𝓝 (p + (0, τ), f (p + (0, τ)))) := by
    rw [← hfp]
    exact (Continuous.prodMk_right _).tendsto _
  have hAB : ∀ᶠ w in 𝓝 (f' p),
      chartA Φ' (fun _ => J' p) (p, w) = chartA Φ (fun _ => J (p + (0, τ))) (p + (0, τ), w) ∧
      chartB Φ' (fun _ => J' p) (p, w) = chartB Φ (fun _ => J (p + (0, τ))) (p + (0, τ), w) := by
    filter_upwards [hpair.eventually h.eventually_nhds, hpair'.eventually hΦ] with w hw hmd
    rw [← hJ]
    exact ⟨chartA_congr_translate (τ := τ) (q := (p, w)) hmd hw,
      chartB_congr_translate (τ := τ) (q := (p, w)) hmd hw⟩
  have hA : (fun w => chartA Φ' (fun _ => J' p) (p, w)) =ᶠ[𝓝 (f' p)]
      fun w => chartA Φ (fun _ => J (p + (0, τ))) (p + (0, τ), w) := hAB.mono fun w hw => hw.1
  have hB : (fun w => chartB Φ' (fun _ => J' p) (p, w)) =ᶠ[𝓝 (f' p)]
      fun w => chartB Φ (fun _ => J (p + (0, τ))) (p + (0, τ), w) := hAB.mono fun w hw => hw.2
  simp only [stripTerm, frameTerm, sectionTerm]
  rw [hdw hG, hdw hf, hG.eq_of_nhds, hA.eq_of_nhds, hA.fderiv_eq, hB.fderiv_eq, hfp]

end FloerTheory.RectangleSigns

end
