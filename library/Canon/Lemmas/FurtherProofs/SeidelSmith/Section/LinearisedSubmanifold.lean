/-
The linearised equation of a holomorphic strip in a submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CarriedSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold

/-!
# The linearised equation in a submanifold

Let the differential of a map `j` carry a path of almost complex structures to another one.  Then it
carries the linearised equation along a holomorphic strip to that along the image of the strip.

## Main result

* `SeidelSmith.mfderiv_frame_operator`
-/

open Filter Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : Z → X} {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {r' : StripRep m Z}
  {ξ : ℝ × ℝ → Fin d → ℂ} {ξ' : ℝ × ℝ → Fin m → ℂ} {Tα Tβ : Set X} {Aα Aβ : Set Z} {x y : X}
  {ζ ζ' : Z} {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Aα Aβ ζ ζ'}
  {u : C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, Z)}

/-- **The linearised equation in a submanifold.** A map that intertwines two paths carries the
linearised operator of a strip to that of its image. -/
theorem mfderiv_frame_operator (hj : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j)
    (h : IntertwinesPaths j J' J) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J') (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' v) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hm' : ∀ q ∈ strip, r'.map q = diskExtension v (stripPoint q)) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J') (hmj : ∀ q ∈ strip, r.map q = j (r'.map q))
    (hξ : ξ ∈ stripSections d) (hξ' : ξ' ∈ stripSections m)
    (hξξ' : ∀ q ∈ strip, (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map q)
      (r'.frame q (ξ' q)) : Fin d → ℂ) = r.frame q (ξ q)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map p) (r'.frame p (r'.operator J' ξ' p)) :
      Fin d → ℂ) = r.frame p (r.operator J ξ p) := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) with he
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, trivial⟩
  have hsn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono_left Ioo_subset_Icc_self)
  have hpe : r.map p ∈ e.source := mem_extChartAt_source _
  have hes : IsOpen e.source := isOpen_extChartAt_source _
  have hee : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e e.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  set A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun w => coefficients J (r.map p) (p.1, w)
  have hA : DifferentiableAt ℝ A (e (r.map p)) := by
    have h1 : ContDiffOn ℝ ∞ A e.target :=
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 (r.map p)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hps.1, hz⟩
    exact (h1.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
      (mem_extChartAt_target _))).differentiableAt (by simp)
  have h1 := variation_equation hJ hu hr hm hl hes hee hp hpe (A := A) hA
    (fun x hx w => MapChart.coefficients_apply_mfderiv J _ p.1 hx w) hξ
  have hpj : j (r'.map p) ∈ e.source := by rwa [← hmj p hps]
  have hchain : ∀ ζ, j ζ ∈ e.source → ∀ w : Fin m → ℂ, derivAt (e ∘ j) ζ w =
      derivAt e (j ζ) (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ w) := fun ζ hζ w => by
    rw [derivAt, mfderiv_comp ζ ((hee.contMDiffAt (hes.mem_nhds hζ)).mdifferentiableAt (by simp))
      ((hj ζ).mdifferentiableAt (by simp))]
    rfl
  have h2 := variation_equation hJ' hv hr' hm' hl' (hj.continuous.isOpen_preimage _ hes)
    (f := e ∘ j) (hee.comp hj.contMDiffOn fun _ h => h) hp hpj (A := A) (by
      rw [Function.comp_apply, ← hmj p hps]; exact hA) (fun ζ hζ w => by
      refine (hchain ζ hζ _).trans ((congrArg (derivAt e (j ζ)) (h p.1 hps.1 ζ w)).trans
        ((MapChart.coefficients_apply_mfderiv J _ p.1 hζ _).trans ?_))
      exact congrArg (A (e (j ζ))) (hchain ζ hζ w).symm) hξ'
  have hvar : ∀ (σ : ℝ × ℝ → Fin m → ℂ) (τ : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ), q ∈ strip →
      r.map q ∈ e.source → (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map q)
        (r'.frame q (σ q)) : Fin d → ℂ) = r.frame q (τ q) →
      variation (e ∘ j) r' σ q = variation e r τ q := fun σ τ q hq hqe hστ => by
    rw [variation, variation, hmj q hq, ← hστ]
    exact hchain _ (by rwa [← hmj q hq]) _
  have hsrc : ∀ᶠ q in 𝓝 p, r.map q ∈ e.source := by
    have h3 := (Orientation.contDiffWithinAt_frameInChart hr hps hpe).2
    rwa [nhdsWithin_eq_nhds.2 hsn] at h3
  have h3 : variation (e ∘ j) r' ξ' =ᶠ[𝓝 p] variation e r ξ := by
    filter_upwards [hsn, hsrc] with q hq hqe using hvar ξ' ξ q hq hqe (hξξ' q hq)
  have h4 : (e ∘ j) ∘ r'.map =ᶠ[𝓝 p] e ∘ r.map := by
    filter_upwards [hsn] with q hq
    simp only [Function.comp_apply, hmj q hq]
  have h5 := h2.2
  rw [h3.fderiv_eq, h4.fderiv_eq, h3.self_of_nhds, Function.comp_apply, ← hmj p hps, h1.2] at h5
  have hid : ∀ w : Fin d → ℂ, derivAt e (r.map p) w = w := fun w =>
    ContinuousLinearMap.ext_iff.1
      (mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := r.map p)) w
  have h6 : variation (e ∘ j) r' (r'.operator J' ξ') p = derivAt e (j (r'.map p))
    (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map p) (r'.frame p (r'.operator J' ξ' p))) :=
    hchain _ hpj _
  rw [← h5, variation, hid, ← hmj p hps] at h6
  exact (hid _).symm.trans h6.symm

end SeidelSmith
