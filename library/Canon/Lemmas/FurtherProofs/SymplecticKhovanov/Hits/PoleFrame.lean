/-
Smooth functions along the frame of a map of the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.LocalLinearisation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.StripDiscs

/-!
# Derivatives in a frame

The derivative of a smooth function, read in the frame along a map of the strip, is a smooth field
of linear maps.  Where it is invertible its inverse carries vector fields with compact support to
sections.

## Main definitions

* `SeidelSmith.frameDeriv f r`: the derivative of a function in the frame of a representative.

## Main results

* `SeidelSmith.contDiffWithinAt_frameDeriv`: it is smooth.
* `SeidelSmith.inverse_frameDeriv_mem_stripSections`: the sections given by vector fields.
* `SeidelSmith.frame_operator_eq`: where two maps of the strip agree, so do their linearised
  equations.
-/

open Filter Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- A bijective linear map of a space of finite dimension is invertible. -/
theorem isInvertible_of_bijective {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E] {L : E →L[ℝ] E'}
    (hL : Function.Bijective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv, rfl⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {V : Type*} [NormedAddCommGroup V]

/-- The derivative of a function is that of the function read in the chart at the point. -/
theorem hasFDerivAt_derivAt [NormedSpace ℝ V] {g : X → V} {z : X}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) g z) :
    HasFDerivAt (g ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm)
      (derivAt g z : (Fin d → ℂ) →L[ℝ] V) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) := by
  have h1 := hg.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h1 ⊢
  exact h1.hasFDerivAt univ_mem

/-- The derivative of the function `f` at the points of a representative, in its frame. -/
def frameDeriv [NormedSpace ℝ V] (f : X → V) (r : StripRep d X) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] V :=
  (derivAt f (r.map q) : (Fin d → ℂ) →L[ℝ] V).comp (r.frame q)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {f : X → V} {N : Set X} {r r' : StripRep d X}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {q : ℝ × ℝ}

/-- The derivative along a frame is smooth. -/
theorem contDiffWithinAt_frameDeriv [NormedSpace ℂ V] (hr : r.IsOver φ) (hN : IsOpen N)
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N) (hq : q ∈ strip) (hqN : r.map q ∈ N) :
    ContDiffWithinAt ℝ ∞ (frameDeriv f r) strip q := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) with he
  have hqm : r.map q ∈ e.source := mem_extChartAt_source _
  obtain ⟨hfr, hsrc⟩ := Orientation.contDiffWithinAt_frameInChart hr hq hqm
  have h1 := Conjugation.contDiffWithinAt_extChartAt_map hr hq hqm
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ e.symm)) (e (r.map q)) :=
    (contDiffAt_comp_symm hN hf (e.map_source hqm) (by rwa [e.left_inv hqm])).fderiv_right
      (m := ∞) le_rfl
  refine ((h2.comp_contDiffWithinAt q h1).clm_comp hfr).congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [hsrc, ((Conjugation.contMDiffOn_map hr).continuousOn q hq) (hN.mem_nhds hqN)]
    with p hp hpN
  ext1 v
  exact variation_eq_fderiv (ξ := fun _ => v)
    ((hf.contMDiffAt (hN.mem_nhds hpN)).mdifferentiableAt (by simp)) hp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where two maps of the strip agree, and two sections give one field, the linearised equations
agree. -/
theorem frame_operator_eq {ξ η : ℝ × ℝ → Fin d → ℂ} (hmap : r'.map =ᶠ[𝓝 q] r.map)
    (hfr : ∀ᶠ p in 𝓝 q, r'.frame p (η p) = r.frame p (ξ p))
    (h : Orientation.IsLinearizedAt r J ξ q) (h' : Orientation.IsLinearizedAt r' J η q) :
    r'.frame q (r'.operator J η q) = r.frame q (r.operator J ξ q) := by
  have hη : (fun p => r'.frameInChart (r'.map q) p (η p)) =ᶠ[𝓝 q]
      fun p => r.frameInChart (r.map q) p (ξ p) := by
    filter_upwards [hmap, hfr] with p h1 h2
    change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map q))
        (r'.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r'.frame p (η p)) = _
    rw [h2, h1, hmap.self_of_nhds]
    rfl
  have hu : (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map q) (r'.map p)) =ᶠ[𝓝 q]
      fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map p) := by
    filter_upwards [hmap] with p h1
    rw [h1, hmap.self_of_nhds]
  rw [show r'.frame q _ = _ from h', show r.frame q _ = _ from h, hη.fderiv_eq, hu.fderiv_eq,
    hfr.self_of_nhds, hmap.self_of_nhds]

/-- A field with support in a compact set, read in a frame, is a section. -/
theorem inverse_frameDeriv_mem_stripSections [NormedSpace ℂ V] (hr : r.IsOver φ) (hN : IsOpen N)
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N) {g : ℝ × ℝ → V} (hg : ContDiff ℝ ∞ g)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (h0 : ∀ q ∉ K, g q = 0)
    (hinv : ∀ q ∈ K, r.map q ∈ N ∧ (frameDeriv f r q).IsInvertible) :
    (fun q => (frameDeriv f r q).inverse (g q)) ∈ stripSections d := by
  refine FarFloer.Signs.mem_stripSections_of_support (contDiff_iff_contDiffAt.2 fun q => ?_) hK hKs
    fun q hq => by rw [h0 q hq, map_zero]
  by_cases hq : q ∈ K
  · have hn : HeegaardFloer.strip ∈ 𝓝 q := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hKs hq)) (prod_mono_left Ioo_subset_Icc_self)
    exact ((hinv q hq).2.contDiffAt_map_inverse.comp q ((contDiffWithinAt_frameDeriv hr hN hf
      (mem_of_mem_nhds hn) (hinv q hq).1).contDiffAt hn)).clm_apply hg.contDiffAt
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with p hp
    rw [h0 p hp, map_zero]

end SeidelSmith
