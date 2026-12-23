/-
Sections of a strip carried by smooth maps.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation

/-!
# Carried sections

A smooth map `g` of manifolds carries sections along a strip to sections along its image.  In frames
that converge at the ends decaying sections go to decaying ones, and those that are tangent to
subsets on the edges to sections tangent to the images.

## Main definitions

* `SeidelSmith.carrySection g r r' ξ`: the image of the section `ξ`.

## Main results

* `SeidelSmith.carrySection_mem_stripTargets`, `SeidelSmith.carrySection_mem_stripSections`: the
  image decays, and is real on the edges.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The image of a section under the derivative of the map `g`, in the frame of `r'`. -/
def carrySection (g : X → Z) (r : StripRep d X) (r' : StripRep m Z) (ξ : ℝ × ℝ → Fin d → ℂ)
    (q : ℝ × ℝ) : Fin m → ℂ :=
  r'.coframe q (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) g (r.map q) (r.frame q (ξ q)))

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {g : X → Z} {N : Set X}
  {r : StripRep d X} {r' : StripRep m Z} {ξ : ℝ × ℝ → Fin d → ℂ} {Tα Tβ : Set X} {Aα Aβ : Set Z}
  {x y : X} {ζ ζ' : Z} {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Aα Aβ ζ ζ'}

/-- The image of a section in charts. -/
theorem carrySection_eq (hr' : r'.IsOver φ') (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqN : r.map q ∈ N) (hm : r'.map q = g (r.map q)) {x₀ : X} {ζ₀ : Z}
    (hx₀ : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source)
    (hζ₀ : r'.map q ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).source) :
    carrySection g r r' ξ q = Ring.inverse (r'.frameInChart ζ₀ q)
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ ∘ g ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (r.map q)) (r.frameInChart x₀ q (ξ q))) := by
  have hgd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) g (r.map q) :=
    (hg.contMDiffAt (hN.mem_nhds hqN)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀)
      (g (r.map q)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin m → ℂ), ← hm])
  have h1 := variation_eq_fderiv (ξ := ξ) (he.comp _ hgd) hx₀
  have h2 : r'.frameInChart ζ₀ q (carrySection g r r' ξ q) =
      variation (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ ∘ g) r ξ q := by
    have h3 := ContinuousLinearMap.ext_iff.1 (hr'.2.1 q hq).1
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) g (r.map q) (r.frame q (ξ q)))
    rw [variation, derivAt, mfderiv_comp _ he hgd]
    refine (congrArg (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀)
      (r'.map q)) h3).trans ?_
    rw [hm]
    rfl
  obtain ⟨A, hA⟩ := Orientation.frameInChart_inverse (hr'.2.1 q hq) hζ₀
  rw [← Function.comp_assoc, ← h1, ← h2, ← hA, Ring.inverse_unit]
  exact (ContinuousLinearMap.ext_iff.1 A.inv_mul _).symm

/-- Smooth maps read in charts are smooth. -/
theorem contDiffAt_inCharts (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) {x₀ : X} {ζ₀ : Z} {w : Fin d → ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hwN : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm w ∈ N)
    (hwζ : g ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm w) ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).source) :
    ContDiffAt ℝ ∞
      (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ ∘ g ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) w := by
  rw [extChartAt_source] at hwζ
  exact ((contMDiffAt_extChartAt' hwζ).comp w ((hg.contMDiffAt (hN.mem_nhds hwN)).comp w
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hw)))
    ).contDiffAt

/-- The image of a smooth section is smooth. -/
theorem contDiffOn_carrySection (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) (hrN : ∀ q ∈ strip, r.map q ∈ N)
    (hm : ∀ q ∈ strip, r'.map q = g (r.map q)) (hξ : ContDiffOn ℝ ∞ ξ strip) :
    ContDiffOn ℝ ∞ (carrySection g r r' ξ) strip := by
  intro q hq
  have hx₀ := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map q)
  have hζ₀ := mem_extChartAt_source (I := 𝓘(ℝ, Fin m → ℂ)) (r'.map q)
  obtain ⟨h1, h2⟩ := Orientation.contDiffWithinAt_frameInChart hr hq hx₀
  obtain ⟨h3, h4⟩ := Orientation.contDiffWithinAt_frameInChart hr' hq hζ₀
  have h5 := Conjugation.contDiffWithinAt_extChartAt_map hr hq hx₀
  obtain ⟨A, hA⟩ := Orientation.frameInChart_inverse (hr'.2.1 q hq) hζ₀
  have h6 : ContDiffWithinAt ℝ ∞ (fun p => Ring.inverse (r'.frameInChart (r'.map q) p)) strip
      q := by
    have := contDiffAt_ringInverse ℝ A (n := ∞)
    rw [hA] at this
    exact this.comp_contDiffWithinAt q h3
  have h7 := (contDiffAt_inCharts (ζ₀ := r'.map q) hN hg (mem_extChartAt_target (r.map q))
    (by rw [extChartAt_to_inv]; exact hrN q hq)
    (by rw [extChartAt_to_inv, ← hm q hq]; exact hζ₀)).fderiv_right (m := ∞) le_rfl
  refine (h6.clm_apply ((ContDiffAt.comp_contDiffWithinAt q h7 h5).clm_apply
    (h1.clm_apply (hξ q hq)))).congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [h2, h4, self_mem_nhdsWithin] with p hp hp' hps
  exact carrySection_eq hr' hN hg hps (hrN p hps) (hm p hps) hp hp'

/-- At the ends the image of a decaying section decays. -/
theorem convergesAtEnd_carrySection (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) (hrN : ∀ q ∈ strip, r.map q ∈ N)
    (hm : ∀ q ∈ strip, r'.map q = g (r.map q)) (hξ : ξ ∈ stripTargets d) {z : X} (hz : z ∈ N)
    {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd (g z) σ) :
    ConvergesAtEnd (carrySection g r r' ξ) (fun _ => 0) σ := by
  obtain ⟨R, l, hR, -, hmap, hl, -⟩ := Orientation.exists_rep_end hr he
  obtain ⟨R', l', hR', hu', -, hl', -⟩ := Orientation.exists_rep_end hr' he'
  have hξ' : Orientation.EndLimit ξ (fun _ => 0) σ :=
    Orientation.endLimit_of_convergesAtEnd (R := 0) (hξ.2.1.mono inter_subset_left)
      contDiffOn_const fun n => by
        obtain ⟨δ, hδ, C, hC⟩ := hξ.2.2 n
        exact ⟨δ, hδ, C, 0, fun p hp _ => by simpa using hC p hp⟩
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  set e' := extChartAt 𝓘(ℝ, Fin m → ℂ) (g z) with he'
  set O : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' (N ∩ g ⁻¹' e'.source) with hO
  have hOo : IsOpen O := (continuousOn_extChartAt_symm z).isOpen_inter_preimage
    (isOpen_extChartAt_target z)
      (hg.continuousOn.isOpen_inter_preimage hN (isOpen_extChartAt_source _))
  have hzO : e z ∈ O := ⟨mem_extChartAt_target z, by
    rw [mem_preimage, extChartAt_to_inv]
    exact ⟨hz, mem_extChartAt_source _⟩⟩
  have h1 := hl'.prodMk (hmap.prodMk ((hl.prodMk hξ').comp_contDiff
    (Φ := fun p : ((Fin d → ℂ) →L[ℝ] Fin d → ℂ) × (Fin d → ℂ) => p.1 p.2)
      (contDiff_fst.clm_apply contDiff_snd)))
  have h2 := h1.comp (Φ := fun p : ℝ × ((Fin m → ℂ) →L[ℝ] Fin m → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) =>
      Ring.inverse p.2.1 (fderiv ℝ (e' ∘ g ∘ e.symm) p.2.2.1 p.2.2.2))
    (V := {p | IsUnit p.2.1 ∧ p.2.2.1 ∈ O})
    ((Units.isOpen.preimage (by fun_prop)).inter (hOo.preimage (by fun_prop))) (fun p hp => by
      obtain ⟨-, ⟨A, hA⟩, hp⟩ := hp
      have h3 := contDiffAt_ringInverse ℝ A (n := ∞)
      rw [hA] at h3
      have h4 := (contDiffAt_inCharts (ζ₀ := g z) hN hg hp.1 hp.2.1 hp.2.2).fderiv_right
        (m := ∞) le_rfl
      exact ((h3.comp p contDiffAt_snd.fst).clm_apply ((h4.comp p contDiffAt_snd.snd.fst).clm_apply
        contDiffAt_snd.snd.snd)).contDiffWithinAt) fun s hs => ⟨hu' s hs, hzO⟩
  refine ((h2.congr (T₀ := max R R') fun p hp hpR => ?_).congr_limit fun s _ => ?_).convergesAtEnd
  · exact carrySection_eq hr' hN hg hp (hrN p hp) (hm p hp)
      (hR p hp ((le_max_left _ _).trans hpR)) (hR' p hp ((le_max_right _ _).trans hpR))
  · simp

/-- The image of a decaying section decays. -/
theorem carrySection_mem_stripTargets (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) (hrN : ∀ q ∈ strip, r.map q ∈ N)
    (hx : x ∈ N) (hy : y ∈ N) (hζ : g x = ζ) (hζ' : g y = ζ')
    (hm : ∀ q ∈ strip, r'.map q = g (r.map q)) (hξ : ξ ∈ stripTargets d) :
    carrySection g r r' ξ ∈ stripTargets m := by
  subst hζ hζ'
  refine Orientation.mem_stripTargets_of_ends (fun q hq => ?_)
    (contDiffOn_carrySection hr hr' hN hg hrN hm hξ.2.1) fun σ => ?_
  · rw [carrySection, hξ.1 q hq, map_zero]
    exact (congrArg _ (map_zero (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) g _))).trans (map_zero _)
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact convergesAtEnd_carrySection hr hr' hN hg hrN hm hξ hy hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2
    · exact convergesAtEnd_carrySection hr hr' hN hg hrN hm hξ hx hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of a map carries the tangent vectors of subsets to those of their images. -/
theorem mfderiv_mem_tangentVectors_of_mapsTo (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) {T : Set X} {A : Set Z} (hT : T ⊆ N)
    (hTA : MapsTo g T A) {z : X} {v : Fin d → ℂ} (hv : v ∈ tangentVectors T z) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) g z v : Fin m → ℂ) ∈ tangentVectors A (g z) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  have h1 : ∀ t, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g (c t) := fun t =>
    hg.contMDiffAt (hN.mem_nhds (hT (hcT (mem_range_self t))))
  refine ⟨g ∘ c, fun t => (h1 t).comp t (hc t), ?_, rfl, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hTA (hcT (mem_range_self t))
  · rw [mfderiv_comp 0 ((h1 0).mdifferentiableAt (by simp)) ((hc 0).mdifferentiableAt (by simp))]
    rfl

/-- The image of a section that is real on the edges is real on the edges. -/
theorem carrySection_mem_stripSections (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hN : IsOpen N)
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ g N) (hrN : ∀ q ∈ strip, r.map q ∈ N)
    (hx : x ∈ N) (hy : y ∈ N) (hζ : g x = ζ) (hζ' : g y = ζ')
    (hm : ∀ q ∈ strip, r'.map q = g (r.map q)) (hα : Tα ⊆ N) (hβ : Tβ ⊆ N) (hgα : MapsTo g Tα Aα)
    (hgβ : MapsTo g Tβ Aβ) (hξ : ξ ∈ stripSections d) :
    carrySection g r r' ξ ∈ stripSections m := by
  have key : ∀ (q : ℝ × ℝ) (T : Set X) (A : Set Z), q ∈ strip → T ⊆ N → MapsTo g T A →
      r.frame q '' realVectors d = tangentVectors T (r.map q) →
      r'.frame q '' realVectors m = tangentVectors A (r'.map q) → ξ q ∈ realVectors d →
      carrySection g r r' ξ q ∈ realVectors m := fun q T A hq hT hTA h h' hξq => by
    have h1 := mfderiv_mem_tangentVectors_of_mapsTo hN hg hT hTA (h.subset (mem_image_of_mem _ hξq))
    rw [← hm q hq, ← h'] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    have h2 : carrySection g r r' ξ q = w :=
      (congrArg (r'.coframe q) hwe.symm).trans (ContinuousLinearMap.ext_iff.1 (hr'.2.1 q hq).2 w)
    rwa [h2]
  exact ⟨carrySection_mem_stripTargets hr hr' hN hg hrN hx hy hζ hζ' hm hξ.1, fun t =>
    ⟨key (0, t) Tβ Aβ ⟨by simp, trivial⟩ hβ hgβ (hr.2.2.2.2.1 t).2 (hr'.2.2.2.2.1 t).2 (hξ.2 t).1,
      key (1, t) Tα Aα ⟨by simp, trivial⟩ hα hgα (hr.2.2.2.2.1 t).1 (hr'.2.2.2.2.1 t).1
        (hξ.2 t).2⟩⟩

end SeidelSmith
