/-
Maps that carry the linearised equation of holomorphic strips to another one.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Chart
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# Functions along sections of a strip

Let `f` be a function on a manifold, with values in a vector space, whose differential carries the
almost complex structures `J_s` to structures `A` of the vector space.  Then it carries solutions of
the linearised equation along a `J`-holomorphic strip to solutions of the linearised equation for
`A`.

## Main definitions

* `SeidelSmith.variation f r ξ`: the derivative of `f` along the section `ξ`.

## Main results

* `SeidelSmith.linearised_comp`: the equation in vector spaces.
* `SeidelSmith.variation_equation`: the equation along strips of a manifold.
-/

open Filter Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Core

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : E → E'} {A : E → E →L[ℝ] E} {A' : E' → E' →L[ℝ] E'}
  {f ξ : ℝ × ℝ → E} {p : ℝ × ℝ}

/-- **Maps carry the linearised equation to the linearised equation.** -/
theorem linearised_comp (hF : ContDiffAt ℝ 2 F (f p)) (hA : DifferentiableAt ℝ A (f p))
    (hA' : DifferentiableAt ℝ A' (F (f p)))
    (hint : ∀ᶠ z in 𝓝 (f p), ∀ v, fderiv ℝ F z (A z v) = A' (F z) (fderiv ℝ F z v))
    (hf : DifferentiableAt ℝ f p) (hξ : DifferentiableAt ℝ ξ p)
    (heq : fderiv ℝ f p (1, 0) + A (f p) (fderiv ℝ f p (0, 1)) = 0) :
    DifferentiableAt ℝ (fun q => fderiv ℝ F (f q) (ξ q)) p ∧
    fderiv ℝ (fun q => fderiv ℝ F (f q) (ξ q)) p (1, 0) +
        A' (F (f p)) (fderiv ℝ (fun q => fderiv ℝ F (f q) (ξ q)) p (0, 1)) +
        fderiv ℝ A' (F (f p)) (fderiv ℝ F (f p) (ξ p)) (fderiv ℝ (F ∘ f) p (0, 1)) =
      fderiv ℝ F (f p) (fderiv ℝ ξ p (1, 0) + A (f p) (fderiv ℝ ξ p (0, 1)) +
        fderiv ℝ A (f p) (ξ p) (fderiv ℝ f p (0, 1))) := by
  have hG : DifferentiableAt ℝ (fderiv ℝ F) (f p) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF1 : DifferentiableAt ℝ F (f p) := hF.differentiableAt two_ne_zero
  set B := fderiv ℝ (fderiv ℝ F) (f p) with hB
  have hsymm : ∀ v w, B v w = B w v := fun v w =>
    hF.isSymmSndFDerivAt (by simp) v w
  have hcomp : HasFDerivAt (fun q => fderiv ℝ F (f q)) (B.comp (fderiv ℝ f p)) p :=
    hG.hasFDerivAt.comp p hf.hasFDerivAt
  have hg := hcomp.clm_apply hξ.hasFDerivAt
  have hg' : ∀ v, fderiv ℝ (fun q => fderiv ℝ F (f q) (ξ q)) p v =
      fderiv ℝ F (f p) (fderiv ℝ ξ p v) + B (fderiv ℝ f p v) (ξ p) := fun v => by
    rw [hg.fderiv]
    rfl
  have hFf : fderiv ℝ (F ∘ f) p (0, 1) = fderiv ℝ F (f p) (fderiv ℝ f p (0, 1)) := by
    rw [fderiv_comp p hF1 hf]
    rfl
  -- the derivative of the intertwining relation
  have hder : ∀ w v, B w (A (f p) v) + fderiv ℝ F (f p) (fderiv ℝ A (f p) w v) =
      fderiv ℝ A' (F (f p)) (fderiv ℝ F (f p) w) (fderiv ℝ F (f p) v) +
        A' (F (f p)) (B w v) := by
    intro w v
    have h1 : HasFDerivAt (fun z => fderiv ℝ F z (A z v)) _ (f p) :=
      hG.hasFDerivAt.clm_apply (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v (f p)))
    have h2 : HasFDerivAt (fun z => A' (F z) (fderiv ℝ F z v)) _ (f p) :=
      (hA'.hasFDerivAt.comp (f p) hF1.hasFDerivAt).clm_apply
        (hG.hasFDerivAt.clm_apply (hasFDerivAt_const v (f p)))
    have h3 := congrArg (fun L => L w) (h1.unique (h2.congr_of_eventuallyEq
      (hint.mono fun z hz => hz v)))
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at h3
    rw [add_comm, h3, add_comm]
    rfl
  refine ⟨hg.differentiableAt, ?_⟩
  have h1 := hder (ξ p) (fderiv ℝ f p (0, 1))
  have h2 : B (ξ p) (fderiv ℝ f p (1, 0)) + B (ξ p) (A (f p) (fderiv ℝ f p (0, 1))) = 0 := by
    rw [← map_add, heq, map_zero]
  have h3 := hint.self_of_nhds (fderiv ℝ ξ p (0, 1))
  rw [hg', hg', hFf, map_add, map_add, map_add, h3, hsymm (fderiv ℝ f p (1, 0)),
    hsymm (fderiv ℝ f p (0, 1))]
  linear_combination (norm := module) h2 - h1

end Core

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function along a section of a representative. -/
def variation (f : X → V) (r : StripRep d X) (ξ : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ) : V :=
  derivAt f (r.map q) (r.frame q (ξ q))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {f : X → V} {N : Set X} {r : StripRep d X}
  {ξ : ℝ × ℝ → Fin d → ℂ} {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- The variation read in a chart. -/
theorem variation_eq_fderiv {x₀ : X} {q : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f (r.map q))
    (hq : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source) :
    variation f r ξ q = fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (r.map q)) (r.frameInChart x₀ q (ξ q)) := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀
  set m := r.map q
  have hq' : m ∈ (chartAt (Fin d → ℂ) x₀).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
  have hinv : φ.symm (φ m) = m := φ.left_inv hq
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) (f ∘ φ.symm) (φ m) :=
    MDifferentiableAt.comp (φ m) (by rwa [hinv]) (((contMDiffOn_extChartAt_symm (n := ∞) x₀
      ).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hq))).mdifferentiableAt
        (by simp))
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ m :=
    mdifferentiableAt_extChartAt hq'
  have h3 := hasMFDerivAt_unique hf.hasMFDerivAt ((h1.hasMFDerivAt.comp m h2.hasMFDerivAt
    ).congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [extChartAt_source_mem_nhds' (I := 𝓘(ℝ, Fin d → ℂ)) hq] with x hx
      exact (congrArg f (φ.left_inv hx)).symm))
  rw [mfderiv_eq_fderiv] at h3
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] V => L (r.frame q (ξ q))) h3

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The variation of a function solves the linearised equation.** -/
theorem variation_equation (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hr : r.IsOver φ)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hlin : r.IsLinearization J)
    (hN : IsOpen N) (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N) {A : V → V →L[ℝ] V}
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hpN : r.map p ∈ N)
    (hA : DifferentiableAt ℝ A (f (r.map p)))
    (hint : ∀ x ∈ N, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f x (J p.1 x v) : V) =
        A (f x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f x v)) (hξ : ξ ∈ stripSections d) :
    DifferentiableAt ℝ (variation f r ξ) p ∧
      fderiv ℝ (variation f r ξ) p (1, 0) +
          A (f (r.map p)) (fderiv ℝ (variation f r ξ) p (0, 1)) +
          fderiv ℝ A (f (r.map p)) (variation f r ξ p) (fderiv ℝ (f ∘ r.map) p (0, 1)) =
        variation f r (r.operator J ξ) p := by
  set x₀ := r.map p with hx₀
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, trivial⟩
  have hsn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono_left Ioo_subset_Icc_self)
  have hpm : r.map p ∈ φ.source := mem_extChartAt_source x₀
  have hfh : ContDiffAt ℝ ∞ (fun q => φ (r.map q)) p :=
    (Conjugation.contDiffWithinAt_extChartAt_map hr hps hpm).contDiffAt hsn
  obtain ⟨hfr, hsrc⟩ := Orientation.contDiffWithinAt_frameInChart hr hps hpm
  rw [nhdsWithin_eq_nhds.2 hsn] at hsrc
  have hξs : ContDiffAt ℝ ∞ ξ p := (hξ.1.2.1 p hps).contDiffAt hsn
  set η : ℝ × ℝ → Fin d → ℂ := fun q => r.frameInChart x₀ q (ξ q) with hη
  have hηs : ContDiffAt ℝ ∞ η p := (hfr.contDiffAt hsn).clm_apply hξs
  -- the function in the chart
  set F : (Fin d → ℂ) → V := f ∘ φ.symm with hF
  have ht : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have hinv : φ.symm (φ x₀) = x₀ := extChartAt_to_inv x₀
  have hsymm : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ φ.symm z :=
    fun z hz => (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hfN : ∀ x ∈ N, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f x := fun x hx =>
    hf.contMDiffAt (hN.mem_nhds hx)
  have hFs : ∀ z ∈ φ.target, φ.symm z ∈ N → ContDiffAt ℝ ∞ F z := fun z hz hzN =>
    ((hfN _ hzN).comp z (hsymm z hz)).contDiffAt
  have hev : ∀ᶠ z in 𝓝 (φ x₀), z ∈ φ.target ∧ φ.symm z ∈ N := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds ht,
      (hsymm _ ht).continuousAt.preimage_mem_nhds (hN.mem_nhds (by rwa [hinv]))] with z h1 h2
      using ⟨h1, h2⟩
  -- the structure in the chart
  set B : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] Fin d → ℂ := fun z => coefficients J x₀ (p.1, z) with hB
  have hBd : DifferentiableAt ℝ B (φ x₀) := by
    have h1 : ContDiffOn ℝ ∞ B φ.target :=
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 x₀).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hps.1, hz⟩
    exact (h1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds ht)).differentiableAt (by simp)
  have hrel : ∀ᶠ z in 𝓝 (φ x₀), ∀ v, fderiv ℝ F z (B z v) = A (F z) (fderiv ℝ F z v) := by
    filter_upwards [hev] with z hz v
    let D : (Fin d → ℂ) →L[ℝ] V := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f (φ.symm z)
    let D' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm z
    have h0 : HasFDerivAt F (D.comp D') z :=
      (((hfN _ hz.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        ((hsymm z hz.1).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h1 : ∀ w : Fin d → ℂ, fderiv ℝ F z w = D (D' w) :=
      fun w => ContinuousLinearMap.ext_iff.1 h0.fderiv w
    have h2 := PathSpace.mfderiv_chart_symm_apply x₀ hz.1
      (J p.1 (φ.symm z) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm z v))
    rw [h1, h1]
    refine Eq.trans ?_ (hint _ hz.2 _)
    exact congrArg D h2
  -- the equation of the disc
  have hform : r.map =ᶠ[𝓝 p] stripForm u := by
    filter_upwards [hsn] with q hq
    rw [hmap q hq, Transverse.diskExtension_stripPoint]
  have heq : fderiv ℝ (fun q => φ (r.map q)) p (1, 0) +
      B (φ (r.map p)) (fderiv ℝ (fun q => φ (r.map q)) p (0, 1)) = 0 := by
    have h1 := StripDisc.stripForm_equation hJ.1 hu (W := φ.source) (isOpen_extChartAt_source x₀)
      (φ := φ) (by rw [extChartAt_source]; exact contMDiffOn_extChartAt)
      (A := fun s z => coefficients J x₀ (s, z))
      (fun s _ q hq v => MapChart.coefficients_apply_mfderiv J x₀ s hq v) hp.1
      (by rw [← hform.self_of_nhds]; exact hpm)
    rw [← hform.self_of_nhds] at h1
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun q => φ (r.map q)) (f := φ ∘ stripForm u)
      (hform.mono fun q hq => congrArg φ hq)]
    exact h1
  have hvar : variation f r ξ =ᶠ[𝓝 p] fun q => fderiv ℝ F (φ (r.map q)) (η q) := by
    have h1 : ∀ᶠ q in 𝓝 p, r.map q ∈ N :=
      ((Conjugation.contMDiffOn_map hr).contMDiffAt hsn).continuousAt.preimage_mem_nhds
        (hN.mem_nhds hpN)
    filter_upwards [hsrc, h1] with q hq hqN
    exact variation_eq_fderiv ((hfN _ hqN).mdifferentiableAt (by simp)) hq
  have hFx : F (φ (r.map p)) = f (r.map p) := congrArg f hinv
  have hFm : F ∘ (fun q => φ (r.map q)) =ᶠ[𝓝 p] f ∘ r.map :=
    hsrc.mono fun q hq => congrArg f (φ.left_inv hq)
  have hcore := linearised_comp (F := F) (A := B) (A' := A) (f := fun q => φ (r.map q)) (ξ := η)
    ((hFs _ ht (by rwa [hinv])).of_le ENat.LEInfty.out) hBd (by rwa [hFx]) hrel
    (hfh.differentiableAt (by simp)) (hηs.differentiableAt (by simp)) heq
  have hv0 : fderiv ℝ F (φ (r.map p)) (η p) = variation f r ξ p := hvar.self_of_nhds.symm
  rw [hFx, hFm.fderiv_eq, ← hvar.fderiv_eq, hv0] at hcore
  refine ⟨hcore.1.congr_of_eventuallyEq hvar, hcore.2.trans ?_⟩
  have hself : ∀ v : Fin d → ℂ, r.frameInChart x₀ p v = r.frame p v := fun v => by
    have h1 := mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := x₀)
    exact ContinuousLinearMap.ext_iff.1 h1 (r.frame p v)
  have h1 := hlin ξ hξ p hp
  rw [pathInChart_eq_coefficients] at h1
  rw [variation_eq_fderiv ((hfN _ hpN).mdifferentiableAt (by simp)) hpm, hself, h1]
  have h2 : J p.1 (r.map p) (fderiv ℝ η p (0, 1)) = B (φ (r.map p)) (fderiv ℝ η p (0, 1)) :=
    (Conjugation.coefficients_self J x₀ p.1 _).symm
  have h3 : η p = r.frame p (ξ p) := hself (ξ p)
  rw [h3, ← h2]

end SeidelSmith
