/-
Two transverse arcs on a surface as the axes of a box.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The box at a crossing

Two smooth curves on a surface that pass through one interior point with independent velocities are
the two axes of a small box, a smooth embedding of a square of the plane.

* `FurtherNotions.Bracelet.exists_crossBox`: the box.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **The box at a crossing.** Two curves through an interior point of a surface with independent
velocities are the axes of a box inside a given neighbourhood. -/
theorem exists_crossBox (hE : Module.finrank ℝ E = 2) {a b : ℝ → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) I ∞ a) (hb : ContMDiff 𝓘(ℝ, ℝ) I ∞ b) (hab : b 0 = a 0)
    (hi : I.IsInteriorPoint (a 0))
    (hind : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ) : E), mfderiv 𝓘(ℝ, ℝ) I b 0 (1 : ℝ)])
    {O : Set S} (hO : O ∈ 𝓝 (a 0)) :
    ∃ ρ > 0, ∃ Q : ℝ × ℝ → S, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Q (ball 0 ρ) ∧ InjOn Q (ball 0 ρ) ∧
      MapsTo Q (ball 0 ρ) O ∧
      (∀ z ∈ ball 0 ρ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q z)) ∧
      (∀ x, |x| < ρ → Q (x, 0) = a x) ∧ ∀ y, |y| < ρ → Q (0, y) = b y := by
  have hfd : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  set e := extChartAt I (a 0)
  have hea : a 0 ∈ e.source := mem_extChartAt_source (a 0)
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hea
  -- the curves in the chart
  have hA : ContDiffAt ℝ ∞ (e ∘ a) 0 :=
    (contMDiffAt_extChartAt.comp (0 : ℝ) ha.contMDiffAt).contDiffAt
  have hB : ContDiffAt ℝ ∞ (e ∘ b) 0 := by
    have h : ContMDiffAt I 𝓘(ℝ, E) ∞ e (b 0) := hab ▸ contMDiffAt_extChartAt
    exact (h.comp (0 : ℝ) hb.contMDiffAt).contDiffAt
  set D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e (a 0)
  set va : E := mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ)
  set vb : E := mfderiv 𝓘(ℝ, ℝ) I b 0 (1 : ℝ)
  have hdA : fderiv ℝ (e ∘ a) 0 1 = D va := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (0 : ℝ) (mdifferentiableAt_extChartAt
      (mem_chart_source H _)) (ha.mdifferentiable (by simp) 0)]
    rfl
  have hdB : fderiv ℝ (e ∘ b) 0 1 = D vb := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (0 : ℝ) (hab ▸ mdifferentiableAt_extChartAt
      (mem_chart_source H _)) (hb.mdifferentiable (by simp) 0), hab]
    rfl
  set F : ℝ × ℝ → E := fun z => (e ∘ a) z.1 + (e ∘ b) z.2 - e (a 0) with hFdef
  have hF : ContDiffAt ℝ ∞ F 0 :=
    ((hA.comp (0 : ℝ × ℝ) contDiffAt_fst).add (hB.comp (0 : ℝ × ℝ) contDiffAt_snd)).sub
      contDiffAt_const
  set L : ℝ × ℝ →L[ℝ] E := (fderiv ℝ (e ∘ a) 0).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (fderiv ℝ (e ∘ b) 0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hFL : HasFDerivAt F L 0 := by
    have h1 := (hA.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hB.differentiableAt (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp (g := e ∘ a) (f := Prod.fst) (0 : ℝ × ℝ) h1 hasFDerivAt_fst
    have h4 := HasFDerivAt.comp (g := e ∘ b) (f := Prod.snd) (0 : ℝ × ℝ) h2 hasFDerivAt_snd
    exact (h3.add h4).sub_const (e (a 0))
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun z hz => ?_
    have h1 : L z = D (z.1 • va + z.2 • vb) := by
      rw [map_add, map_smul, map_smul, ← hdA, ← hdB, ← map_smul, ← map_smul]
      simp [L]
    have h2 : Function.Injective D := hinv.injective
    have h3 := LinearIndependent.pair_iff.1 hind _ _
      (h2 ((h1.symm.trans hz).trans (map_zero D).symm))
    exact Prod.ext h3.1 h3.2
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, hE]
  set L' : (ℝ × ℝ) ≃L[ℝ] E :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hLinj hdim).toContinuousLinearEquiv
  have hL' : (L' : ℝ × ℝ →L[ℝ] E) = L := ContinuousLinearMap.ext fun z => rfl
  have hFL' : HasFDerivAt F (L' : ℝ × ℝ →L[ℝ] E) 0 := hL' ▸ hFL
  set φ := hF.toOpenPartialHomeomorph F hFL' (by simp)
  -- all the conditions hold near the origin
  have hF0 : F 0 = e (a 0) := by simp [F, hab]
  have htgt : interior e.target ∈ 𝓝 (F 0) :=
    hF0 ▸ isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hi)
  have h1 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), F z ∈ interior e.target := hF.continuousAt htgt
  have h2 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), e.symm (F z) ∈ O := by
    have h : ContinuousAt e.symm (F 0) := hF0 ▸ continuousAt_extChartAt_symm (a 0)
    refine ContinuousAt.comp (g := e.symm) h hF.continuousAt ?_
    rwa [Function.comp_apply, hF0, e.left_inv hea]
  have h3 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Function.Injective (fderiv ℝ F z) := by
    have h : ContinuousAt (fderiv ℝ F) 0 :=
      (hF.fderiv_right (m := 0) (by simp)).continuousAt
    have h' : range ((↑) : ((ℝ × ℝ) ≃L[ℝ] E) → (ℝ × ℝ) →L[ℝ] E) ∈ 𝓝 (fderiv ℝ F 0) :=
      hFL'.fderiv ▸ ContinuousLinearEquiv.nhds L'
    filter_upwards [h h'] with z ⟨M, hM⟩
    rw [← hM]
    exact M.injective
  have h5 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), a z.1 ∈ e.source ∧ b z.2 ∈ e.source := by
    have hs := (isOpen_extChartAt_source (I := I) (a 0)).mem_nhds hea
    have h := (ha.continuous.comp continuous_fst).tendsto' (0 : ℝ × ℝ) (a 0) rfl
    have h' := (hb.continuous.comp continuous_snd).tendsto' (0 : ℝ × ℝ) (a 0) hab
    exact (h.eventually hs).and (h'.eventually hs)
  have h6 : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ φ.source :=
    φ.open_source.mem_nhds (hF.mem_toOpenPartialHomeomorph_source hFL' (by simp))
  obtain ⟨ρ, hρ, hall⟩ :=
    Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (h3.and (h5.and h6))))
  have hsm : ∀ z ∈ ball (0 : ℝ × ℝ) ρ, ContDiffAt ℝ ∞ F z := fun z hz => by
    obtain ⟨-, -, -, ⟨hza, hzb⟩, -⟩ := hall z hz
    rw [extChartAt_source] at hza hzb
    have h := ((contMDiffAt_extChartAt' hza).comp z.1 ha.contMDiffAt).contDiffAt
    have h' := ((contMDiffAt_extChartAt' hzb).comp z.2 hb.contMDiffAt).contDiffAt
    exact ((h.comp z contDiffAt_fst).add (h'.comp z contDiffAt_snd)).sub contDiffAt_const
  have hQ : ∀ z ∈ ball (0 : ℝ × ℝ) ρ, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z => e.symm (F z)) z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (a 0)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 (hall z hz).1)).comp z (hsm z hz).contMDiffAt
  refine ⟨ρ, hρ, fun z => e.symm (F z), fun z hz => (hQ z hz).contMDiffWithinAt, ?_,
    fun z hz => (hall z hz).2.1, ?_, ?_, ?_⟩
  · intro z hz w hw h
    exact φ.injOn (hall z hz).2.2.2.2 (hall w hw).2.2.2.2
      (e.symm.injOn (interior_subset (hall z hz).1) (interior_subset (hall w hw).1) h)
  · intro z hz v w hvw
    have hee : e ∘ (fun z => e.symm (F z)) =ᶠ[𝓝 z] F := by
      filter_upwards [(hsm z hz).continuousAt (isOpen_interior.mem_nhds (hall z hz).1)] with u hu
      exact e.right_inv (interior_subset hu)
    have hsrc : e.symm (F z) ∈ (chartAt H (a 0)).source := by
      rw [← extChartAt_source (I := I)]
      exact e.map_target (interior_subset (hall z hz).1)
    have hd : fderiv ℝ F z = (mfderiv I 𝓘(ℝ, E) e (e.symm (F z))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z => e.symm (F z)) z) := by
      rw [← mfderiv_eq_fderiv, ← hee.mfderiv_eq]
      exact mfderiv_comp z (mdifferentiableAt_extChartAt hsrc)
        ((hQ z hz).mdifferentiableAt (by simp))
    refine (hall z hz).2.2.1 ?_
    rw [hd]
    exact congrArg (mfderiv I 𝓘(ℝ, E) e (e.symm (F z))) hvw
  · intro x hx
    have hz : ((x, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) ρ := by
      simpa [Prod.norm_def] using hx
    have h : F (x, 0) = e (a x) := by simp [F, hab]
    change e.symm (F (x, 0)) = a x
    rw [h, e.left_inv (hall _ hz).2.2.2.1.1]
  · intro y hy
    have hz : ((0, y) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) ρ := by
      simpa [Prod.norm_def] using hy
    have h : F (0, y) = e (b y) := by simp [F]
    change e.symm (F (0, y)) = b y
    rw [h, e.left_inv (hall _ hz).2.2.2.1.2]

end FurtherNotions.Bracelet
