/-
The derivative in the parameter of the differentials of a smooth family of functions.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.Slice
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentials of smooth families

For a smooth family of functions on a manifold the derivative in the parameter commutes with the
differential.

## Main results

* `FurtherTheory.Faithful.hasDerivAt_rawDeriv_family`
-/

open Filter Disproofs Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E H M T G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth family of functions read in a chart. -/
theorem contDiffOn_chart_family {f : T × M → G} (hf : ContMDiff (𝓘(ℝ, T).prod I) 𝓘(ℝ, G) ∞ f)
    (x₀ : M) : ContDiffOn ℝ ∞ (fun q : T × E => f (q.1, (extChartAt I x₀).symm q.2))
      (univ ×ˢ (extChartAt I x₀).target) := by
  have h1 : ContMDiffOn 𝓘(ℝ, T × E) (𝓘(ℝ, T).prod I) ∞
      (fun q : T × E => (q.1, (extChartAt I x₀).symm q.2)) (univ ×ˢ (extChartAt I x₀).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  exact contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h1)

omit [IsManifold I ∞ M] in
/-- The differential of a function along a vector is the derivative along a curve in a chart. -/
theorem hasDerivAt_comp_extChartAt_symm [I.Boundaryless] {f : M → G} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, G) f x) (v : E) :
    HasDerivAt (fun t : ℝ => f ((extChartAt I x).symm (extChartAt I x x + t • v)))
      (rawDeriv I 𝓘(ℝ, G) f x v) 0 := by
  have h1 : HasFDerivAt (fun z => f ((extChartAt I x).symm z)) (rawDeriv I 𝓘(ℝ, G) f x)
      (extChartAt I x x) := by
    have h := hf.hasMFDerivAt.2
    rw [I.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have h2 : HasDerivAt (fun t : ℝ => extChartAt I x x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (extChartAt I x x)
  have h3 : extChartAt I x x = extChartAt I x x + (0 : ℝ) • v := by rw [zero_smul, add_zero]
  rw [h3] at h1
  exact h1.comp_hasDerivAt 0 h2

/-- **The derivative in the parameter of the differentials** of a smooth family of functions is the
differential of the derivative. -/
theorem hasDerivAt_rawDeriv_family [I.Boundaryless] {f : T × M → G}
    (hf : ContMDiff (𝓘(ℝ, T).prod I) 𝓘(ℝ, G) ∞ f) (y e : T) {f' : M → G}
    (hf' : ∀ x, HasDerivAt (fun τ : ℝ => f (y + τ • e, x)) (f' x) 0) {x : M}
    (hf's : MDifferentiableAt I 𝓘(ℝ, G) f' x) (v : E) :
    HasDerivAt (fun τ : ℝ => rawDeriv I 𝓘(ℝ, G) (fun x => f (y + τ • e, x)) x v)
      (rawDeriv I 𝓘(ℝ, G) f' x v) 0 := by
  set c := extChartAt I x with hc
  set K : ℝ × E → G := fun q => f (y + q.1 • e, c.symm q.2) with hKdef
  have ho : IsOpen ((univ : Set ℝ) ×ˢ c.target) := isOpen_univ.prod (isOpen_extChartAt_target x)
  have hK : ContDiffOn ℝ ∞ K (univ ×ˢ c.target) :=
    (contDiffOn_chart_family hf x).comp (f := fun q : ℝ × E => (y + q.1 • e, q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hKd : ∀ τ, ∀ z ∈ c.target, HasFDerivAt K (fderiv ℝ K (τ, z)) (τ, z) := fun τ z hz =>
    ((hK.contDiffAt (ho.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)).hasFDerivAt
  have hz : c x ∈ c.target := mem_extChartAt_target x
  have h0 : ∀ {h : M → G}, MDifferentiableAt I 𝓘(ℝ, G) h x →
      rawDeriv I 𝓘(ℝ, G) h x v = fderiv ℝ (fun z => h (c.symm z)) (c x) v := fun {h} hh => by
    have h1 := hh.mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at h1
    exact congrArg (fun L : E →L[ℝ] G => L v) h1
  have h1 : ∀ τ, rawDeriv I 𝓘(ℝ, G) (fun x => f (y + τ • e, x)) x v =
      fderiv ℝ K (τ, c x) (0, v) := fun τ => by
    refine (h0 ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp))).trans ?_
    exact congrArg (fun L : E →L[ℝ] G => L v)
      (HasFDerivAt.comp (g := K) (f := fun z => (τ, z)) (c x) (hKd τ _ hz)
        (hasFDerivAt_prodMk_right τ (c x))).fderiv
  have h2 : (fun z => f' (c.symm z)) =ᶠ[𝓝 (c x)] fun z => fderiv ℝ K (0, z) (1, 0) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz] with z hz
    refine (hf' (c.symm z)).unique ?_
    exact (hKd 0 z hz).comp_hasDerivAt (f := fun τ : ℝ => (τ, z)) 0
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 z))
  have hK0 : ContDiffAt ℝ ∞ K (0, c x) := hK.contDiffAt (ho.mem_nhds ⟨mem_univ _, hz⟩)
  have h3 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (0, c x)) (0, c x) :=
    ((hK0.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h4 : fderiv ℝ (fun z => fderiv ℝ K (0, z) (1, 0)) (c x) v =
      fderiv ℝ (fderiv ℝ K) (0, c x) (0, v) (1, 0) := by
    have h5 := (HasFDerivAt.comp (g := fderiv ℝ K) (f := fun z => ((0 : ℝ), z)) (c x) h3
      (hasFDerivAt_prodMk_right 0 (c x))).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (c x))
    refine (congrArg (fun L : E →L[ℝ] G => L v) h5.fderiv).trans ?_
    simp
  have h5 : IsSymmSndFDerivAt ℝ K (0, c x) :=
    (hK0.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  rw [h0 hf's, h2.fderiv_eq, h4, h5.eq (0, v) (1, 0)]
  simp only [h1]
  have h6 := (h3.comp_hasDerivAt (f := fun τ : ℝ => (τ, c x)) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (c x)))).clm_apply
      (hasDerivAt_const 0 ((0 : ℝ), v))
  refine h6.congr_deriv ?_
  simp

end FurtherTheory.Faithful
