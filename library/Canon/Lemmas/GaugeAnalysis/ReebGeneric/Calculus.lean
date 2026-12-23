/-
Auxiliary calculus: pullbacks of one-forms, the linearised equation of a flow, cut-off functions.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Calculus lemmas for the perturbation of Reeb fields

## Main results

* `GaugeAnalysis.ReebGeneric.formDeriv_pullback`: exterior derivative and pullback commute on
  one-forms of a normed space.
* `GaugeAnalysis.ReebGeneric.hasDerivAt_fderiv_flow`: the linearised equation.
* `GaugeAnalysis.ReebGeneric.exists_cutoff`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace GaugeAnalysis.ReebGeneric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Two is at most infinity among orders of differentiability. -/
theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The exterior derivative of a one-form on a normed space, on two vectors. -/
def formDeriv (a : E → E →L[ℝ] ℝ) (z u v : E) : ℝ := fderiv ℝ a z u v - fderiv ℝ a z v u

theorem formDeriv_swap (a : E → E →L[ℝ] ℝ) (z u v : E) :
    formDeriv a z u v = -formDeriv a z v u := (neg_sub _ _).symm

/-- The pullback of a one-form. -/
def pullback (q : E → F) (a : F → F →L[ℝ] ℝ) (y : E) : E →L[ℝ] ℝ :=
  (a (q y)).comp (fderiv ℝ q y)

/-- Exterior derivative and pullback commute. -/
theorem formDeriv_pullback {q : E → F} {a : F → F →L[ℝ] ℝ} {y : E}
    (hq : ContDiffAt ℝ ∞ q y) (ha : DifferentiableAt ℝ a (q y)) (u v : E) :
    formDeriv (pullback q a) y u v = formDeriv a (q y) (fderiv ℝ q y u) (fderiv ℝ q y v) := by
  have hdq : DifferentiableAt ℝ q y := hq.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ q) y :=
    (hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun x => a (q x)) ((fderiv ℝ a (q y)).comp (fderiv ℝ q y)) y :=
    ha.hasFDerivAt.comp y hdq.hasFDerivAt
  have h2 := h1.clm_comp hd2.hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ q y :=
    hq.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le two_le_infty)
  simp only [formDeriv]
  rw [show pullback q a = fun x => (a (q x)).comp (fderiv ℝ q x) from rfl, h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsym u v]
  ring

theorem Filter.EventuallyEq.formDeriv_eq {a b : E → E →L[ℝ] ℝ} {z : E} (h : a =ᶠ[𝓝 z] b)
    (u v : E) : formDeriv a z u v = formDeriv b z u v := by
  simp only [formDeriv, h.fderiv_eq]

/-- The spatial derivative of a function of time and point moves by the spatial derivative of its
time derivative. -/
theorem hasDerivAt_fderiv_time {Φ F' : ℝ → E → F} (hΦ : ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (F' t x) t) (t : ℝ) (x v : E) :
    HasDerivAt (fun s => fderiv ℝ (Φ s) x v) (fderiv ℝ (F' t) x v) t := by
  set Ψ : ℝ × E → F := fun p => Φ p.1 p.2
  have hΨd : Differentiable ℝ Ψ := hΦ.differentiable (by simp)
  have hsl : ∀ s y w, fderiv ℝ (Φ s) y w = fderiv ℝ Ψ (s, y) (0, w) := fun s y w =>
    (DFunLike.congr_fun ((hΨd (s, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv w :)
  have htime : ∀ s y, fderiv ℝ Ψ (s, y) (1, 0) = F' s y := fun s y => by
    have h := (hΨd (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact h.unique (hd s y)
  have hd2 : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsym : IsSymmSndFDerivAt ℝ Ψ (t, x) :=
    hΦ.contDiffAt.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le two_le_infty)
  have h1 : HasDerivAt (fun s => fderiv ℝ Ψ (s, x) (0, v))
      (fderiv ℝ (fderiv ℝ Ψ) (t, x) (1, 0) (0, v)) t :=
    (ContinuousLinearMap.apply ℝ F ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
      ((hd2 (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  have ha : HasFDerivAt (fun y => fderiv ℝ Ψ (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).comp
        ((fderiv ℝ (fderiv ℝ Ψ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
    (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
      ((hd2 (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  simp only [htime] at ha
  simp only [hsl]
  rw [hsym (1, 0) (0, v)] at h1
  convert h1 using 1
  rw [ha.fderiv]
  rfl

/-- The linearised equation along a flow line. -/
theorem hasDerivAt_fderiv_flow {W : E → E} (hW : Differentiable ℝ W) {Φ : ℝ → E → E}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun s => Φ s x) (W (Φ t x)) t) (t : ℝ) (x v : E) :
    HasDerivAt (fun s => fderiv ℝ (Φ s) x v) (fderiv ℝ W (Φ t x) (fderiv ℝ (Φ t) x v)) t := by
  have hΦt : DifferentiableAt ℝ (Φ t) x :=
    ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x :)
  have h := hasDerivAt_fderiv_time (F' := fun s y => W (Φ s y)) hΦ hd t x v
  rwa [show (fun y => W (Φ t y)) = W ∘ Φ t from rfl, fderiv_comp x (hW _) hΦt] at h

/-- A smooth function with compact support in an open set which is one near a compact subset. -/
theorem exists_cutoff [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ y = 1 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  have hs : tsupport f ⊆ closure V := closure_mono fun y hy => by
    by_contra hyV
    exact hy (hf0.self_of_nhdsSet y hyV)
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hVc.of_isClosed_subset isClosed_closure hs,
    hs.trans hVU, fun z hz => eventually_nhdsSet_iff_forall.1 hf1 z hz⟩

end GaugeAnalysis.ReebGeneric
