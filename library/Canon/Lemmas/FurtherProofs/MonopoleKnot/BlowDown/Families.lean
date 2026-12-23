/-
Maps of pairs that take smooth families to smooth families, and their derivatives.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Calculus

/-!
# Smooth maps of pairs

The perturbed gradient of the Chern-Simons-Dirac functional takes smooth families of pairs to smooth
families if the perturbation does.  For such a map the derivative along a curve `x + s h + s² k` at
`s = 0` only depends on `x` and `h`.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsSmoothMap q`: smooth families go to smooth families.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothMap_gradient`: the perturbed gradient.
* `FurtherProofs.MonopoleKnot.hasDerivAt_apply_curve`: the derivative along a curve.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P → MonopoleFloer.Field Y}

/-- The map takes smooth families of pairs to smooth families. -/
def IsSmoothMap {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  ∀ (n : ℕ) (z : (Fin n → ℝ) → MonopoleFloer.Field Y), IsSmoothFamily z →
    IsSmoothFamily fun p => q (z p)

/-- The gradient of a functional perturbed by a smooth map is a smooth map. -/
theorem isSmoothMap_gradient (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) : IsSmoothMap (gradient he u q) := fun n z hz => by
  have h := isSmoothFamily_gradient he hn hz
  simp only [gradient_eq_add he u q]
  exact ⟨h.1.add (hq n z hz).1, h.2.add (hq n z hz).2⟩

/-- A smooth map takes smooth families with parameters in any space of finite dimension to smooth
families. -/
theorem IsSmoothMap.isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [FiniteDimensional ℝ P]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
    {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) : IsSmoothFamily fun p => q (z p) := by
  let E := (Module.finBasis ℝ P).equivFunL
  have h1 : ContMDiff (𝓘(ℝ, Fin (Module.finrank ℝ P) → ℝ).prod (𝓡 3)) (𝓘(ℝ, P).prod (𝓡 3)) ∞
      fun p : (Fin (Module.finrank ℝ P) → ℝ) × Y => (E.symm p.1, p.2) :=
    (E.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓘(ℝ, Fin (Module.finrank ℝ P) → ℝ).prod (𝓡 3)) ∞
      fun p : P × Y => (E p.1, p.2) :=
    (E.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h := hq _ (fun p => z (E.symm p)) ⟨hz.1.comp h1, hz.2.comp h1⟩
  have e1 : ∀ p : P, E.symm (E p) = p := E.symm_apply_apply
  exact ⟨(h.1.comp h2).congr fun p => by simp [e1], (h.2.comp h2).congr fun p => by simp [e1]⟩

/-- The derivative on the diagonal of a map of two parameters which is constant for `s = 0`. -/
theorem hasDerivAt_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 2 → ℝ) → V} (hf : DifferentiableAt ℝ f 0) (h0 : ∀ t : ℝ, f ![0, t] = f 0) :
    HasDerivAt (fun s : ℝ => f ![s, s]) (deriv (fun s : ℝ => f ![s, 0]) 0) 0 := by
  have hc : ∀ v : Fin 2 → ℝ, HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f 0 v) 0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt f (fderiv ℝ f 0) ((fun s : ℝ => s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have e1 : ∀ s : ℝ, s • ![(1 : ℝ), 1] = ![s, s] := fun s => by simp
  have e2 : ∀ s : ℝ, s • ![(1 : ℝ), 0] = ![s, 0] := fun s => by simp
  have e3 : ∀ s : ℝ, s • ![(0 : ℝ), 1] = ![0, s] := fun s => by simp
  have h1 := hc ![1, 1]
  have h2 := hc ![1, 0]
  have h3 := hc ![0, 1]
  simp only [e1, e2, e3, h0] at h1 h2 h3
  have h4 : fderiv ℝ f 0 ![1, 1] = fderiv ℝ f 0 ![1, 0] := by
    rw [show (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] by simp, map_add,
      h3.unique (hasDerivAt_const 0 (f 0)), add_zero]
  rwa [h2.deriv, ← h4]

/-- At each point a smooth family depends smoothly on the parameter. -/
theorem contDiff_of_isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {z : P → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (y : Y) :
    ContDiff ℝ ∞ (fun p => (z p).1 y) ∧ ContDiff ℝ ∞ fun p => (z p).2 y := by
  have hi : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P).prod (𝓡 3)) ∞ fun p : P => (p, y) :=
    contMDiff_id.prodMk contMDiff_const
  exact ⟨(hz.1.comp hi).contDiff, (hz.2.comp hi).contDiff⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **The derivative of a smooth map along a curve** `x + s h + s² k` at `s = 0`. -/
theorem hasDerivAt_apply_curve (hq : IsSmoothMap q) {x h k : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) (y : Y) :
    HasDerivAt (fun s : ℝ => (q (x + s • h + s ^ 2 • k)).1 y) ((fieldDerivative q ![h] x).1 y) 0 ∧
      HasDerivAt (fun s : ℝ => (q (x + s • h + s ^ 2 • k)).2 y)
        ((fieldDerivative q ![h] x).2 y) 0 := by
  set z : (Fin 2 → ℝ) → MonopoleFloer.Field Y := fun p => x + p 0 • (h + p 1 • k) with hz
  have hzs : IsSmoothFamily z := by
    have h0 : ∀ i, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (Fin 2 → ℝ) × Y => p.1 i := fun i =>
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
    exact ⟨(hx.1.comp contMDiff_snd).add ((h0 0).smul ((hh.1.comp contMDiff_snd).add
        ((h0 1).smul (hk.1.comp contMDiff_snd)))),
      (hx.2.comp contMDiff_snd).add ((h0 0).smul ((hh.2.comp contMDiff_snd).add
        ((h0 1).smul (hk.2.comp contMDiff_snd))))⟩
  have hc := contDiff_of_isSmoothFamily (hq 2 z hzs) y
  have e1 : ∀ s : ℝ, z ![s, s] = x + s • h + s ^ 2 • k := fun s => by
    simp [hz, smul_add, smul_smul, sq, add_assoc]
  have e2 : ∀ s : ℝ, z ![s, 0] = x + s • h := fun s => by simp [hz]
  have e3 : ∀ s : ℝ, z ![0, s] = z 0 := fun s => by simp [hz]
  have h1 := hasDerivAt_diagonal (hc.1.differentiable (by simp) 0) fun t => by rw [e3]
  have h2 := hasDerivAt_diagonal (hc.2.differentiable (by simp) 0) fun t => by rw [e3]
  simp only [e1, e2] at h1 h2
  exact ⟨h1, h2⟩

/-- A constant family is smooth. -/
theorem isSmoothFamily_const {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : IsSmoothFamily fun _ : P => x :=
  ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩

/-- The line through a smooth pair along a smooth variation is a smooth path. -/
theorem isSmoothFamily_add_smul {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {x h : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) : IsSmoothFamily fun s : ℝ => x + s • h := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
  exact ⟨(hx.1.comp contMDiff_snd).add (hs.smul (hh.1.comp contMDiff_snd)),
    (hx.2.comp contMDiff_snd).add (hs.smul (hh.2.comp contMDiff_snd))⟩

/-- The derivative of a smooth map at a smooth pair along a smooth variation is smooth. -/
theorem isSmoothField_fieldDerivative (hq : IsSmoothMap q) {x h : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) :
    IsSmoothField (fieldDerivative q ![h] x) := by
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h := hq.isSmoothFamily (isSmoothFamily_add_smul hx hh)
  exact ⟨(contMDiff_deriv_family h.1).comp hi, (contMDiff_deriv_family h.2).comp hi⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

variable (he) in
include he in
/-- Differentiation under the integral sign over the compact manifold. -/
theorem hasDerivAt_integral {f : ℝ × Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ y, f (s, y) ∂frameVolume e)
      (∫ y, deriv (fun s => f (s, y)) s₀ ∂frameVolume e) s₀ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have h1 := ParametricManifoldIntegral.hasFDerivAt_integral (μ := frameVolume e) (w := fun _ => 1)
    isOpen_univ continuous_const hf.contMDiffOn (mem_univ s₀)
  have h2 := ParametricManifoldIntegral.fderiv_integral_apply (μ := frameVolume e) (w := fun _ => 1)
    isOpen_univ continuous_const hf.contMDiffOn (mem_univ s₀) 1
  have h3 := h1.differentiableAt.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, h2] at h3
  simpa only [one_smul, fderiv_apply_one_eq_deriv] using h3

end FurtherProofs.MonopoleKnot
