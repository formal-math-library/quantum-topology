/-
The calculus of the angular form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimonsPath
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Lift
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# The angular form

The angular form of a direction and a connection is natural in the parameters, odd in the
direction and closed where the direction is not zero.

## Main results

* `Gauge.AxelrodSinger.angularForm_comp`: naturality.
* `Gauge.AxelrodSinger.angularForm_neg`: the sign under the antipodal map.
* `Gauge.AxelrodSinger.extDeriv_angularForm`: it is closed.
* `Gauge.AxelrodSinger.angularForm_polar_reflect`: its sign when the polar direction is reversed.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Calculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
  {G G' : P → E₃} {α α' : P → P →L[ℝ] E₃} {q : P}

private theorem two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out

/-- The exterior derivative of a smooth form on a vector space is smooth. -/
theorem contDiffAt_extDeriv {η : P → P [⋀^Fin k]→L[ℝ] V} (h : ContDiffAt ℝ ∞ η q) :
    ContDiffAt ℝ ∞ (_root_.extDeriv η) q :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P V).contDiff.contDiffAt.comp q
    (h.fderiv_right (m := ∞) (by simp))

/-- The one-form `⟨G/|G|, α⟩`, whose differential is the transgression part of the angular
form. -/
def angularPrimitive (G : P → E₃) (α : P → P →L[ℝ] E₃) (q : P) : P [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0 : Fin 1)
    ((innerSL ℝ (‖G q‖⁻¹ • G q)).comp (α q))

theorem contDiffAt_angularPrimitive (hG : ContDiffAt ℝ ∞ G q) (hα : ContDiffAt ℝ ∞ α q)
    (h0 : G q ≠ 0) : ContDiffAt ℝ ∞ (angularPrimitive G α) q :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := ℝ)
    (0 : Fin 1)).contDiff.contDiffAt.comp q
    (((innerSL ℝ (E := E₃)).contDiff.contDiffAt.comp q
      (((hG.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hG)).clm_comp hα)

/-- The angular form as a sum of forms. -/
theorem angularForm_eq : angularForm G α =
    (fun q => (Manifold.solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q)) +
      Manifold3.KKT.anomalyConstant • _root_.extDeriv (angularPrimitive G α) :=
  rfl

theorem contDiffAt_pullback_solidAngleForm (hG : ContDiffAt ℝ ∞ G q) (h0 : G q ≠ 0) :
    ContDiffAt ℝ ∞
      (fun q => (Manifold.solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q)) q :=
  ContDiffAt.comp (g := fun p : (E₃ [⋀^Fin 2]→L[ℝ] ℝ) × (P →L[ℝ] E₃) =>
      p.1.compContinuousLinearMap p.2) q
    Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt
    (((Manifold.contDiffAt_solidAngleForm h0).comp q hG).prodMk
      (hG.fderiv_right (m := ∞) (by simp)))

/-- The angular form is smooth where the direction is not zero. -/
theorem contDiffAt_angularForm (hG : ContDiffAt ℝ ∞ G q) (hα : ContDiffAt ℝ ∞ α q)
    (h0 : G q ≠ 0) : ContDiffAt ℝ ∞ (angularForm G α) q := by
  rw [angularForm_eq]
  exact (contDiffAt_pullback_solidAngleForm hG h0).add
    ((contDiffAt_extDeriv (contDiffAt_angularPrimitive hG hα h0)).const_smul
      Manifold3.KKT.anomalyConstant)

/-- The angular form only depends on the germs of the direction and of the connection. -/
theorem angularForm_congr (hG : G =ᶠ[𝓝 q] G') (hα : α =ᶠ[𝓝 q] α') :
    angularForm G α q = angularForm G' α' q := by
  have h : angularPrimitive G α =ᶠ[𝓝 q] angularPrimitive G' α' := by
    filter_upwards [hG, hα] with x h1 h2
    simp only [angularPrimitive, h1, h2]
  simp only [angularForm_eq, Pi.add_apply, Pi.smul_apply, hG.fderiv_eq, hG.self_of_nhds,
    h.extDeriv_eq]

/-- **Naturality of the angular form.** -/
theorem angularForm_comp {ψ : P' → P} {x : P'} (hψ : ContDiffAt ℝ ∞ ψ x)
    (hG : ContDiffAt ℝ ∞ G (ψ x)) (hα : ContDiffAt ℝ ∞ α (ψ x)) (h0 : G (ψ x) ≠ 0) :
    angularForm (G ∘ ψ) (fun y => (α (ψ y)).comp (fderiv ℝ ψ y)) x =
      (angularForm G α (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) := by
  have hp : angularPrimitive (G ∘ ψ) (fun y => (α (ψ y)).comp (fderiv ℝ ψ y)) =
      fun y => (angularPrimitive G α (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) := by
    funext y
    ext v
    rfl
  have hd : _root_.extDeriv
      (angularPrimitive (G ∘ ψ) (fun y => (α (ψ y)).comp (fderiv ℝ ψ y))) x =
      (_root_.extDeriv (angularPrimitive G α) (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) := by
    rw [hp]
    exact extDeriv_pullback
      ((contDiffAt_angularPrimitive hG hα h0).differentiableAt (by simp)) hψ two_le_infty
  simp only [angularForm_eq, Pi.add_apply, Pi.smul_apply, hd,
    fderiv_comp x (hG.differentiableAt (by simp)) (hψ.differentiableAt (by simp))]
  ext v
  rfl

/-- The angular form is odd in the direction. -/
theorem angularForm_neg : angularForm (fun y => -G y) α q = -angularForm G α q := by
  have hp : angularPrimitive (fun y => -G y) α = (-1 : ℝ) • angularPrimitive G α := by
    funext y
    ext v
    simp [angularPrimitive]
  have hs : (Manifold.solidAngleForm (-G q)).compContinuousLinearMap (-fderiv ℝ G q) =
      -(Manifold.solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q) := by
    ext v
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] :=
      ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
    have h2 : ∀ (T : P →L[ℝ] E₃), (⇑T ∘ ![a, b]) = ![T a, T b] := fun T => by
      funext i
      fin_cases i <;> rfl
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.neg_apply, h2]
    exact Manifold.SolidAngle.apply_neg (G q) (fderiv ℝ G q a) (fderiv ℝ G q b)
  simp only [angularForm_eq, Pi.add_apply, Pi.smul_apply, hp, extDeriv_smul, fderiv_fun_neg, hs]
  simp [add_comm]

/-- **The angular form is closed** where the direction is not zero. -/
theorem extDeriv_angularForm (hG : ContDiffAt ℝ ∞ G q) (hα : ContDiffAt ℝ ∞ α q) (h0 : G q ≠ 0) :
    _root_.extDeriv (angularForm G α) q = 0 := by
  rw [angularForm_eq, extDeriv_add
    ((contDiffAt_pullback_solidAngleForm hG h0).differentiableAt (by simp))
    (((contDiffAt_extDeriv (contDiffAt_angularPrimitive hG hα h0)).differentiableAt
      (by simp)).const_smul _), extDeriv_smul,
    extDeriv_extDeriv_apply (contDiffAt_angularPrimitive hG hα h0) two_le_infty,
    extDeriv_pullback (r := ∞) (Manifold.SolidAngle.differentiableAt_solidAngleForm _ h0) hG
      two_le_infty,
    Manifold.SolidAngle.extDeriv_eq_zero _ h0]
  ext v
  simp

end Calculus

section Polar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
  (x₀ : M) {q : PolarSpace}

include hτ in
/-- The direction of polar coordinates in the framing is smooth. -/
theorem contDiffAt_polarDirection (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2)) q :=
  ContDiffAt.comp (g := Manifold.framedDirection x₀ τ) (f := fun q : PolarSpace => (q.1, q.2.2)) q
    (Manifold.contDiffAt_framedDirection isOpen_univ hτ x₀ hq (mem_univ _))
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt

/-- The connection in polar coordinates is smooth. -/
theorem contDiffAt_polarConnection (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (polarConnection hτ x₀) q :=
  (ContDiffAt.comp (f := fun q : PolarSpace => q.1) q
      ((contDiffOn_frameConnectionVector hτ x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq)) contDiffAt_fst).clm_comp contDiffAt_const

/-- The direction of polar coordinates is not zero. -/
theorem polarDirection_ne_zero (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) (hu : q.2.2 ≠ 0) :
    Manifold.framedDirection x₀ τ (q.1, q.2.2) ≠ 0 := fun h =>
  hu (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hq h)

/-- The angular form of the reversed direction. -/
theorem angularForm_polar_reflect (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) (hu : q.2.2 ≠ 0)
    (a b : PolarSpace) :
    angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) (q.1, q.2.1, -q.2.2)
        ![(a.1, a.2.1, -a.2.2), (b.1, b.2.1, -b.2.2)] =
      -angularForm (fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2))
        (polarConnection hτ x₀) q ![a, b] := by
  set G : PolarSpace → E₃ := fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2)
  set N : PolarSpace →L[ℝ] PolarSpace := (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)).prod
    (((ContinuousLinearMap.fst ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃)))))
  have hG : G ∘ N = fun y => -G y := funext fun y => by
    show Manifold.framedDirection x₀ τ (y.1, -y.2.2) = _
    simp only [G, Manifold.framedDirection]
    exact (congrArg _ (map_neg _ _)).trans (map_neg _ _)
  have hα : (fun y => (polarConnection hτ x₀ (N y)).comp (fderiv ℝ N y)) =
      polarConnection hτ x₀ := funext fun y => by
    rw [N.fderiv]
    rfl
  have h := angularForm_comp (G := G) (α := polarConnection hτ x₀) (ψ := N) (x := q)
    N.contDiff.contDiffAt (contDiffAt_polarDirection hτ x₀ (q := N q) hq)
    (contDiffAt_polarConnection hτ x₀ (q := N q) hq)
    (polarDirection_ne_zero x₀ (q := N q) hq (neg_ne_zero.2 hu))
  rw [hG, hα, angularForm_neg, N.fderiv] at h
  rw [show -angularForm G (polarConnection hτ x₀) q ![a, b] =
    (-angularForm G (polarConnection hτ x₀) q) ![a, b] from rfl, h]
  show _ = angularForm G (polarConnection hτ x₀) (N q) (N ∘ ![a, b])
  congr 1
  funext i
  fin_cases i <;> rfl

end Polar

end Gauge.AxelrodSinger

end
