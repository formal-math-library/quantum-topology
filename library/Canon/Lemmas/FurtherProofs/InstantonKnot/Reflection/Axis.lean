/-
Automorphisms of quaternion algebras which keep a unit vector of a complex line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Turns about a vector of a line

In the bundle of quaternion algebras of a complex line a unit vector of the line is the axis of
turns which move the imaginary unit.  So a map of the manifold has a lift wherever a coordinate of
the line gives such vectors.

## Main definitions

* `FurtherProofs.InstantonKnot.axisTurn`: the turns in the model.
* `FurtherProofs.InstantonKnot.axisMap`: the maps of the fibres.

## Main result

* `FurtherProofs.InstantonKnot.contMDiffAt_axisMap`: they are smooth.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The automorphism of the quaternions which keeps `j` and turns `i` by the phase `c`. -/
def axisTurn (c : Circle) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun p := ofPair ⟨p.re, (c : ℂ).re * p.imI + (c : ℂ).im * p.imK⟩
    ⟨p.imJ, (c : ℂ).re * p.imK - (c : ℂ).im * p.imI⟩
  invFun p := ofPair ⟨p.re, (c : ℂ).re * p.imI - (c : ℂ).im * p.imK⟩
    ⟨p.imJ, (c : ℂ).re * p.imK + (c : ℂ).im * p.imI⟩
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    have h := normSq_circle c
    ext <;> simp
    · linear_combination p.imI * h
    · linear_combination p.imK * h
  right_inv p := by
    have h := normSq_circle c
    ext <;> simp
    · linear_combination p.imI * h
    · linear_combination p.imK * h
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, re_ofPair, imI_ofPair,
      imJ_ofPair, imK_ofPair]
    linear_combination (p.imI ^ 2 + p.imK ^ 2) * normSq_circle c

theorem axisTurn_apply (c : Circle) (p : ℍ[ℝ]) : axisTurn c p =
    ofPair ⟨p.re, (c : ℂ).re * p.imI + (c : ℂ).im * p.imK⟩
      ⟨p.imJ, (c : ℂ).re * p.imK - (c : ℂ).im * p.imI⟩ := rfl

theorem axisTurn_mul (c : Circle) (p q : ℍ[ℝ]) :
    axisTurn c (p * q) = axisTurn c p * axisTurn c q := by
  ext <;> simp [axisTurn_apply]
  · linear_combination (p.imI * q.imI + p.imK * q.imK) * normSq_circle c
  · ring
  · linear_combination (p.imI * q.imK - p.imK * q.imI) * normSq_circle c
  · ring

theorem axisTurn_one (p : ℍ[ℝ]) : axisTurn 1 p = p := by
  ext <;> simp [axisTurn_apply]

/-- The half turn about `j` reverses the other turns. -/
theorem axisTurn_lineTurn {c : Circle} (hc : (c : ℂ) = -1) (d : Circle) (p : ℍ[ℝ]) :
    axisTurn c (lineTurn d p) = lineTurn d⁻¹ (axisTurn c p) := by
  ext <;> simp [axisTurn_apply, lineTurn_apply, hc]
  ring

section AxisMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- The coordinates of the fibre over `x` for the unit vector of the line whose coordinate `a` is
positive. -/
def lineCoordinate (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : M → Fin m → ℂ) (a : Fin m) (x : M) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (lineTurn (direction (s x a))⁻¹).trans (U x)

/-- The map of the fibres over `x` and `y` which keeps these unit vectors and turns the imaginary
unit by the phase `c`. -/
def axisMap (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : M → Fin m → ℂ) (a : Fin m) (c : Circle) (x y : M) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (lineCoordinate U s a x).symm.trans ((axisTurn c).trans (lineCoordinate U s a y))

variable {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : M → Fin m → ℂ} {a : Fin m} {c : Circle} {x y : M}

omit [TopologicalSpace M] in
theorem axisMap_lineCoordinate (p : ℍ[ℝ]) : axisMap U s a c x y (lineCoordinate U s a x p) =
    lineCoordinate U s a y (axisTurn c p) := by
  simp [axisMap]

omit [TopologicalSpace M] in
theorem axisMap_mul (hU : ∀ x p q, U x (p * q) = U x p * U x q) (p q : ℍ[ℝ]) :
    axisMap U s a c x y (p * q) = axisMap U s a c x y p * axisMap U s a c x y q := by
  have h (x : M) (p q : ℍ[ℝ]) : lineCoordinate U s a x (p * q) =
      lineCoordinate U s a x p * lineCoordinate U s a x q := by
    simp only [lineCoordinate, LinearIsometryEquiv.trans_apply, lineTurn_mul, hU]
  obtain ⟨p, rfl⟩ := (lineCoordinate U s a x).surjective p
  obtain ⟨q, rfl⟩ := (lineCoordinate U s a x).surjective q
  simp only [← h, axisMap_lineCoordinate, axisTurn_mul]

variable [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
include hU hi

/-- The coordinates are smooth where the coordinate `a` of the line is not zero. -/
theorem contMDiffAt_lineCoordinate (hf : F.IsSmooth fun x => U x (ofPair 0 (conj (s x a))))
    (ha : s x a ≠ 0) {k : T.Index} (hk : x ∈ T.source k) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun y => (((lineCoordinate U s a y).trans (F.turn k y)).toContinuousLinearEquiv :
        ℍ[ℝ] →L[ℝ] ℍ[ℝ])) x := by
  refine contMDiffAt_clm_of_apply fun p => ?_
  have h := isSmoothAt_lineFrame hU hi (isSmoothAt_coordinate hf ha)
  refine (MetricBundle.isSmoothAt_iff hk).1 ((((h 0).smul (contMDiffAt_const (c := p.re))).add
    (((h 1).smul (contMDiffAt_const (c := p.imI))).add
      (((h 2).smul (contMDiffAt_const (c := p.imJ))).add
        ((h 3).smul (contMDiffAt_const (c := p.imK)))))).congr_of_eventuallyEq
          (.of_forall fun y => ?_))
  show U y (lineTurn _ p) = p.re • lineFrame U _ 0 y + (p.imI • lineFrame U _ 1 y +
    (p.imJ • lineFrame U _ 2 y + p.imK • lineFrame U _ 3 y))
  simp only [lineFrame, ← map_smul, ← map_add]
  refine congrArg (U y) ?_
  ext <;> simp [lineTurn_apply] <;> ring

/-- The maps of the fibres are smooth in the points and the phase. -/
theorem contMDiffAt_axisMap (hf : ∀ a, F.IsSmooth fun x => U x (ofPair 0 (conj (s x a))))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f g : N → M} {c : N → Circle} {q : N} (hfq : ContMDiffAt J I ∞ f q)
    (hgq : ContMDiffAt J I ∞ g q) (hc : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun q => (c q : ℂ)) q)
    (ha : s (f q) a ≠ 0) (ha' : s (g q) a ≠ 0) {k l : T.Index} (hk : g q ∈ T.source k)
    (hl : f q ∈ T.source l) : ContMDiffAt J 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun q => (((F.turn l (f q)).symm.trans ((axisMap U s a (c q) (f q) (g q)).trans
        (F.turn k (g q)))).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) q := by
  have h1 : ContMDiffAt J 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun q => ((axisTurn (c q)).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) q := by
    refine contMDiffAt_clm_of_apply fun p => ?_
    have h3 : (fun q => axisTurn (c q) p) = fun q =>
        (c q : ℂ).re • ofPair ⟨0, p.imI⟩ ⟨0, p.imK⟩ + (c q : ℂ).im • ofPair ⟨0, p.imK⟩ ⟨0, -p.imI⟩ +
          ofPair ⟨p.re, 0⟩ ⟨p.imJ, 0⟩ := by
      funext q
      ext <;> simp [axisTurn_apply]
      ring
    show ContMDiffAt J 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q => axisTurn (c q) p) q
    rw [h3]
    exact ((ContMDiffAt.smul (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp _ hc)
      contMDiffAt_const).add (ContMDiffAt.smul (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp _
        hc) contMDiffAt_const)).add contMDiffAt_const
  have h2 := (contMDiffAt_lineCoordinate hU hi (hf a) ha' hk).comp q hgq
  have h3 := (contMDiffAt_lineCoordinate hU hi (hf a) ha hl).comp q hfq
  have h4 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (((lineCoordinate U s a (f q)).trans (F.turn l (f q))).toContinuousLinearEquiv :
        ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := contDiffAt_map_inverse _
  refine (h2.clm_comp (h1.clm_comp (h4.comp_contMDiffAt (f := fun q =>
    (((lineCoordinate U s a (f q)).trans (F.turn l (f q))).toContinuousLinearEquiv :
      ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h3))).congr_of_eventuallyEq (.of_forall fun q => ?_)
  refine ContinuousLinearMap.ext fun p => ?_
  show _ = F.turn k (g q) (lineCoordinate U s a (g q) (axisTurn (c q)
    (ContinuousLinearMap.inverse _ p)))
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

end AxisMap

end FurtherProofs.InstantonKnot
