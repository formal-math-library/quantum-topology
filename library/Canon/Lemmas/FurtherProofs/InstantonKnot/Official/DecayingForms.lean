/-
Decaying sections as smooth forms over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathRealises

/-!
# Decaying sections and forms over the cylinder

A section which decays at both ends is a pair of a path of sections and a path of one-forms.  As a
form over the cylinder it has these as its part in the direction of the time and its part along the
slices.

## Main definition

* `FurtherProofs.InstantonKnot.Official.pairPath b`: a form over the cylinder as such a pair.

## Main results

* `FurtherProofs.InstantonKnot.Official.eq_pairPath`: decaying sections as forms.
* `FurtherProofs.InstantonKnot.Official.exists_eq_pairPath`: solutions of the linearised equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (FramePairPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The kernel of an operator which is realised. -/
theorem WeakSpaces.Realises.exists_apply_eq_zero {X E F : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Submodule ℝ X} {P : WeakSpaces U E F} {D : X → X} {L : E →L[ℝ] F} (h : P.Realises D L)
    {x : E} (hx : L x = 0) : ∃ u : U, P.incl x = P.value u ∧ D u = 0 :=
  h.exists_good x 0 (hx.trans (map_zero _).symm)

set_option maxSynthPendingDepth 3

section Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {X : Type*} [AddCommGroup X]
  [Module ℝ X] {U₀ : Submodule ℝ X}

/-- Paths of sections which are a smooth section over the cylinder. -/
theorem IsSquareSpace.exp_smul_apply_eq {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    {u : U₀} {J : F.cylinder.jets} (hJ : F.cylinder.jetValue J = (h.weakSpaces hφ).value u)
    {w : ℝ × N → V} (hw : F.cylinder.IsJet J.1 w) (t : ℝ) (x : N) :
    Real.exp (φ t) • Φ u t x = w (t, x) := by
  have h1 := (MetricBundle.coeFn_sliceEquiv_jetValue J).symm.trans
    (hJ ▸ h.coeFn_sliceEquiv_value hφ u)
  have h2 := congrFun ((Continuous.ae_eq_iff_eq volume (F.slicePath J).continuous
    (hφ.continuous.rexp.smul (h.continuous u))).1 h1) t
  rw [hw.slicePath_apply] at h2
  exact (DFunLike.congr_fun (Completion.coe_injective _ (h2.trans (Completion.coe_smul _ _).symm))
    x).symm

/-- Decaying paths of pairs as smooth forms over the cylinder. -/
theorem IsPathSpace.apply_eq_imaginaryPair {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U₀ : Submodule ℝ X} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
    [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs} {h0 : F.forms.IsSmooth 0}
    {hT : SpectralFlow.SolvableOperator (-F.hessian h0)}
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    {u : U₀} {J : F.cylinder.imaginaryForms.jets} (hJ : h.formSpaces.incl J = h.formSpaces.value u)
    {v : ℝ × N → ImaginaryForm 4} (hv : F.cylinder.imaginaryForms.IsJet J.1 v) (t : ℝ) (x : N) :
    Φ u t x = imaginaryPair (v (t, x)) := by
  have h1 : F.imaginaryPairs.cylinder.jetValue (F.toPairJets J) =
      ((h.isSquareSpace h.memLp).weakSpaces (φ := 0) contDiff_const).value u :=
    (WeakSpaces.apply_incl_congr J).symm.trans
      ((congrArg (toPairs T) hJ).trans (WeakSpaces.apply_value_congr u))
  have h2 := (h.isSquareSpace h.memLp).exp_smul_apply_eq contDiff_const h1
    (QuaternionBundle.isJet_toPairJets hv) t x
  rwa [Pi.zero_apply, Real.exp_zero, one_smul] at h2

end Square

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- A form over the cylinder as a path of pairs of a section and a one-form. -/
def pairPath {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (P : BifoldBundle A) (b : ℝ × M → FormSpace) :
    FramePairPath A := fun t =>
  (ofSection (I := I) g ho hA P fun x => b (t, x) 0, ofForm (I := I) g ho hA P (timeSlice b t))

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- Decaying sections as smooth paths of pairs. -/
private theorem decayingPath_apply_eq {u : decayingSections P}
    {J : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets}
    (hJ : (decayingSpaces g ho hA hB).incl J = (decayingSpaces g ho hA hB).value u)
    {v : ℝ × M → ImaginaryForm 4}
    (hv : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet J.1 v) (t : ℝ)
    (x : M) : decayingPath g ho hA hB u t x = imaginaryPair (v (t, x)) := by
  have h0 : (quaternionBundle (I := I) g ho hA hB).IsConnection 0 :=
    ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hJ' : (isPathSpace_cylinderSections g ho hA hB (isDirac_neg hd)).formSpaces.incl J =
    (isPathSpace_cylinderSections g ho hA hB (isDirac_neg hd)).formSpaces.value u := hJ
  exact IsPathSpace.apply_eq_imaginaryPair (F := quaternionBundle (I := I) g ho hA hB)
    (isPathSpace_cylinderSections g ho hA hB (isDirac_neg hd)) (u := u) (J := J) hJ' (v := v) hv t x

/-- **Decaying sections** are forms over the cylinder. -/
theorem eq_pairPath {u : decayingSections P}
    {J : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets}
    (hJ : (decayingSpaces g ho hA hB).incl J = (decayingSpaces g ho hA hB).value u)
    {v : ℝ × M → ImaginaryForm 4}
    (hv : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet J.1 v) :
    u.1 = pairPath (I := I) g ho hA P fun p => InstantonKnot.toForm (v p) := by
  funext t
  have h (x : M) : decayingPath g ho hA hB u t x = imaginaryPair (v (t, x)) :=
    decayingPath_apply_eq g ho hA hB hJ hv t x
  have h1 : ((pairEquiv g ho hA hB).symm (decayingPath g ho hA hB u t)).1 =
    (ofSection (I := I) g ho hA P fun x => (decayingPath g ho hA hB u t x).1.fst,
      ofForm (I := I) g ho hA P fun x => (decayingPath g ho hA hB u t x).1.snd) := rfl
  simp only [h] at h1
  exact (symm_decayingPath g ho hA hB u t).symm.trans h1

/-- **Solutions of the linearised equation** are decaying sections. -/
theorem exists_eq_pairPath {D : FramePairPath A → FramePairPath A}
    {L : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume}
    (h : (decayingSpaces g ho hA hB).Realises D L)
    {J : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets} (hJ : L J = 0)
    {v : ℝ × M → ImaginaryForm 4}
    (hv : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsJet J.1 v) :
    ∃ u : decayingSections P, (decayingSpaces g ho hA hB).incl J =
      (decayingSpaces g ho hA hB).value u ∧
        u.1 = pairPath (I := I) g ho hA P (fun p => InstantonKnot.toForm (v p)) ∧ D u = 0 := by
  exact (h.exists_apply_eq_zero hJ).imp fun u hu => ⟨hu.1, eq_pairPath g ho hA hB hu.1 hv, hu.2⟩

end Official

end FurtherProofs.InstantonKnot
