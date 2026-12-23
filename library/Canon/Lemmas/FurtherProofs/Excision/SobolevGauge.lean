/-
Weak gauge transformations over a bifold are gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WeakGaugeCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.CarriedWeakGauge

/-!
# Gauge transformations from continuous connections to smooth ones

A bifold is an orbifold.  Let a weak gauge transformation over this orbifold carry a connection to a
smooth one.  If the first connection is a limit of smooth ones, uniformly on the compact parts of the
charts, then the gauge transformation is one of the bifold bundle: it is of class `C¹` in the charts
and has determinant one.  This also holds over bifolds of dimension four with cylindrical ends.

## Main definition

* `FarTopology.Excision.IsGaugeTransformation`: gauge transformations of determinant one.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isGaugeTransformation`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isGaugeTransformation`
-/

open scoped ContDiff Quaternion
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (conjTurn exists_lifts)
open GaugeAnalysis.BifoldConnection (contDiff_star)
open InstantonWeb.FlatModel (spin_re)
open FurtherProofs.InstantonKnot (fderiv_conjTurn)
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_of_lifts
  skewOf_spinValue)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}

/-- A gauge transformation of determinant one and of class `C¹` of the bundle `P`: a section of the
bundle with fibre `SU(2)` which belongs to `P`.  It is given by unit quaternions in the frames of
the charts, which the changes of frames carry to each other. -/
structure FarTopology.Excision.IsGaugeTransformation {n : ℕ} {A : BifoldAtlas n I W R}
    (P : BifoldBundle A) (q : A.Index → Coord n → ℍ[ℝ]) : Prop where
  contDiffOn (i : A.Index) : ContDiffOn ℝ 1 (q i) (A.domain i)
  norm_eq {i : A.Index} {x : Coord n} : x ∈ A.domain i → ‖q i x‖ = 1
  turn_eq {i j : A.Index} {x y : Coord n} : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → quaternionTurn (P.transition i j x y) (q i x) = q j y

open FarTopology.Excision (IsGaugeTransformation)

namespace FurtherProofs.Orbifold.Official

attribute [local instance] starModule_quaternion_real

private theorem quaternionTurn_star {h : End3} (hh : IsRotation h) (q : ℍ[ℝ]) :
    quaternionTurn h (star q) = star (quaternionTurn h q) := by
  obtain ⟨u, hu⟩ := exists_lifts hh
  rw [quaternionTurn_of_lifts hh hu, quaternionTurn_of_lifts hh hu, star_mul, star_mul, star_star,
    mul_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ W]
  [BoundarylessManifold I W] [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]

/-- **Weak gauge transformations from a continuous connection to a smooth one** are given by gauge
transformations of determinant one and of class `C¹`. -/
theorem exists_isGaugeTransformation {n : ℕ} {A : BifoldAtlas n I W R} (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
    {B C D : FrameOneForm A} (hD : P.IsConnection D) (hC : P.IsConnection C)
    {ψ : ℕ → FrameOneForm A} (hψ : ∀ k, P.IsConnection (ψ k))
    (hB : ∀ i, ∀ K ⊆ A.domain i, IsCompact K → TendstoUniformlyOn (fun k => ψ k i) (B i) atTop K)
    {u : Bifold A → ℍ[ℝ]} (hu : (quaternionBundle g ho hA hD).IsWeakGauge (toForm g hA (B - D))
      (toForm g hA (C - D)) u) :
    ∃ q, IsGaugeTransformation P q ∧ Carries (fun i x => conjTurn (q i x)) B C := by
  choose v hv hvu hvd using exists_contDiffOn_of_isWeakGauge g ho hA hD hC hψ hB hu
  have hs : ContDiff ℝ 1 (star : ℍ[ℝ] → ℍ[ℝ]) := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff
  refine ⟨fun i x => star (v i x), ⟨fun i => hs.comp_contDiffOn (hv i), fun {i x} hx => ?_,
    fun {i j x y} hx hy e => ?_⟩, fun i x hx μ => ?_⟩
  · have h1 : (fun x => ‖v i x‖) =ᵐ[volume.restrict (A.domain i)] fun _ => 1 :=
      (hvu i).mono fun x hx => (congrArg norm hx).trans
        ((LinearIsometryEquiv.norm_map _ _).trans (hu.norm_eq_one _))
    rw [norm_star]
    exact Measure.eqOn_open_of_ae_eq h1 (A.isOpen_domain i) (hv i).continuousOn.norm
      continuousOn_const hx
  · rw [quaternionTurn_star (P.isRotation i j x y hx hy e),
      turn_eq_of_ae_eq (fun i => (hv i).continuousOn) hvu hx hy e]
  · have hd : DifferentiableAt ℝ (v i) x := ((hv i).contDiffAt
      ((A.isOpen_domain i).mem_nhds hx)).differentiableAt one_ne_zero
    have hBx : star (B i x μ) = -B i x μ := by
      have h1 := ((continuous_apply μ).tendsto _).comp ((hB i {x} (singleton_subset_iff.2 hx)
        isCompact_singleton).tendsto_at rfl)
      refine tendsto_nhds_unique ((contDiff_star.continuous.tendsto _).comp h1)
        (h1.neg.congr fun k => ((hψ k).2.2.1 i x μ).symm)
    have h1 : fderiv ℝ (fun r => star (v i r)) x (EuclideanSpace.single μ 1) =
        star (v i x) * spinValue (B i x μ) - spinValue (C i x μ) * star (v i x) := by
      refine (congrArg (fun T : Coord n →L[ℝ] ℍ[ℝ] => T _) hd.hasFDerivAt.star.fderiv).trans ?_
      change star (pderiv μ (v i) x) = _
      rw [hvd i x hx, star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (spin_re _),
        Quaternion.star_eq_neg.2 (spin_re _)]
      noncomm_ring
    have h2 := fderiv_conjTurn hd.star (spin_re _) (spin_re _) h1
    rw [skewOf_spinValue hBx, skewOf_spinValue (hC.2.2.1 i x μ)] at h2
    beta_reduce
    rw [pderiv, h2, sub_sub_cancel]

/-- Weak gauge transformations over a bifold with cylindrical ends. -/
theorem BifoldEnds.Model.exists_isGaugeTransformation {A : BifoldAtlas 4 I W R} {κ : Type*}
    {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
    {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
    {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) {B C : FrameOneForm A}
    (hC : P.IsConnection C) {ψ : ℕ → FrameOneForm A} (hψ : ∀ k, P.IsConnection (ψ k))
    (hB : ∀ i, ∀ K ⊆ A.domain i, IsCompact K → TendstoUniformlyOn (fun k => ψ k i) (B i) atTop K)
    {u : Bifold A → ℍ[ℝ]}
    (hu : m.bundle.IsWeakGauge (m.read (B - m.form)) (m.read (C - m.form)) u) :
    ∃ q, IsGaugeTransformation P q ∧ Carries (fun i x => conjTurn (q i x)) B C :=
  Official.exists_isGaugeTransformation g ho hA m.isConnection hC hψ hB
    (m.isBundleMap.of_isWeakGauge m.isIsometry hu)

end FurtherProofs.Orbifold.Official
