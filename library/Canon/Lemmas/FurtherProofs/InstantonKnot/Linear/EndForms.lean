/-
One-forms on a cylinder as one-forms on an end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices

/-!
# The linearised equation on an end

One-forms with compact support on the cylinder over the slice of an end are one-forms on the
four-manifold.  Where the perturbation is the term of the slices, the linearised equation on the end
is that on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isSmooth_indicator`: sections with
  compact support are extended by zero.
* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_comp`: the linearised equation on
  identified parts of two manifolds, without perturbations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.deformation_add_deriv_map`: the linearised
  equation on an end.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One-forms with imaginary values, extended by zero. -/
theorem re_indicator_eq_zero {X : Type*} {s : Set X} {f : X → FormSpace}
    (hf : ∀ x i, (f x i).re = 0) (x : X) (i : Fin 4) : (s.indicator f x i).re = 0 := by
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, hf]
  · rw [indicator_of_notMem hx]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- **Sections with compact support in the source of an identification are extended by zero.** -/
theorem MetricBundle.IsIdentification.isSmooth_indicator [T2Space M] {N V : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {T : MetricFrame I M n}
    {T' : MetricFrame J N n} {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph N M} (h : F'.IsIdentification F j) {w : N → V} (hw : F'.IsSmooth w)
    {K : Set N} (hK : IsCompact K) (hKj : K ⊆ j.source) (h0 : ∀ x ∉ K, w x = 0) :
    F.IsSmooth (j.target.indicator (w ∘ j.symm)) ∧
      ∀ y ∉ j '' K, j.target.indicator (w ∘ j.symm) y = 0 := by
  have h1 : ∀ y ∉ j '' K, j.target.indicator (w ∘ j.symm) y = 0 := fun y hy =>
    indicator_apply_eq_zero.2 fun hy' => h0 _ fun h => hy ⟨_, h, j.right_inv hy'⟩
  have h2 : IsClosed (j '' K) := (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
  refine ⟨isSmooth_iff.2 fun y => ?_, h1⟩
  by_cases hy : y ∈ j.target
  · refine ((h.symm.isSmoothAt_comp_iff hy).2 (hw.isSmoothAt _)).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
  · refine (isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
    filter_upwards [h2.isOpen_compl.mem_nhds fun h =>
      hy (image_subset_iff.2 (fun x hx => j.map_source (hKj hx)) h)] with z hz using h1 z hz

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- **The linearised self-duality equation on identified parts** of two manifolds. -/
theorem QuaternionBundle.deformation_comp {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {T' : MetricFrame J N 4} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph N M} (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    {x : N} (hx : x ∈ j.source) {A a : M → FormSpace} {A' a' : N → FormSpace}
    (ha : F.forms.IsDiffAt a (j x)) (hA : A' x = A (j x)) (haa' : a' =ᶠ[𝓝 x] a ∘ j) :
    F.deformation A a (j x) = F'.deformation A' a' x := by
  have h1 (i : Fin 4) : F.forms.deriv i a (j x) = F'.forms.deriv i a' x :=
    (h.forms.deriv_comp hx ha i).symm.trans (MetricBundle.deriv_congr_of_eventuallyEq haa' i).symm
  have h2 : a' x = a (j x) := haa'.self_of_nhds
  simp only [deformation_eq, h1, hA, h2]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {k : κ} {P : Perturbation F} {R : ℝ} {A a : M → FormSpace} {A' a' : ℝ × (N k).Slice → FormSpace}
  {p : ℝ × (N k).Slice}

/-- **The linearised equation at a point of an end** is that on the cylinder. -/
theorem QuaternionBundle.Ends.deformation_add_deriv_map
    (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (hp : R < ε k * p.1)
    (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) ((W.endAt k).map p) ≠ ⊤)
    (hAA' : ∀ y, A' (p.1, y) = A ((W.endAt k).map (p.1, y)))
    (haa' : ∀ y, a' (p.1, y) = a ((W.endAt k).map (p.1, y)))
    (hpa : a' =ᶠ[𝓝 p] a ∘ (W.endAt k).map) :
    F.deformation A a ((W.endAt k).map p) + P.deriv A a ((W.endAt k).map p) =
      (N k).bundle.cylinder.deformation A' a' p + (N k).perturbation.deriv A' a' p := by
  have h1 {b : M → FormSpace} {b' : ℝ × (N k).Slice → FormSpace}
      (hb : ∀ y, b' (p.1, y) = b ((W.endAt k).map (p.1, y))) :
      (W.toEnd k).slice b p.1 = timeSlice b' p.1 :=
    funext fun y => PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (hb y).symm
  refine congrArg₂ (· + ·) (deformation_comp (W.endAt k).isIdentification
    (((W.endAt k).mem_source_map p).2 (hR.trans_lt hp)) (ha.1.isDiffAt _) (hAA' p.2) hpa)
      ((hP.deriv_eq hR hA ha hp hx).trans ?_)
  rw [h1 hAA', h1 haa']
  exact (one_smul ℝ _).symm

end FurtherProofs.InstantonKnot
