/-
Connections over a cylinder, pulled back to the graphs of functions on the slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family

/-!
# Connections over graphs

The graph of a function on an orbifold is a slice of the cylinder over it, and a connection over the
cylinder is pulled back to the graph.  If the graph moves, then the connection changes by the
curvature in the direction of the time, up to a gauge direction.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.graphForm`: the one-form over the graph.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_graphForm`: smooth families of graphs.
* `FurtherProofs.Orbifold.SliceTerm.hasDerivAt_graphForm`: the values of a slice term when the
  graph moves.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → N → ℝ}

section Forms

variable {n : ℕ} {T : MetricFrame I N n}

/-- The pull-back of the one-form `A` on the cylinder to the graph of the function `f`. -/
def MetricFrame.graphForm (T : MetricFrame I N n) (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ])
    (f : N → ℝ) (y : N) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  timeSlice A (f y) y + T.tensorDeriv ℍ[ℝ] f y (A (f y, y) 0)

theorem MetricFrame.graphForm_apply (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (f : N → ℝ)
    (y : N) (i : Fin n) :
    T.graphForm A f y i = A (f y, y) i.succ + T.frameDeriv i f y • A (f y, y) 0 := by
  rw [graphForm, PiLp.add_apply, T.tensorDeriv_apply]
  rfl

/-- The graph of a constant function is a slice. -/
theorem MetricFrame.graphForm_const (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (t : ℝ) :
    T.graphForm A (fun _ => t) = timeSlice A t := by
  funext y
  refine PiLp.ext fun i => ?_
  rw [T.graphForm_apply, T.frameDeriv_fun_const, zero_smul, add_zero]
  rfl

/-- **Sections over graphs.** -/
theorem MetricBundle.IsSmooth.isSmoothFamily_graph {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {σ : ℝ × N → V} (hσ : F.cylinder.IsSmooth σ)
    (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ fun z : P × Cover I N => f z.1 (proj z.2)) :
    F.IsSmoothFamily univ fun p y => σ (f p y, y) :=
  fun k => (hσ k).comp (hf.prodMk contMDiff_snd).contMDiffOn fun _ hz => hz.2

variable [I.Boundaryless] {F : QuaternionBundle T}
  {A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}

/-- **Smooth families of graphs.** -/
theorem QuaternionBundle.isSmoothFamily_graphForm (hA : F.cylinder.forms.IsSmooth A)
    (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ fun z : P × Cover I N => f z.1 (proj z.2)) :
    F.forms.IsSmoothFamily univ fun p => T.graphForm A (f p) := by
  obtain ⟨h0, h1⟩ := MetricBundle.isSmooth_forms_cylinder_iff.1 hA
  have h2 : (MetricBundle.trivial T ℝ).IsSmoothFamily univ f := fun k => hf.contMDiffOn
  have h3 := h0.isSmoothFamily_graph hf
  have h4 := (F.isParallelPairing_smul.isSmoothFamily h2 h3).gradient isOpen_univ
  have h5 := F.forms.isParallelPairing_smul.isSmoothFamily h2 (h3.gradient isOpen_univ)
  refine ((h1.isSmoothFamily_graph hf).add (h4.sub h5)).congr fun p _ y => congrArg (_ + ·) ?_
  have h6 : IsSmoothFunction I (f p) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  refine eq_sub_of_add_eq' ?_
  exact (MetricBundle.gradient_smul (h6.isDiffFunctionAt y)
    ((h3.isSmooth (mem_univ p)).isDiffAt y)).symm

/-- The pull-back of a connection is a connection. -/
theorem QuaternionBundle.IsConnection.graphForm (hA : F.cylinder.IsConnection A) {f : N → ℝ}
    (hf : IsSmoothFunction I f) : F.IsConnection (T.graphForm A f) := by
  refine ⟨(isSmoothFamily_graphForm (P := ℝ) (f := fun _ => f) hA.1
    (hf.comp contMDiff_snd)).isSmooth (mem_univ 0), fun y i => ?_⟩
  rw [T.graphForm_apply]
  exact InstantonKnot.imaginary.add_mem (hA.2 _ _) (InstantonKnot.imaginary.smul_mem _ (hA.2 _ _))

/-- **Moving graphs.**  The pull-back changes by the curvature, up to a gauge direction. -/
theorem QuaternionBundle.IsConnection.hasDerivAt_graphForm (hA : F.cylinder.IsConnection A)
    {η : N → ℝ} (hη : IsSmoothFunction I η) (t : ℝ) (y : N) :
    HasDerivAt (fun s : ℝ => T.graphForm A (fun z => t + s * η z) y)
      (η y • (WithLp.toLp 2 fun i => F.cylinder.curvature A 0 i.succ (t, y)) +
        F.covForm (timeSlice A t) (fun z => η z • A (t, z) 0) y) 0 := by
  have h1 := hA.isConnectionPath_timeSlice.isSmooth.isDiffAt (t, y)
  have h2 := MetricBundle.hasDerivAt_cylinder h1
  have h3 := hA.isSmooth_apply_zero.isDiffAt (t, y)
  have h4 := MetricBundle.hasDerivAt_cylinder h3
  have h5 : HasDerivAt (fun s : ℝ => t + s * η y) (η y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η y)).const_add t
  have h6 (s : ℝ) (i : Fin n) : T.frameDeriv i (fun z => t + s * η z) y = s * T.frameDeriv i η y :=
    (T.frameDeriv_comp_real i (p := fun u => t + s * u) (by fun_prop)
      (hη.isDiffFunctionAt y)).trans (congrArg (· * _) (by simp))
  have h7 (s : ℝ) (p : ℍ[ℝ]) :
      T.tensorDeriv ℍ[ℝ] (fun z => t + s * η z) y p = s • T.tensorDeriv ℍ[ℝ] η y p :=
    PiLp.ext fun i => by
      rw [PiLp.smul_apply, T.tensorDeriv_apply, T.tensorDeriv_apply, h6, mul_smul]
  have h0 : t = t + 0 * η y := by simp
  have h8 := HasDerivAt.scomp (0 : ℝ) (h0 ▸ h2) h5
  have h9 := HasDerivAt.scomp (0 : ℝ) (h0 ▸ h4) h5
  have h10 := h8.add ((hasDerivAt_id (0 : ℝ)).smul
    ((T.tensorDeriv ℍ[ℝ] η y).hasFDerivAt.comp_hasDerivAt 0 h9))
  refine (h10.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · exact congrArg (_ + ·) (h7 s _)
  · refine PiLp.ext fun i => ?_
    have h11 : F.deriv i (fun z => η z • A (t, z) 0) y =
        T.frameDeriv i η y • A (t, y) 0 + η y • F.deriv i (fun z => A (t, z) 0) y :=
      MetricBundle.deriv_smul (hη.isDiffFunctionAt y) ((hA.isSmooth_apply_zero.slice t).isDiffAt y)
    simp only [PiLp.add_apply, PiLp.smul_apply, QuaternionBundle.covForm_apply, h11,
      hA.curvature_cylinder_zero_eq, h2.deriv, PiLp.sub_apply, id_eq, zero_smul, zero_add, one_smul,
      Function.comp_apply, zero_mul, add_zero, T.tensorDeriv_apply, Ring.lie_def, mul_smul_comm,
      smul_mul_assoc]
    module

end Forms

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The values of a slice term when the graph moves.** -/
theorem SliceTerm.hasDerivAt_graphForm (S : SliceTerm F) (hA : F.cylinder.IsConnection A)
    {η : N → ℝ} (hη : IsSmoothFunction I η) (t : ℝ) (y : N) :
    HasDerivAt (fun s : ℝ => S.toFun (T.graphForm A fun z => t + s * η z) y)
      (S.deriv (timeSlice A t)
          (fun z => η z • WithLp.toLp 2 fun i => F.cylinder.curvature A 0 i.succ (t, z)) y +
        WithLp.toLp 2 fun i => ⁅S.toFun (timeSlice A t) y i, η y • A (t, y) 0⁆) 0 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      fun z : ℝ × Cover I N => t + z.1 * η (proj z.2) :=
    contMDiff_const.add (contMDiff_fst.mul (hη.comp contMDiff_snd))
  have h1' (s : ℝ) : IsSmoothFunction I fun z => t + s * η z :=
    h1.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 := QuaternionBundle.isSmoothFamily_graphForm (F := F) (f := fun s z => t + s * η z)
    hA.1 h1
  have h2 : F.IsConnectionPath fun s : ℝ => T.graphForm A fun z => t + s * η z := by
    refine ⟨fun k => ?_, fun s => (hA.graphForm (h1' s)).2⟩
    exact (h0 k).mono fun _ hp => ⟨trivial, hp⟩
  have h3 := S.hasDerivAt 0 y h2
  have h4 : (T.graphForm A fun z => t + (0 : ℝ) * η z) = timeSlice A t := by
    simpa only [zero_mul, add_zero] using T.graphForm_const A t
  have h5 := hA.isConnectionPath_timeSlice.isConnection t
  have h6 : F.IsConnection fun z => η z • WithLp.toLp 2 fun i : Fin 3 =>
      F.cylinder.curvature A 0 i.succ (t, z) :=
    ⟨(hA.isSmooth_curvature_cylinder_zero.slice t).smul hη, fun z i =>
      InstantonKnot.imaginary.smul_mem _
        (QuaternionBundle.re_curvature hA.2 (hA.1.isDiffAt _) 0 i.succ)⟩
  have h7 : F.IsSmooth fun z => η z • A (t, z) 0 := (hA.isSmooth_apply_zero.slice t).smul hη
  have h8 (z : N) : (η z • A (t, z) 0).re = 0 := InstantonKnot.imaginary.smul_mem _ (hA.2 _ _)
  have h9 := h5.covForm h7 h8
  rw [h4, funext fun z => (hA.hasDerivAt_graphForm hη t z).deriv] at h3
  refine h3.congr_deriv ((congrFun (S.deriv_add h5 h6 h9) y).trans ?_)
  exact congrArg (S.deriv _ _ y + ·) (PiLp.ext fun i => S.deriv_covForm h5 h7 h8 y i)

end FurtherProofs.Orbifold
