/-
Perturbations whose averages are taken in one component.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection

/-!
# Perturbations with averages in one component

A perturbation of the Chern-Simons function comes with averages along loops.  Over a closed and open
set in which no averages are taken its gradient vanishes: in the direction of the gradient over this
set the function would grow with constant speed, but it is bounded.  So a perturbation is local if
for each closed and open set the averages are taken in it or off it.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.toFun_congr_of_dependsOn`: the gradient depends on the
  connection where the averages are taken.
* `FurtherProofs.Orbifold.SliceTerm.eqOn_zero_of_dependsOn`: it vanishes over the other parts.
* `FurtherProofs.Orbifold.SliceTerm.isLocal_of_dependsOn`: local perturbations.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

section Indicator

variable {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- Smooth sections may be set to zero off a closed and open set. -/
theorem MetricBundle.IsSmooth.indicator {f : X → V} (hf : F.IsSmooth f) {C : Set X}
    (hC : IsClopen C) : F.IsSmooth (C.indicator f) := isSmooth_iff.2 fun x => by
  by_cases hx : x ∈ C
  · exact (hf.isSmoothAt x).congr_of_eventuallyEq <| by
      filter_upwards [hC.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy f
  · exact (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq <| by
      filter_upwards [hC.compl.isOpen.mem_nhds hx] with y hy using indicator_of_notMem hy f

end Indicator

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {S : SliceTerm F}

namespace SliceTerm

variable {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {C : Set X}

omit [I.Boundaryless] in
/-- The gradients agree if the connections do where the averages are taken. -/
theorem toFun_congr_of_dependsOn (h : DependsOn S.majorant.toFun C) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAB : EqOn A B C) : S.toFun A = S.toFun B := funext fun x => by
  have h1 := S.enorm_mul_sub_le x hB hA (f := fun _ => 1) (one_mem F.gaugeGroup).1
  have h2 : S.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i : Fin 3 =>
      F.deriv i (fun _ => 1) y + B y i * 1 - 1 * A y i‖ₑ) x = 0 := by
    have h3 : S.majorant.toFun (fun _ => 0) x = 0 := by
      simpa using congrFun (S.majorant.smul 0 (f := fun _ => 0) measurable_const) x
    refine (congrFun (h fun y hy => ?_) x).trans h3
    rw [enorm_eq_zero]
    refine PiLp.ext fun i => ?_
    show F.deriv i (fun _ => 1) y + B y i * 1 - 1 * A y i = 0
    rw [QuaternionBundle.deriv_one, hAB hy]
    simp
  rw [h2, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  refine PiLp.ext fun i => sub_eq_zero.1 ?_
  have h4 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1
  simpa using h4

/-- **Where no averages are taken** the gradient vanishes. -/
theorem eqOn_zero_of_dependsOn [CompactSpace X] (hC : IsClopen C)
    (h : DependsOn S.majorant.toFun Cᶜ) (hA : F.IsConnection A) : EqOn (S.toFun A) 0 C := by
  -- the gradient over the set
  set b := C.indicator (S.toFun A)
  have hb : F.IsConnection b := ⟨(S.isConnection hA).1.indicator hC, fun x i => by
    by_cases hx : x ∈ C
    · rw [show b x = S.toFun A x from indicator_of_mem hx _]
      exact (S.isConnection hA).2 x i
    · rw [show b x = 0 from indicator_of_notMem hx _]
      rfl⟩
  -- in its direction the function grows with constant speed
  have h1 (s : ℝ) :
      HasDerivAt (fun s : ℝ => S.function (A + s • b)) (∫ x, ‖b x‖ ^ 2 ∂T.volume) s := by
    refine (S.hasDerivAt_function s (hA.line hb)).congr_deriv
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    have h2 : S.toFun (A + s • b) = S.toFun A :=
      toFun_congr_of_dependsOn h ((hA.line hb).isConnection s) hA fun y hy => by
        rw [Pi.add_apply, Pi.smul_apply, show b y = 0 from indicator_of_notMem hy _, smul_zero,
          add_zero]
    have h3 : _root_.deriv (fun s : ℝ => (A + s • b) x) s = b x := by
      simpa using (((hasDerivAt_id s).smul_const (b x)).const_add (A x)).deriv
    show ⟪S.toFun (A + s • b) x, _root_.deriv (fun s : ℝ => (A + s • b) x) s⟫ = ‖b x‖ ^ 2
    rw [h2, h3]
    by_cases hx : x ∈ C
    · rw [show b x = S.toFun A x from indicator_of_mem hx _, real_inner_self_eq_norm_sq]
    · rw [show b x = 0 from indicator_of_notMem hx _, inner_zero_right, norm_zero,
        zero_pow two_ne_zero]
  -- but it is bounded
  set c := ∫ x, ‖b x‖ ^ 2 ∂T.volume
  have h2 (s : ℝ) : S.function (A + s • b) - c * s = S.function A := by
    have h3 (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • b) - c * s) 0 s := by
      simpa using (h1 s).fun_sub ((hasDerivAt_id s).const_mul c)
    simpa using is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt)
      (fun s => (h3 s).deriv) s 0
  have h3 : c = 0 := by
    by_contra hc
    have h4 := h2 ((2 * S.bound + 1) / c)
    rw [mul_div_cancel₀ _ hc] at h4
    have h5 := (abs_le.1 (S.abs_function_le ((hA.line hb).isConnection ((2 * S.bound + 1) / c)))).2
    have h6 := (abs_le.1 (S.abs_function_le hA)).1
    linarith
  have h4 : SmoothSection.mk F.forms b hb.1 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), SmoothSection.inner_def]
    exact (integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq (b x))).trans h3
  intro x hx
  exact (indicator_of_mem hx (S.toFun A)).symm.trans (congrArg (fun u => u x) h4)

/-- **Perturbations whose averages are taken in one component** are local. -/
theorem isLocal_of_dependsOn [CompactSpace X] (h : ∀ ⦃C : Set X⦄, IsClopen C →
    DependsOn S.majorant.toFun C ∨ DependsOn S.majorant.toFun Cᶜ) : S.IsLocal :=
  fun C hC A B hA hB hAB => by
    rcases h hC with h | h
    · exact fun x _ => congrFun (toFun_congr_of_dependsOn h hA hB hAB) x
    · exact (eqOn_zero_of_dependsOn hC h hA).trans (eqOn_zero_of_dependsOn hC h hB).symm

omit [I.Boundaryless] in
theorem isLocal_zero : (0 : SliceTerm F).IsLocal := fun _ _ _ _ _ _ _ _ _ => rfl

theorem IsLocal.add [CompactSpace X] {S' : SliceTerm F} (h : S.IsLocal) (h' : S'.IsLocal) :
    (S + S').IsLocal :=
  fun _ hC _ _ hA hB hAB _ hx => congrArg₂ (· + ·) (h hC hA hB hAB hx) (h' hC hA hB hAB hx)

theorem IsLocal.smul (h : S.IsLocal) (c : ℝ) : (c • S).IsLocal :=
  fun _ hC _ _ hA hB hAB _ hx => congrArg (c • ·) (h hC hA hB hAB hx)

end SliceTerm

end FurtherProofs.Orbifold
