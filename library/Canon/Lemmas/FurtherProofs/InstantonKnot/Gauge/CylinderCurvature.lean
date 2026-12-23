/-
The curvature of connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature

/-!
# Curvature on a cylinder

A connection on the cylinder over a Riemannian manifold is a path of functions and connections on
the slice.  Its curvature in the directions of the slice is that of the connections, and in the
direction of the line it is the derivative of the path, up to a covariant derivative.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_cylinder_zero`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_cylinder_succ`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
  {p : ℝ × N}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V) {k : T.Index}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- The potential of the connection on the cylinder. -/
private theorem gaugeForm_cylinder (k : T.Index) (i : Fin (n + 1)) : F.cylinder.gaugeForm k i =
    Fin.cons (α := fun _ => ℝ × N → V →L[ℝ] V) 0 (fun i p => F.gaugeForm k i p.2) i := by
  refine funext fun p => ContinuousLinearMap.ext fun v => ?_
  refine (F.cylinder.gaugeForm_apply k i p v).trans ?_
  refine Fin.cases (Finset.sum_eq_zero fun j _ => ?_) (fun i => (Fin.sum_univ_succ _).trans ?_) i
  · exact Fin.cases (smul_zero _) (fun _ => zero_smul _ _) j
  · exact ((congrArg (· + _) (smul_zero _)).trans (zero_add _)).trans
      (F.gaugeForm_apply k i p.2 v).symm

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem gaugeCurvature_eq {i j : Fin n} {x : N} {e : Fin n → (x : N) → TangentSpace I x}
    {φ : Fin n → N → V →L[ℝ] V} {b : Fin n → ℝ} (he : T.gauge k = e)
    (hφ : ∀ i, F.gaugeForm k i = φ i) (hb : ∀ m, T.bracket k i j m x = b m) :
    F.gaugeCurvature k i j x = frameDeriv e i (φ j) x - frameDeriv e j (φ i) x +
      ⁅φ i x, φ j x⁆ - ∑ m, b m • φ m x := by
  simp only [gaugeCurvature, he, hφ, hb]

private theorem gaugeCurvature_cylinder_zero (hk : p.2 ∈ T.source k) (j : Fin n) :
    F.cylinder.gaugeCurvature k 0 j.succ p = 0 := by
  have h1 := (F.contMDiffAt_gaugeForm hk j).mdifferentiableAt (by simp)
  refine (F.cylinder.gaugeCurvature_eq (T.cylinder_gauge k) (F.gaugeForm_cylinder k)
    fun m => T.cylinder_bracket_zero hk j.succ m).trans ?_
  have h2 : frameDeriv (cylinderFrame (T.gauge k)) j.succ (0 : ℝ × N → V →L[ℝ] V) p = 0 :=
    frameDeriv_fun_const _ _ _ _
  simp [frameDeriv_cylinderFrame_zero_comp_snd (e := T.gauge k) h1, h2, Ring.lie_def]

private theorem gaugeCurvature_cylinder_succ (hk : p.2 ∈ T.source k) (i j : Fin n) :
    F.cylinder.gaugeCurvature k i.succ j.succ p = F.gaugeCurvature k i j p.2 := by
  have h1 (j) := (F.contMDiffAt_gaugeForm hk j).mdifferentiableAt (by simp)
  refine (F.cylinder.gaugeCurvature_eq (T.cylinder_gauge k) (F.gaugeForm_cylinder k)
    (b := Fin.cons 0 fun m => T.bracket k i j m p.2) (Fin.cases
      (T.cylinder_bracket_right_zero hk i.succ j.succ) (T.cylinder_bracket_succ hk i j))).trans ?_
  simp [frameDeriv_cylinderFrame_succ_comp_snd (e := T.gauge k) (h1 _), Fin.sum_univ_succ,
    gaugeCurvature]

/-- The curvature in the direction of the line vanishes. -/
theorem curvatureMap_cylinder_zero (j : Fin n) : F.cylinder.curvatureMap 0 j.succ p = 0 := by
  have h (a b : Fin (n + 1)) : (T.cylinder.turn (T.cylinder.index p) p a 0 *
      T.cylinder.turn (T.cylinder.index p) p b j.succ) •
        F.cylinder.gaugeCurvature (T.cylinder.index p) a b p = 0 := by
    refine Fin.cases ?_ (fun a => smul_eq_zero_of_left (zero_mul _) _) a
    refine Fin.cases (smul_eq_zero_of_left (mul_zero _) _) (fun b => ?_) b
    exact smul_eq_zero_of_right _ (F.gaugeCurvature_cylinder_zero (T.mem_source_index p.2) b)
  simp [curvatureMap, h]

/-- The curvature in the directions of the slices. -/
theorem curvatureMap_cylinder_succ (i j : Fin n) :
    F.cylinder.curvatureMap i.succ j.succ p = F.curvatureMap i j p.2 := by
  set k := T.index p.2
  have h : ∑ a, ∑ b, (T.cylinder.turn k p a i.succ * T.cylinder.turn k p b j.succ) •
      F.cylinder.gaugeCurvature k a b p =
        ∑ a, ∑ b, (T.turn k p.2 a i * T.turn k p.2 b j) • F.gaugeCurvature k a b p.2 := by
    refine (Fin.sum_univ_succ _).trans (Eq.trans (congrArg₂ (· + ·) (Finset.sum_eq_zero fun b _ =>
      smul_eq_zero_of_left (zero_mul _) _) (Finset.sum_congr rfl fun a _ => ?_)) (zero_add _))
    refine (Fin.sum_univ_succ _).trans (Eq.trans (congrArg₂ (· + ·)
      (smul_eq_zero_of_left (mul_zero _) _) (Finset.sum_congr rfl fun b _ => ?_)) (zero_add _))
    exact congrArg (_ • ·) (F.gaugeCurvature_cylinder_succ (T.mem_source_index p.2) a b)
  exact congrArg (fun X : V →L[ℝ] V =>
    ((F.turn k p.2).symm.toContinuousLinearEquiv : V →L[ℝ] V) ∘L X ∘L
      ((F.turn k p.2).toContinuousLinearEquiv : V →L[ℝ] V)) h

end MetricBundle

namespace QuaternionBundle

private theorem eq_of_forall_lie {a b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0)
    (h : ∀ v : ℍ[ℝ], ⁅a, v⁆ = ⁅b, v⁆) : a = b := by
  refine sub_eq_zero.1 (eq_zero_of_forall_lie (by rw [Quaternion.re_sub, ha, hb, sub_zero])
    fun v => ?_)
  have h1 := h v
  rw [Ring.lie_def, Ring.lie_def] at h1
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h1, sub_self]

variable {F : QuaternionBundle T} {A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
  (hA : F.cylinder.forms.IsDiffAt A p)
include hA

/-- **The curvature in the direction of the line.** -/
theorem curvature_cylinder_zero (j : Fin n) : F.cylinder.curvature A 0 j.succ p =
    _root_.deriv (fun t => A (t, p.2) j.succ) p.1 - F.deriv j (fun y => A (p.1, y) 0) p.2 +
      ⁅A p 0, A p j.succ⁆ := by
  have h0 : F.cylinder.curvature 0 0 j.succ p = 0 := eq_zero_of_forall_lie
    (re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _) _ _) fun v => by
      rw [← curvatureMap_apply]
      exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v) (F.curvatureMap_cylinder_zero j)
  rw [curvature_eq hA, h0, zero_add]
  exact congrArg (· + _) (MetricBundle.extDeriv_cylinder_zero hA j)

/-- **The curvature in the directions of the slices.** -/
theorem curvature_cylinder_succ (i j : Fin n) : F.cylinder.curvature A i.succ j.succ p =
    F.curvature (fun y => toLp 2 fun j => A (p.1, y) j.succ) i j p.2 := by
  have h0 : F.cylinder.curvature 0 i.succ j.succ p = F.curvature 0 i j p.2 := by
    refine eq_of_forall_lie
      (re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _) _ _)
      (re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _) _ _) fun v => ?_
    rw [← curvatureMap_apply, ← curvatureMap_apply]
    exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v) (F.curvatureMap_cylinder_succ i j)
  have h1 := MetricBundle.IsDiffAt.slice (MetricBundle.isDiffAt_forms_cylinder hA).2
  rw [curvature_eq hA, curvature_eq h1, h0]
  exact congrArg (fun v => _ + v + _) (MetricBundle.extDeriv_cylinder_succ hA i j)

end QuaternionBundle

end FurtherProofs.InstantonKnot
