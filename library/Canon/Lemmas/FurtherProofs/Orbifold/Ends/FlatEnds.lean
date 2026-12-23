/-
Connections which are flat far out on some ends of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndCut

/-!
# Connections which are flat on ends

A connection on a four-orbifold which is flat far out on some of the ends does not depend on the
time there, after a gauge transformation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugeTransform_eq_liftForm_of_zero`: no
  curvature in the direction of the time.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugeTransform_eq_liftForm`: no curvature.
-/

open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {A : M → FormSpace}

/-- **Connections without curvature in the direction of the time** far out on some of the ends do
not depend on the time there, after a gauge transformation which is one off these ends. -/
theorem exists_gaugeTransform_eq_liftForm_of_zero (W : F.Ends N ε) (hA : F.IsConnection A)
    {s : Set κ} {R : ℝ} (h : ∀ k ∈ s, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → ∀ i : Fin 3,
      F.curvature A 0 i.succ ((W.endAt k).map p) = 0) :
    ∃ g ∈ F.gaugeGroup, (∀ x, (∀ k ∈ s, x ∉ (W.endAt k).map.target) → g x = 1) ∧
      ∀ k ∈ s, ∃ b, (N k).bundle.IsConnection b ∧ ∀ t y, max R (1 / 4) < ε k * t →
        F.gaugeTransform g A ((W.endAt k).map (t, y)) = liftForm (b y) ∧
          ∀ i m : Fin 3, F.curvature (F.gaugeTransform g A) i.succ m.succ ((W.endAt k).map (t, y)) =
            (N k).bundle.curvature b i m y := by
  obtain ⟨g, hg, hg1, hg0⟩ := W.exists_gaugeTransform_zero_of_mem hA s
  refine ⟨g, hg, hg1, fun k hk => ?_⟩
  obtain ⟨a, ha⟩ := exists_isPathAt_of_isConnection (hA.gaugeTransform hg) (hg0 k hk)
  have h1 {t : ℝ} (ht : max R (1 / 4) < ε k * t) (y : (N k).Slice) (i m : Fin 4) :
      F.curvature (F.gaugeTransform g A) i m ((W.endAt k).map (t, y)) =
        (N k).bundle.cylinder.curvature (pathForm a) i m (t, y) := by
    have h2 := (le_max_right _ _).trans_lt ht
    exact End.curvature_map (e := W.toEnd k) (p := (t, y)) (hA.gaugeTransform hg)
      (lt_trans (by norm_num) h2) (ha.comp_map_eventuallyEq h2 y).symm i m
  have h2 (y : (N k).Slice) (t : ℝ) (ht : max R (1 / 4) < ε k * t) :
      HasDerivAt (fun s => a s y) 0 t := by
    have h3 := MetricBundle.hasDerivAt_cylinder (p := (t, y))
      (ha.isConnectionPath.isSmooth.isDiffAt (t, y))
    refine h3.congr_deriv (h3.deriv.symm.trans (PiLp.ext fun i => ?_))
    refine (ha.isConnectionPath.curvature_pathForm_zero (t, y) i).symm.trans
      ((h1 ht y _ _).symm.trans ?_)
    rw [curvature_gaugeTransform (hA.1.isDiffAt _) (hg.1.isSmoothAt _)
      (ne_zero_of_mem_gaugeGroup hg _), h k hk (t, y) ((le_max_left _ _).trans_lt ht) i, mul_zero,
      zero_mul]
    rfl
  have h3 : IsOpen {t | max R (1 / 4) < ε k * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have h4 : Convex ℝ {t | max R (1 / 4) < ε k * t} :=
    (convex_Ioi (max R (1 / 4))).linear_preimage (LinearMap.mul ℝ ℝ (ε k))
  have h5 : max R (1 / 4) < ε k * (ε k * (max R (1 / 4) + 1)) := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_one _
  have h6 (t : ℝ) (ht : max R (1 / 4) < ε k * t) : a t = a (ε k * (max R (1 / 4) + 1)) :=
    funext fun y => h3.is_const_of_deriv_eq_zero h4.isPreconnected
      (fun t ht => (h2 y t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h2 y t ht).deriv) ht h5
  refine ⟨a (ε k * (max R (1 / 4) + 1)), ha.isConnectionPath.isConnection _, fun t y ht =>
    ⟨(ha.apply_map t y ((le_max_right _ _).trans ht.le)).trans
      (congrArg (fun b => liftForm (b y)) (h6 t ht)), fun i m => (h1 ht y _ _).trans ?_⟩⟩
  rw [← h6 t ht]
  exact curvature_cylinder_succ (ha.isConnectionPath.isConnection_pathForm.1.isDiffAt (t, y)) i m

/-- **Connections which are flat far out** on some of the ends do not depend on the time there,
after a gauge transformation which is one off these ends. -/
theorem exists_gaugeTransform_eq_liftForm (W : F.Ends N ε) (hA : F.IsConnection A) {s : Set κ}
    {R : ℝ} (h : ∀ k ∈ s, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → ∀ i m,
      F.curvature A i m ((W.endAt k).map p) = 0) :
    ∃ g ∈ F.gaugeGroup, (∀ x, (∀ k ∈ s, x ∉ (W.endAt k).map.target) → g x = 1) ∧
      ∀ k ∈ s, ∃ b, (N k).bundle.IsConnection b ∧ (∀ i m y, (N k).bundle.curvature b i m y = 0) ∧
        ∀ t y, max R (1 / 4) < ε k * t →
          F.gaugeTransform g A ((W.endAt k).map (t, y)) = liftForm (b y) := by
  obtain ⟨g, hg, hg1, h1⟩ := W.exists_gaugeTransform_eq_liftForm_of_zero hA fun k hk p hp i =>
    h k hk p hp 0 i.succ
  refine ⟨g, hg, hg1, fun k hk => ?_⟩
  obtain ⟨b, hb, h2⟩ := h1 k hk
  refine ⟨b, hb, fun i m y => ?_, fun t y ht => (h2 t y ht).1⟩
  have h3 : max R (1 / 4) < ε k * (ε k * (max R (1 / 4) + 1)) := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_one _
  rw [← (h2 _ y h3).2, curvature_gaugeTransform (hA.1.isDiffAt _) (hg.1.isSmoothAt _)
    (ne_zero_of_mem_gaugeGroup hg _), h k hk _ ((le_max_left _ _).trans_lt h3), mul_zero, zero_mul]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
