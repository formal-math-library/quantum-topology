/-
Deformations of maps of a circle tube for a surgery on its core.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CarriedMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Small

/-!
# Deformations of maps in a circle tube

A map of a circle tube into a simply connected set is deformed in it to one which is constant near
the core.  If the tube lies over a tube about a cell and the normal coordinate does not change along
the parallels, the coordinate along the cell is made zero near the core, and the normal coordinate
is that of another point on the same ray.

## Main definitions

* `HandleCalculus.Gompf.capFactor`: a transition from zero to one.
* `HandleCalculus.Gompf.capRadius`: the distance from the origin made positive.

## Main results

* `HandleCalculus.Gompf.exists_isCoreHomotopy_of_isSimplyConnected`: maps made constant.
* `HandleCalculus.Gompf.isCoreHomotopy_cell`: maps into a tube about a cell.
-/

open Set Function Topology Metric Filter
open HandleCalculus.Wall
open scoped ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

/-- The transition from zero near the origin to one off the unit ball, as a function of the
distance. -/
def capFactor (r : ℝ) : ℝ :=
  Real.smoothTransition (2 * r - 1)

/-- The distance from the origin, which is changed near the origin to a positive number. -/
def capRadius (r : ℝ) : ℝ :=
  1 + capFactor r * (r - 1)

/-- Near the origin the transition is zero. -/
theorem capFactor_of_le {r : ℝ} (hr : r ≤ 1 / 2) : capFactor r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Off the unit ball the transition is one. -/
theorem capFactor_of_one_le {r : ℝ} (hr : 1 ≤ r) : capFactor r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The values of the transition. -/
theorem capFactor_mem (r : ℝ) : capFactor r ∈ I :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The transition is smooth. -/
theorem contDiff_capFactor : ContDiff ℝ ∞ capFactor :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Near the origin the radius is one. -/
theorem capRadius_of_le {r : ℝ} (hr : r ≤ 1 / 2) : capRadius r = 1 := by
  rw [capRadius, capFactor_of_le hr, zero_mul, add_zero]

/-- Off the unit ball the radius is the distance. -/
theorem capRadius_of_one_le {r : ℝ} (hr : 1 ≤ r) : capRadius r = r := by
  rw [capRadius, capFactor_of_one_le hr, one_mul, add_sub_cancel]

/-- The radius is positive. -/
theorem capRadius_pos (r : ℝ) : 0 < capRadius r := by
  obtain ⟨h0, h1⟩ := capFactor_mem r
  rcases le_or_gt r (1 / 2) with h | h
  · rw [capRadius_of_le h]
    exact one_pos
  · rw [capRadius]
    nlinarith

/-- The radius is smooth. -/
theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius :=
  contDiff_const.add (contDiff_capFactor.mul (contDiff_id.sub contDiff_const))

variable {Y : Type*} [TopologicalSpace Y]

/-- **Maps into a simply connected set** are made constant near the core. -/
theorem exists_isCoreHomotopy_of_isSimplyConnected {V : Set Y} (hV : IsSimplyConnected V)
    {f : C(CircleModel, Y)} (hf : ∀ p, f p ∈ V) : ∃ (H : C(I × CircleModel, Y)) (k : Y),
      IsCoreHomotopy f H (fun _ => k) ∧ ∀ q, H q ∈ V := by
  have : SimplyConnectedSpace ↥V := hV
  let f' : C(CircleModel, ↥V) := ⟨fun p => ⟨f p, hf p⟩, by fun_prop⟩
  let c : C(CircleModel, Circle) := ⟨Prod.snd, continuous_snd⟩
  let z : C(Circle, ↥V) := f'.comp ⟨fun θ => (0, θ), by fun_prop⟩
  have h1 : f'.Homotopic (z.comp c) := ⟨⟨⟨fun q => f' ((1 - q.1 : ℝ) • q.2.1, q.2.2), by fun_prop⟩,
    fun p => by
      show f' ((1 - ((0 : I) : ℝ)) • p.1, p.2) = _
      rw [Icc.coe_zero, sub_zero, one_smul],
    fun p => by
      show f' ((1 - ((1 : I) : ℝ)) • p.1, p.2) = _
      rw [Icc.coe_one, sub_self, zero_smul]
      rfl⟩⟩
  obtain ⟨K⟩ := h1.trans ((homotopic_of_simplyConnected z (.const _ (z 1))).comp (.refl c))
  let s : C(CircleModel, I) := ⟨fun p => ⟨1 - capFactor ‖p.1‖, by
    obtain ⟨h0, h1⟩ := capFactor_mem ‖p.1‖
    exact ⟨by linarith, by linarith⟩⟩, by
      have := contDiff_capFactor.continuous
      fun_prop⟩
  refine ⟨⟨fun q => K (q.1 * s q.2, q.2), by fun_prop⟩, z 1, ⟨continuous_const,
    (ContinuousMap.continuous _).continuousOn, fun p => ?_, fun t p hp => ?_,
    fun a θ _ ha => ?_⟩, fun q => (K _).2⟩
  · show (K (0 * s p, p) : Y) = f p
    rw [zero_mul, K.apply_zero]
    rfl
  · show (K (t * s p, p) : Y) = f p
    rw [show s p = 0 from Subtype.ext (by simp [s, capFactor_of_one_le hp]), mul_zero, K.apply_zero]
    rfl
  · show (K (1 * s (a, θ), (a, θ)) : Y) = z 1
    rw [show s (a, θ) = 1 from Subtype.ext (by simp [s, capFactor_of_le ha]), mul_one, K.apply_one]
    rfl

/-- **Maps into a tube about a cell**, with a normal coordinate that does not change along the
parallels. -/
theorem isCoreHomotopy_cell {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Q] (φ : C(P × Q, Y)) (x : C(CircleModel, P))
    (y : C(EuclideanSpace ℝ (Fin 3), Q)) : IsCoreHomotopy (fun p => φ (x p, y p.1))
      (fun q => φ ((1 - q.1 * (1 - capFactor ‖q.2.1‖) : ℝ) • x q.2,
        y ((1 - q.1 * (1 - capRadius ‖q.2.1‖ / ‖q.2.1‖) : ℝ) • q.2.1)))
      fun s => φ (0, y s) where
  continuous := by fun_prop
  continuousOn := fun q hq => ContinuousAt.continuousWithinAt <| by
    have h1 := contDiff_capFactor.continuous
    have h2 := contDiff_capRadius.continuous
    have h3 : Continuous fun q : I × CircleModel => ‖q.2.1‖ := by fun_prop
    have h4 : Continuous fun q : I × CircleModel => (q.1 : ℝ) := by fun_prop
    have h5 : Continuous fun q : I × CircleModel => q.2.1 := by fun_prop
    refine φ.continuous.continuousAt.comp (ContinuousAt.prodMk (by fun_prop)
      (y.continuous.continuousAt.comp (ContinuousAt.smul (continuousAt_const.sub
        (h4.continuousAt.mul (continuousAt_const.sub ((h2.comp h3).continuousAt.div h3.continuousAt
          (norm_ne_zero_iff.2 hq))))) h5.continuousAt)))
  apply_zero p := by simp
  apply_of_one_le t p hp := by
    have h : ‖p.1‖ ≠ 0 := by linarith
    simp [capFactor_of_one_le hp, capRadius_of_one_le hp, h]
  apply_one a θ ha h := by
    simp [capFactor_of_le h, capRadius_of_le h, Schoenflies.coe_sphereRetraction ha]

end HandleCalculus.Gompf

end
