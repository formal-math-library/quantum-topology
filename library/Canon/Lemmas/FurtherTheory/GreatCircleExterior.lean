/-
The hemisphere in the exterior of the great circle.
-/
import Canon.Lemmas.FurtherTheory.AdaptedExterior
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.TopManifold.SphereChart

/-!
# The hemisphere in the exterior of the great circle

The hemisphere `x₃ = 0 ≤ x₂` of the 3-sphere is bounded by the great circle `x₂ = x₃ = 0`.  In the
exterior of the standard tube it is a connected proper surface, and in the tube it is the positive
real radius of each disc.

## Main results

* `FurtherTheory.exists_greatCircleTube`: the standard tube, read on `S¹ × ℂ`.
* `FurtherTheory.isExteriorAdaptedTo_hemisphere`
* `FurtherTheory.isProperSubmanifold_hemisphere`
* `FurtherTheory.hemisphere_exterior_inter_frontier_nonempty`
-/

noncomputable section

open scoped Manifold
open Metric Set Knot

namespace FurtherTheory

/-- The hemisphere `x₃ = 0 ≤ x₂` of the 3-sphere. -/
def hemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | x.1 3 = 0 ∧ 0 ≤ x.1 2}

/-- The standard tube of the great circle, read on `S¹ × ℂ`: the last two coordinates of the point
are those of the disc, divided by `√(1 + |w|²)`. -/
theorem exists_greatCircleTube : ∃ ν : Fin 1 → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ i, Topology.IsOpenEmbedding (ν i)) ∧
    (∀ i, ν i '' {p | p.2 = 0} = range (SphereTube.greatCircle i)) ∧
    Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) ∧
    (SphereTube.tube 0).exterior = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ ∧
    ∀ i z w, (ν i (z, w)).1 2 = (√(1 + ‖w‖ ^ 2))⁻¹ * w.re ∧
      (ν i (z, w)).1 3 = (√(1 + ‖w‖ ^ 2))⁻¹ * w.im := by
  refine ⟨fun _ p => SphereTube.tube 0 0 (Complex.arg (p.1 : ℂ), p.2),
    fun _ => Tube.isOpenEmbedding_apply_arg _, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h, ?_, fun _ z w => ?_⟩
  · rw [Tube.image_apply_arg_core]
    exact (iUnion_congr fun j => by rw [Subsingleton.elim j i]).trans
      (iUnion_const (ι := Fin 1) _)
  · rw [iUnion_const, Tube.image_apply_arg_unitTube]
    rfl
  · constructor
    · change SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 2 = _
      simp [SphereTube.tubeFun, SphereTube.twist, SphereTube.rho]
    · change SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 3 = _
      simp [SphereTube.tubeFun, SphereTube.twist, SphereTube.rho]

/-- A complex number that is its norm times one is a nonnegative real. -/
theorem eq_norm_mul_one_iff {w : ℂ} : w = (‖w‖ : ℂ) * ((1 : Circle) : ℂ) ↔ w.im = 0 ∧ 0 ≤ w.re := by
  rw [Circle.coe_one, mul_one]
  constructor
  · intro h
    rw [h]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact norm_nonneg w⟩
  · rintro ⟨hi, hre⟩
    rw [← (Complex.abs_re_eq_norm).2 hi, abs_of_nonneg hre]
    exact Complex.ext (Complex.ofReal_re _).symm (hi.trans (Complex.ofReal_im _).symm)

/-- The exterior of the standard tube is adapted to the hemisphere. -/
theorem isExteriorAdaptedTo_hemisphere :
    SphereTube.greatCircle.IsExteriorAdaptedTo hemisphere (SphereTube.tube 0).exterior := by
  obtain ⟨ν, hν, hcore, hdisj, hE, hx⟩ := exists_greatCircleTube
  refine ⟨ν, hν, hcore, hdisj, fun i => ⟨ContinuousMap.const _ 1, fun z w _ => ?_⟩, hE⟩
  obtain ⟨h2, h3⟩ := hx i z w
  have hc : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
  change ((ν i (z, w)).1 3 = 0 ∧ 0 ≤ (ν i (z, w)).1 2) ↔ w = (‖w‖ : ℂ) * ((1 : Circle) : ℂ)
  rw [h2, h3, eq_norm_mul_one_iff, mul_eq_zero, or_iff_right hc.ne', mul_nonneg_iff_of_pos_left hc]

/-- A chart to `ℝ³` in which a set is a coordinate plane gives one to `ℂ × ℝ`. -/
theorem exists_planeChart {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ Φ.source) (j : Fin 3)
    (h : ∀ q ∈ Φ.source, q ∈ S ↔ Φ q j = 0) :
    ∃ e : OpenPartialHomeomorph X (ℂ × ℝ), x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ S ↔ (e q).2 = 0 := by
  let t : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ :=
    { toFun := fun y => ((y (j + 1) : ℂ) + (y (j + 2) : ℂ) * Complex.I, y j)
      invFun := fun p => !₂[![p.2, p.1.im, p.1.re] j, ![p.1.re, p.2, p.1.im] j,
        ![p.1.im, p.1.re, p.2] j]
      left_inv := fun y => by
        ext k
        fin_cases j <;> fin_cases k <;> simp
      right_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> fin_cases j <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fin_cases j <;> simp <;> fun_prop }
  exact ⟨Φ.transHomeomorph t, hx, h⟩

/-- The great circle is where the last two coordinates vanish. -/
theorem mem_carrier_greatCircle {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ SphereTube.greatCircle.carrier ↔ x.1 2 = 0 ∧ x.1 3 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    change SphereTube.tubeFun 0 (t, 0) 2 = 0 ∧ SphereTube.tubeFun 0 (t, 0) 3 = 0
    simp [SphereTube.tubeFun_zero]
  · rintro ⟨h2, h3⟩
    have hx : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 := by
      have h := norm_eq_of_mem_sphere x
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [Fin.sum_univ_four, h2, h3] using h
    let w : ℂ := ⟨x.1 0, x.1 1⟩
    have hw : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      simpa [w, pow_two] using hx
    have hc := Complex.norm_mul_cos_arg w
    have hs := Complex.norm_mul_sin_arg w
    rw [hw, one_mul] at hc hs
    refine mem_iUnion.2 ⟨0, w.arg, Subtype.ext ?_⟩
    change SphereTube.tubeFun 0 (w.arg, 0) = x.1
    rw [SphereTube.tubeFun_zero]
    ext i
    fin_cases i <;> simp [hc, hs, h2, h3, w]

/-- The hemisphere is connected. -/
theorem isPreconnected_hemisphere : IsPreconnected hemisphere := by
  have hn : ∀ z : closedBall (0 : ℂ) 1, 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := fun z => by
    have := mem_closedBall_zero_iff.1 z.2
    nlinarith [norm_nonneg (z : ℂ)]
  let g : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z =>
    ⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - ‖(z : ℂ)‖ ^ 2), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      have h := Real.sq_sqrt (hn z)
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      simp [Complex.sq_norm, Complex.normSq_apply] at h ⊢
      linarith⟩
  have hg : Continuous g := by fun_prop
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  suffices hemisphere = range g from this ▸ isPreconnected_range hg
  ext x
  constructor
  · rintro ⟨h3, h2⟩
    have hx := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hx
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, h3] at hx
    have hz : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = 1 - x.1 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith
    refine ⟨⟨⟨x.1 0, x.1 1⟩, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (⟨x.1 0, x.1 1⟩ : ℂ), sq_nonneg (x.1 2)]
    · ext i
      fin_cases i <;> simp [g, hz, h3, Real.sqrt_sq h2]
  · rintro ⟨z, rfl⟩
    exact ⟨by simp [g], by simp [g]⟩

/-- The hemisphere is closed. -/
theorem isClosed_hemisphere : IsClosed hemisphere :=
  (isClosed_eq (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3)
    (by fun_prop) continuous_const).inter (isClosed_le
      (g := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2) continuous_const (by fun_prop))

/-- The hemisphere is flat off the great circle. -/
theorem exists_flatChart_hemisphere {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ hemisphere) (hxL : x ∉ SphereTube.greatCircle.carrier) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ),
      x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ hemisphere ↔ (e q).2 = 0 := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := TopManifold.exists_sphere_euclideanChart x
  have hx2 : 0 < x.1 2 := hx.2.lt_of_ne fun h => hxL (mem_carrier_greatCircle.2 ⟨h.symm, hx.1⟩)
  have hV : IsOpen {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < y.1 2} :=
    isOpen_lt continuous_const (by fun_prop)
  refine exists_planeChart (Φ.restrOpen _ hV) ⟨hxΦ, hx2⟩ 2 fun q hq => ?_
  exact (and_iff_left hq.2.le).trans (hΦ q hq.1 2).symm

/-- Every component of the hemisphere, which is connected, has points of the great circle. -/
theorem connectedComponentIn_hemisphere_inter_carrier_nonempty
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ hemisphere) :
    (connectedComponentIn hemisphere x ∩ SphereTube.greatCircle.carrier).Nonempty := by
  have h0 : SphereTube.greatCircle 0 0 ∈ SphereTube.greatCircle.carrier :=
    mem_iUnion.2 ⟨0, mem_range_self 0⟩
  obtain ⟨h2, h3⟩ := mem_carrier_greatCircle.1 h0
  exact ⟨_, isPreconnected_hemisphere.subset_connectedComponentIn hx Subset.rfl ⟨h3, h2.ge⟩, h0⟩

/-- The part of the hemisphere in the exterior is a proper surface. -/
theorem isProperSubmanifold_hemisphere :
    TopManifold.IsProperSubmanifold 3 2
      (Subtype.val ⁻¹' hemisphere : Set (SphereTube.tube 0).exterior) :=
  isProperSubmanifold_exterior isExteriorAdaptedTo_hemisphere isClosed_hemisphere
    fun _ => exists_flatChart_hemisphere

/-- Every component of the part of the hemisphere in the exterior reaches the boundary. -/
theorem hemisphere_exterior_inter_frontier_nonempty :
    ∀ x ∈ hemisphere ∩ (SphereTube.tube 0).exterior,
      (connectedComponentIn (hemisphere ∩ (SphereTube.tube 0).exterior) x ∩
        frontier (SphereTube.tube 0).exterior).Nonempty :=
  connectedComponentIn_exterior_inter_frontier_nonempty isExteriorAdaptedTo_hemisphere
    isClosed_hemisphere fun _ => connectedComponentIn_hemisphere_inter_carrier_nonempty

end FurtherTheory
