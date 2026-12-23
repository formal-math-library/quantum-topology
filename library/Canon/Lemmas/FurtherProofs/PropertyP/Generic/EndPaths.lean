/-
Families of paths on the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndPair
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PositiveTime

/-!
# Paths on torus ends

The group of the twist acts on a torus end by translations.  The segments from the points of a small
cube to their translates by an element of the group are a family of paths, which run in the slices.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.cube Φ t`: the cube at the time `t`.
* `FurtherProofs.PropertyP.TorusEnd.segments Φ ht hg`: the paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace TorusEnd

variable (Φ : TorusEnd e G)

/-- A positive number so small that the coordinates of the end are injective on cubes with sides
twice as long. -/
def radius : ℝ :=
  (8 * (1 + ∑ i, (Φ.length i)⁻¹))⁻¹

theorem sum_length_inv_pos : 0 < ∑ i, (Φ.length i)⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.2 (Φ.length_pos i)) Finset.univ_nonempty

theorem radius_pos : 0 < Φ.radius := by
  have := Φ.sum_length_inv_pos
  exact inv_pos.2 (by linarith)

theorem two_mul_radius_le_one : 2 * Φ.radius ≤ 1 := by
  have h : Φ.radius ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith [Φ.sum_length_inv_pos])
  linarith

theorem eight_mul_radius_le (i : Fin 3) : 8 * Φ.radius ≤ Φ.length i := by
  rw [radius, mul_inv, mul_inv_cancel_left₀ (by norm_num)]
  refine inv_le_of_inv_le₀ (Φ.length_pos i) ?_
  have h := Finset.single_le_sum (f := fun i => (Φ.length i)⁻¹)
    (fun i _ => (inv_pos.2 (Φ.length_pos i)).le) (Finset.mem_univ i)
  linarith

theorem two_mul_radius_le (i : Fin 3) : 2 * Φ.radius ≤ Φ.length i := by
  linarith [Φ.eight_mul_radius_le i, Φ.radius_pos]

/-- The coordinates of the end, extended to a smooth map of the whole space. -/
def globalCoord : (Fin 4 → ℝ) → M :=
  extendTime fun p => Φ.coord (WithLp.toLp 2 p)

theorem globalCoord_of_one_le {p : Fin 4 → ℝ} (hp : 1 ≤ p 0) :
    Φ.globalCoord p = Φ.coord (WithLp.toLp 2 p) :=
  extendTime_of_one_le hp

theorem contMDiff_globalCoord : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) I ∞ Φ.globalCoord :=
  contMDiff_extendTime (Φ.contMDiffOn_coord.comp PiLp.contDiff_toLp.contMDiff.contMDiffOn
    fun _ hp => hp)

theorem mfderiv_globalCoord {p : Fin 4 → ℝ} (hp : 1 < p 0) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I Φ.globalCoord p (Pi.single i 1) =
      ∑ j, Φ.turn (fun i => (Φ.length i)⁻¹ * p i.succ) i j • e j (Φ.globalCoord p) := by
  have h0 : 0 < (WithLp.toLp 2 p : Space 4) 0 := one_pos.trans hp
  have h1 : Φ.globalCoord =ᶠ[𝓝 p] Φ.coord ∘ (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ).symm :=
    extendTime_eventuallyEq hp
  have h2 := ((Φ.mdifferentiableAt_coord h0).hasMFDerivAt.comp p
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm :
      (Fin 4 → ℝ) →L[ℝ] Space 4).hasMFDerivAt).congr_of_eventuallyEq h1
  rw [h2.mfderiv, Φ.globalCoord_of_one_le hp.le]
  exact Φ.mfderiv_coord h0 i

/-- The points of the cube around the time `t`. -/
def cube (t : ℝ) : Set (Fin 4 → ℝ) :=
  ball (Pi.single 0 t) Φ.radius

theorem one_lt_of_mem_closure_cube {t : ℝ} (ht : 2 ≤ t) {p : Fin 4 → ℝ}
    (hp : p ∈ closure (Φ.cube t)) : 1 < p 0 := by
  have h1 := (dist_le_pi_dist p _ 0).trans (mem_closedBall.1 (closure_ball_subset_closedBall hp))
  rw [Pi.single_eq_same, Real.dist_eq] at h1
  linarith [(abs_le.1 h1).1, Φ.two_mul_radius_le_one]

/-- The coordinates are injective on the cube and on its translates. -/
theorem injOn_globalCoord {t : ℝ} (ht : 2 ≤ t) {v : Fin 4 → ℝ} (hv : v 0 = 0) :
    InjOn (fun p => Φ.globalCoord (p + v)) (Φ.cube t) := by
  intro p hp p' hp' h
  have h0 : ∀ p ∈ Φ.cube t, 1 < (p + v) 0 := fun p hp => by
    simpa [hv] using Φ.one_lt_of_mem_closure_cube ht (subset_closure hp)
  have h1 : Φ.coord (WithLp.toLp 2 (p + v)) = Φ.coord (WithLp.toLp 2 (p' + v)) := by
    rw [← Φ.globalCoord_of_one_le (h0 p hp).le, ← Φ.globalCoord_of_one_le (h0 p' hp').le]
    exact h
  obtain ⟨h2, n, h3⟩ := (Φ.toFun_eq_iff _ _ _ _ (one_pos.trans (h0 p hp))
    (one_pos.trans (h0 p' hp'))).1 h1
  have h4 : ∀ i, |p i - p' i| < 2 * Φ.radius := fun i => by
    have h5 := (dist_le_pi_dist p _ i).trans_lt hp
    have h6 := (dist_le_pi_dist p' _ i).trans_lt hp'
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (p i) (p' i) ((Pi.single 0 t : Fin 4 → ℝ) i)]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact add_right_cancel h2
  · have h5 : (Φ.length i)⁻¹ * (p + v) i.succ = (Φ.length i)⁻¹ * (p' + v) i.succ + n i := h3 i
    have h6 : p i.succ - p' i.succ = Φ.length i * n i := by
      have := (Φ.length_pos i).ne'
      field_simp at h5
      simp only [Pi.add_apply] at h5
      linarith
    have h7 := (h4 i.succ).trans_le (Φ.two_mul_radius_le i)
    rw [h6, abs_mul, abs_of_pos (Φ.length_pos i), mul_lt_iff_lt_one_right (Φ.length_pos i)] at h7
    have h8 : n i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h8, Int.cast_zero, mul_zero, sub_eq_zero] at h6
    exact h6

/-- **The segments from the points of the cube** to their translates by an element of the group. -/
def segments {t : ℝ} (ht : 2 ≤ t) {g : G} (hg : Φ.step g ≠ 0) : PathFamily e G where
  coord := Φ.globalCoord
  matrix p := Φ.turn fun i => (Φ.length i)⁻¹ * p i.succ
  domain := {p | 1 < p 0}
  box := Φ.cube t
  path s := s • (Φ.step g).ofLp
  element := g
  contMDiff_coord := Φ.contMDiff_globalCoord
  contDiff_matrix i j := (Φ.contDiff_turn i j).comp (by fun_prop)
  det_matrix_ne_zero p :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem _)).2.trans_ne one_ne_zero
  isOpen_domain := isOpen_lt continuous_const (continuous_apply 0)
  mfderiv_coord hp i := Φ.mfderiv_globalCoord hp i
  isOpen_box := isOpen_ball
  isBounded_box := isBounded_ball
  contDiff_path := contDiff_id.smul contDiff_const
  path_zero := zero_smul _ _
  deriv_path_ne_zero {s} _ := by
    have h : HasDerivAt (fun s : ℝ => s • (Φ.step g).ofLp) ((1 : ℝ) • (Φ.step g).ofLp) s :=
      (hasDerivAt_id s).smul_const _
    rw [h.deriv, one_smul]
    exact fun h => hg ((WithLp.ofLp_eq_zero 2).1 h)
  add_path_mem {p} hp s _ := by
    have h1 := Φ.one_lt_of_mem_closure_cube ht hp
    have h2 : Φ.step g 0 = 0 := torusPoint_apply_zero _
    show 1 < p 0 + s * Φ.step g 0
    rwa [h2, mul_zero, add_zero]
  coord_add_path {p} hp := by
    have h1 := Φ.one_lt_of_mem_closure_cube ht (subset_closure hp)
    have h2 : Φ.step g 0 = 0 := torusPoint_apply_zero _
    have h3 : 1 < (p + (1 : ℝ) • (Φ.step g).ofLp) 0 := by
      show 1 < p 0 + 1 * Φ.step g 0
      rwa [h2, mul_zero, add_zero]
    rw [Φ.globalCoord_of_one_le h3.le, Φ.globalCoord_of_one_le h1.le, one_smul]
    exact Φ.coord_add g (y := WithLp.toLp 2 p) (one_pos.trans h1)
  injOn_coord {s} _ := Φ.injOn_globalCoord ht (by
    show s * Φ.step g 0 = 0
    rw [show Φ.step g 0 = 0 from torusPoint_apply_zero _, mul_zero])

end TorusEnd

end FurtherProofs.PropertyP
