/-
The line field on the closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Circuit

/-!
# The line field of a triangle of surgeries

The bundles of the three manifolds of a triangle of surgeries are those of line fields.  Off the
tube they agree, and in one of the solid tori the line is dual to the core.  They are the
restrictions of one line field on the closed four-manifold of the triangle: in the projective plane
less the torus it is isometric to the tautological one.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.planeLine`: the line field on the plane less the torus.
* `FurtherProofs.InstantonKnot.Circuit.line`: the line field.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.isLineField_line`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The factor of the coordinates `x₀` and `x₂`: it is positive near the lines and zero far out in
the solid tori. -/
def fade (p : ProjectivePlane) : ℝ := Real.smoothTransition (1 - ‖(tube 0 p).2‖ ^ 2)

/-- The factors of the coordinates `x₁`, `x₀` and `x₂`. -/
def factor (p : ProjectivePlane) : Fin 3 → ℝ := ![1, fade p, fade p]

/-- The projection onto the line of the coordinates `x₁`, `x₀` and `x₂` with their factors. -/
def planeLine (p : ProjectivePlane) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b =>
  (factor p a * factor p b / ∑ c, factor p c ^ 2 * share (1 - c) p : ℝ) *
    pairing p (1 - a, 1 - b)

theorem fade_eq (p : ProjectivePlane) : fade p = Real.smoothTransition
    (1 - share 0 p * share 1 p * share 2 p / ‖imbalance p‖ ^ 2) := by
  rw [fade, norm_tube, div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (share_nonneg _ _)
    (share_nonneg _ _)) (share_nonneg _ _))]

theorem fade_eq_one {p : ProjectivePlane} {k : Fin 3} (hk : share k p = 0) : fade p = 1 := by
  have h : share 0 p * share 1 p * share 2 p = 0 := by fin_cases k <;> simp_all
  rw [fade_eq, h, zero_div, sub_zero, Real.smoothTransition.one]

/-- The line is that of a vector. -/
theorem exists_projectsOnto_planeLine {x : Fin 3 → ℂ} (hx : x ≠ 0) (h : ∑ j, ‖x j‖ ^ 2 = 1) :
    ∃ r : ℝ, 0 < r ∧ ProjectsOnto (planeLine (mk ⟨x, hx⟩)) fun a =>
      r * (factor (mk ⟨x, hx⟩) a * x (1 - a)) := by
  set p := mk ⟨x, hx⟩ with hp
  have hv : (fun a => factor p a * x (1 - a)) ≠ 0 := by
    intro h0
    have h1 : x 1 = 0 := by simpa [factor] using congrFun h0 0
    have h2 : fade p = 1 := fade_eq_one (k := 1) (by rw [share_mk hx h, h1, norm_zero]; simp)
    have h3 : x 0 = 0 := by simpa [factor, h2] using congrFun h0 1
    have h4 : x 2 = 0 := by simpa [factor, h2] using congrFun h0 2
    exact hx (funext fun i => by fin_cases i <;> assumption)
  refine projectsOnto_of_vector hv fun a b => ?_
  have h1 (c : Fin 3) : ‖(factor p c * x (1 - c) : ℂ)‖ ^ 2 = factor p c ^ 2 * share (1 - c) p := by
    rw [share_mk hx h, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [planeLine, Matrix.of_apply, pairing_mk hx h, map_mul, Complex.conj_ofReal]
  simp only [h1]
  push_cast
  ring

theorem contMDiffAt_fade {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ fade p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℂ => Real.smoothTransition
      (1 - q.1 * q.2.1 * q.2.2.1 / ‖q.2.2.2‖ ^ 2)) (share 0 p, share 1 p, share 2 p, imbalance p) :=
    Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_const.sub
      (((contDiffAt_fst.mul contDiffAt_snd.fst).mul contDiffAt_snd.snd.fst).div
        (contDiff_snd.snd.snd.norm_sq ℝ).contDiffAt (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))))
  rw [funext fade_eq]
  exact h1.contMDiffAt.comp p ((contMDiff_share 0).prodMk_space ((contMDiff_share 1).prodMk_space
    ((contMDiff_share 2).prodMk_space contMDiff_imbalance))).contMDiffAt

theorem sum_factor_pos (p : ProjectivePlane) : 0 < ∑ c, factor p c ^ 2 * share (1 - c) p := by
  have h1 := sum_share p
  have h2 (j) := share_nonneg j p
  have h3 : ∑ c, factor p c ^ 2 * share (1 - c) p =
      share 1 p + fade p ^ 2 * (share 0 p + share 2 p) := by
    rw [Fin.sum_univ_three]
    simp [factor]
    ring
  rw [Fin.sum_univ_three] at h1
  rw [h3]
  rcases (h2 1).eq_or_lt with h4 | h4
  · rw [fade_eq_one h4.symm]
    linarith
  · have := mul_nonneg (sq_nonneg (fade p)) (add_nonneg (h2 0) (h2 2))
    linarith

theorem contMDiffAt_planeLine {p : ProjectivePlane} (hp : imbalance p ≠ 0) (a b : Fin 3) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => planeLine p a b) p := by
  have h1 (c : Fin 3) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => factor p c) p := by
    fin_cases c
    exacts [contMDiffAt_const, contMDiffAt_fade hp, contMDiffAt_fade hp]
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ∑ c, factor p c ^ 2 * share (1 - c) p) p :=
    ContMDiffAt.sum fun c _ => ((h1 c).pow 2).mul (contMDiff_share _ p)
  exact (((h1 a).mul (h1 b)).div₀ h2 (sum_factor_pos p).ne').smul (contMDiff_pairing _ _ p)

/-- A line in the plane of the first two coordinates. -/
def widen (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![P 0 0, P 0 1, 0; P 1 0, P 1 1, 0; 0, 0, 0]

theorem projectsOnto_widen {P : Matrix (Fin 2) (Fin 2) ℂ} {s : Fin 2 → ℂ} (h : ProjectsOnto P s) :
    ProjectsOnto (widen P) ![s 0, s 1, 0] where
  sum_eq := by
    have h1 := h.sum_eq
    rw [Fin.sum_univ_two] at h1
    simpa [Fin.sum_univ_three] using h1
  apply_eq a b := by
    have h1 := h.apply_eq
    fin_cases a <;> fin_cases b <;> simp [widen, h1]

/-- Far out in the solid tori the line is constant. -/
theorem planeLine_eq {p : ProjectivePlane} (hp : 1 ≤ ‖(tube 0 p).2‖) :
    planeLine p = widen !![1, 0; 0, 0] := by
  have h1 : fade p = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have h2 := sum_factor_pos p
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  have h3 : x 1 ≠ 0 := fun h3 => h2.ne' (by
    simp [Fin.sum_univ_three, factor, h1, share_mk hx h, h3])
  ext a b
  fin_cases a <;> fin_cases b <;> simp [planeLine, factor, h1, widen, Fin.sum_univ_three,
    share_mk hx h, pairing_mk hx h, Complex.mul_conj', h3]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- The points off the plane are points off the tube. -/
theorem exists_plane_or_notMem (x : Circuit hτ) :
    (∃ p, plane hτ p = x) ∨ ∃ y, outer hτ y = x ∧ (y.2 : Y) ∉ range τ := by
  obtain h | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
  · exact Or.inl h
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨q, hq⟩ := not_not.1 fun hy => h ⟨y, rfl, hy⟩
  have hq' : (y.1, q) ∈ overlap := hτ.tube_mem_exterior_iff.1 (hq ▸ y.2.2)
  refine ⟨toPlane ⟨_, hq'⟩, (plane_eq_outer_iff hτ).2 ⟨?_, angle_toPlane _, ?_⟩⟩
  · rw [tube_toPlane]
    exact hq'
  · rw [tube_toPlane]
    exact hq

variable (Q : Y → Matrix (Fin 2) (Fin 2) ℂ)

/-- The line field: on the plane less the torus it is `planeLine`, off the tube it is `Q`. -/
def line : Circuit hτ → Matrix (Fin 3) (Fin 3) ℂ :=
  Function.extend (plane hτ) (fun p => planeLine p)
    (Function.extend (outer hτ) (fun y => widen (Q y.2)) 0)

theorem line_plane (p : planePart) : line hτ Q (plane hτ p) = planeLine p :=
  (injective_plane hτ).extend_apply _ _ p

variable {Q} (hQ : ∀ q, Q (τ q) = !![1, 0; 0, 0])
include hQ

theorem line_outer {y : Circle × hτ.exterior} (hy : ∀ q, τ q = y.2 → 1 ≤ ‖q.2‖) :
    line hτ Q (outer hτ y) = widen (Q y.2) := by
  by_cases h : ∃ p, plane hτ p = outer hτ y
  · obtain ⟨p, hp⟩ := h
    obtain ⟨-, -, h1⟩ := (plane_eq_outer_iff hτ).1 hp
    rw [← hp, line_plane, ← h1, hQ, planeLine_eq (hy _ h1)]
  · rw [line, Function.extend_apply' _ _ _ h, (injective_outer hτ).extend_apply]

/-- **The line field** is smooth. -/
theorem isLineField_line (h : IsLineField (𝓡 3) Q) : IsLineField (𝓡 4) (line hτ Q) where
  contMDiff a b x := by
    obtain ⟨p, rfl⟩ | ⟨y, rfl, hy⟩ := exists_plane_or_notMem hτ x
    · refine (isLocalDiffeomorph_plane hτ p).contMDiffAt_comp_iff.1 ?_
      refine ((contMDiffAt_planeLine p.2 a b).comp p
        (contMDiff_subtype_val p)).congr_of_eventuallyEq (.of_forall fun p => ?_)
      exact congrFun₂ (line_plane hτ Q p) a b
    · refine (isLocalDiffeomorph_outer hτ y).contMDiffAt_comp_iff.1 ?_
      have h1 : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
        ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
          hτ.isLocalDiffeomorph.contMDiff.continuous).isClosed
      have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => widen (Q y) a b := by
        fin_cases a <;> fin_cases b
        exacts [h.contMDiff 0 0, h.contMDiff 0 1, contMDiff_const, h.contMDiff 1 0, h.contMDiff 1 1,
          contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const]
      refine (h2.comp (contMDiff_subtype_val.comp contMDiff_snd) y).congr_of_eventuallyEq ?_
      filter_upwards [(h1.isOpen_compl.preimage (continuous_subtype_val.comp
        continuous_snd)).mem_nhds (show (y.2 : Y) ∉ _ from fun h => hy (image_subset_range _ _ h))]
        with y' hy'
      refine congrFun₂ (line_outer hτ hQ fun q hq => ?_) a b
      by_contra h3
      exact hy' ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 (not_le.1 h3).le⟩, hq⟩
  exists_projectsOnto x := by
    obtain ⟨p, rfl⟩ | ⟨y, rfl, hy⟩ := exists_plane_or_notMem hτ x
    · obtain ⟨v, hv, h1, h2⟩ := exists_unit p
      obtain ⟨r, -, h3⟩ := exists_projectsOnto_planeLine hv h2
      rw [line_plane, ← h1]
      exact ⟨_, h3⟩
    · obtain ⟨s, hs⟩ := h.exists_projectsOnto y.2
      rw [line_outer hτ hQ fun q hq => absurd ⟨q, hq⟩ hy]
      exact ⟨_, projectsOnto_widen hs⟩

end FurtherProofs.InstantonKnot.Circuit
