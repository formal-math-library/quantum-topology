/-
The rows in the coordinates of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Coordinates

/-!
# The rows in coordinates

The surgery map moves a point next to a hole on its ray from the centre and fixes the others.  So
it keeps the rows, the sides of the lines of the columns, and the walls are read off in the plane.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.im_planePush_eq_iff`,
  `HandleCalculus.Calculus.IsColumnLevel.mem_leftWall_planePoint_iff`,
  `HandleCalculus.Calculus.IsColumnLevel.im_fderiv_planePush_ne_zero`.
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.HollowCut (bump)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- A point is fixed by the push, or moved on its ray from the centre of the hole it is in. -/
theorem planePush_cases {w : ℂ} (hw : w ∈ planeDomain k) :
    (planePush k α w = w ∧ ∀ i, holeRadius k ≤ ‖w - pairCentre k i‖) ∨
      ∃ i, ∃ a : ℝ, 0 < a ∧ planePush k α w = pairCentre k i + a • (w - pairCentre k i) ∧
        ‖w - pairCentre k i‖ < holeRadius k ∧
        ‖planePush k α w - pairCentre k i‖ ≤ holeRadius k := by
  have hr := (holeRadius_mem k).1
  by_cases hall : ∀ i, holeRadius k ≤ ‖w - pairCentre k i‖
  · exact Or.inl ⟨holePush_eq_self h.radial.eq_self
      (fun i => pow_le_pow_left₀ hr.le (hall i) 2) h.holes.pos, hall⟩
  · simp only [not_forall, not_le] at hall
    obtain ⟨i, hi⟩ := hall
    have hi2 : ‖w - pairCentre k i‖ ^ 2 ≤ holeRadius k ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hi.le 2
    have h0 : 0 < ‖w - pairCentre k i‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))
    have hA : 0 < α (‖w - pairCentre k i‖ ^ 2) :=
      (by positivity : (0 : ℝ) < holeRadius k ^ 2 / 4).trans
        (h.radial.map_zero ▸ h.radial.strictMono h0)
    exact Or.inr ⟨i, _, Real.sqrt_pos.2 (div_pos hA h0),
      h.holes.holePush_eq h.radial.eq_self fun l hl => (h.holes.lt_of_le hi2 hl).le, hi,
      le_of_sq_le_sq (h.holes.norm_sq_holePush_le h.radial.eq_self h.radial.strictMono hi2 h0
        hA.le) hr.le⟩

/-- The push keeps each row. -/
theorem im_planePush_eq_iff {w : ℂ} (hw : w ∈ planeDomain k) (l : Fin k) :
    (planePush k α w).im = rowHeight k l ↔ w.im = rowHeight k l := by
  rcases h.planePush_cases hw with ⟨e, -⟩ | ⟨i, a, ha, e, hi, hi'⟩
  · rw [e]
  obtain ⟨x, l', -, hc⟩ := pairCentre_eq i
  rcases eq_or_ne l' l with rfl | hl
  · simp [e, hc, ha.ne', sub_eq_zero]
  · have hr : holeRadius k = rowGap k / 8 := rfl
    have h1 := (Complex.abs_im_le_norm (w - pairCentre k i)).trans hi.le
    have h2 := (Complex.abs_im_le_norm (planePush k α w - pairCentre k i)).trans hi'
    have h3 := rowGap_le_abs_sub hl
    have h4 := (rowGap_mem k).1
    rw [Complex.sub_im, hc] at h1 h2
    constructor <;> intro h5 <;> exfalso
    · rw [h5, abs_sub_comm] at h2
      linarith
    · rw [h5, abs_sub_comm] at h1
      linarith

/-- On a row the push keeps the side of the left column. -/
theorem re_planePush_le_iff {w : ℂ} (hw : w ∈ planeDomain k) {l : Fin k}
    (hl : w.im = rowHeight k l) : (planePush k α w).re ≤ -(1 / 8) ↔ w.re < -(1 / 8) := by
  rcases h.planePush_cases hw with ⟨e, hfar⟩ | ⟨i, a, ha, e, hi, hi'⟩
  · rw [e]
    refine ⟨fun h' => lt_of_le_of_ne h' fun he => hw.2 (Fin.castAdd k l) ?_, le_of_lt⟩
    rw [pairCentre, Fin.append_left]
    exact Complex.ext he hl
  obtain ⟨x, l', hx, hc⟩ := pairCentre_eq i
  have h1 := (Complex.abs_re_le_norm (w - pairCentre k i)).trans hi.le
  have h2 := (Complex.abs_re_le_norm (planePush k α w - pairCentre k i)).trans hi'
  have hr := (holeRadius_mem k).2
  rw [Complex.sub_re, hc] at h1 h2
  simp only at h1 h2
  rcases hx with ⟨rfl, hi0⟩ | ⟨rfl, -⟩
  · have hre : (planePush k α w).re + 1 / 8 = a * (w.re + 1 / 8) := by
      simp [e, hc]
    have hne : w.re ≠ -(1 / 8) := fun he => by
      rcases eq_or_ne l' l with rfl | hll
      · exact hw.2 i (hc ▸ Complex.ext he hl)
      · have h3 := rowGap_le_abs_sub hll
        have h4 := (Complex.abs_im_le_norm (w - pairCentre k i)).trans hi.le
        have h5 : holeRadius k = rowGap k / 8 := rfl
        rw [Complex.sub_im, hc, hl, abs_sub_comm] at h4
        linarith [(rowGap_mem k).1]
    constructor
    · intro h'
      refine lt_of_le_of_ne ?_ hne
      nlinarith
    · intro h'
      nlinarith
  · constructor <;> intro h' <;> exfalso
    · linarith [(abs_le.1 h2).1]
    · linarith [(abs_le.1 h1).1]

/-- The left walls in coordinates. -/
theorem mem_leftWall_planePoint_iff {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) (l : Fin k) :
    ψ (planePoint A p) ∈ leftWall k j l ↔ p.2.im = rowHeight k l ∧ p.2.re < -(1 / 8) := by
  show _ ∧ _ ↔ _
  rw [h.secondCoord_planePoint hp, h.im_planePush_eq_iff hp l]
  exact and_congr_right fun hl => h.re_planePush_le_iff hp hl

omit h in
/-- Far left of the holes nothing moves. -/
theorem planePush_eq_self (hα : ∀ x, holeRadius k ^ 2 ≤ x → α x = x) {w : ℂ}
    (hre : w.re ≤ -(5 / 32)) : planePush k α w = w := by
  obtain ⟨hr0, hr⟩ := holeRadius_mem k
  refine holePush_eq_self hα (fun i => pow_le_pow_left₀ hr0.le ?_ 2) (by positivity)
  obtain ⟨x, l', hx, hc⟩ := pairCentre_eq i
  have h1 := Complex.abs_re_le_norm (w - pairCentre k i)
  rw [Complex.sub_re, hc] at h1
  simp only [hc] at h1 ⊢
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · linarith [neg_le_abs (w.re - -(1 / 8))]
  · linarith [neg_le_abs (w.re - 1 / 8)]

/-- The push is smooth on the domain. -/
theorem contDiffAt_planePush {w : ℂ} (hw : w ∈ planeDomain k) :
    ContDiffAt ℝ ∞ (planePush k α) w :=
  contDiffAt_holePush_change (profile k) h.radial fun i =>
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))

/-- Across a row the push moves. -/
theorem im_fderiv_planePush_ne_zero {w : ℂ} (hw : w ∈ planeDomain k) {l : Fin k}
    (hl : w.im = rowHeight k l) {v : ℂ} (hv : v.im ≠ 0) :
    (fderiv ℝ (planePush k α) w v).im ≠ 0 := by
  set F := planePush k α
  have hd := ((h.contDiffAt_planePush hw).differentiableAt (by simp)).hasFDerivAt
  have hq : ∀ i, holeRadius k ^ 2 / 4 < ‖F w - pairCentre k i‖ ^ 2 := fun i =>
    h.radial.map_zero ▸ h.holes.holePush_mapsTo h.radial.eq_self h.radial.strictMono le_rfl
      h.holes.pos (h.radial.map_zero.symm ▸ (profile k).pos.le)
      (fun i => sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))) i
  have hG : DifferentiableAt ℝ (holePush β (pairCentre k)) (F w) :=
    (contDiffAt_holePush h.radial.contDiff_inv fun i => ⟨(profile k).pos.trans (hq i),
      h.radial.inv_map ▸ h.radial.strictMono_inv (hq i)⟩).differentiableAt (by simp)
  have hcomp : holePush β (pairCentre k) ∘ F =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_planeDomain k).mem_nhds hw] with v hv
    exact h.holes.holePush_holePush h.radial.eq_self (fun x hx => h.radial.inv_eq_self hx)
      h.radial.strictMono h.radial.leftInverse le_rfl (h.radial.map_zero.symm ▸ (profile k).pos.le)
      fun i => sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hv.2 i)))
  have hinj : Injective (fderiv ℝ F w) := fun a b e => by
    have h1 := (hG.hasFDerivAt.comp w hd).unique ((hasFDerivAt_id w).congr_of_eventuallyEq hcomp)
    have h2 : ((fderiv ℝ (holePush β (pairCentre k)) (F w)).comp (fderiv ℝ F w)) a =
        ((fderiv ℝ (holePush β (pairCentre k)) (F w)).comp (fderiv ℝ F w)) b :=
      congrArg (fderiv ℝ (holePush β (pairCentre k)) (F w)) e
    rw [h1] at h2
    exact h2
  have hrow : (fderiv ℝ F w 1).im = 0 := by
    have hline : HasDerivAt (fun t : ℝ => (F (w + t • (1 : ℂ))).im) (fderiv ℝ F w 1).im 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w + t • (1 : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add w
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((show HasFDerivAt F (fderiv ℝ F w) (w + (0 : ℝ) • (1 : ℂ)) by
          rw [zero_smul, add_zero]; exact hd).comp_hasDerivAt (0 : ℝ) h1))
    refine hline.unique ((hasDerivAt_const (0 : ℝ) (rowHeight k l)).congr_of_eventuallyEq ?_)
    have hc : Continuous fun t : ℝ => w + t • (1 : ℂ) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      ((isOpen_planeDomain k).mem_nhds (show w + (0 : ℝ) • (1 : ℂ) ∈ planeDomain k by
        simpa using hw))] with t ht
    exact (h.im_planePush_eq_iff ht l).2 (by simp [hl])
  intro hv0
  have hsur : Surjective (fderiv ℝ F w) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ F w).toLinearMap) hinj
  obtain ⟨u, hu⟩ := hsur Complex.I
  have e : u = (u.re - v.re * (u.im / v.im)) • (1 : ℂ) + (u.im / v.im) • v := by
    apply Complex.ext <;> simp [hv]
    ring
  have := congrArg Complex.im hu
  rw [e, map_add, map_smul, map_smul, Complex.add_im, Complex.smul_im, Complex.smul_im, hrow,
    hv0] at this
  simp at this

end IsColumnLevel

end HandleCalculus.Calculus

end
