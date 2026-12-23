/-
Lemmas only: boxes about a zero on a face in which the values grow along an axis.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Function
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBoxSides
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.SubsquareWalk

/-!
# Boxes about a zero on a face

About a zero of a placed sheet on a face there is a box, long along an axis of the face and narrow
across it, in which the values seen from the side of the region grow along the axis at a rate;
at its far end against the growth they are negative, away from zero.

## Main definitions

* `FloerLinks.Lattice.IsRimBox`

## Main results

* `FloerLinks.Lattice.IsInsertable.exists_rimBox`
* `FloerLinks.Lattice.IsRimBox.le_of_farEnd`
-/

noncomputable section

open Set Filter Topology Metric Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ C : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : ℝ × ℝ × ℝ → ℂ} {s : Square} {up : Bool} {x y : ℝ × ℝ × ℝ} {r : Plane}

/-- The extension to a cube of the region has values on the circle. -/
theorem IsCubeExtension.norm_eq_one (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hG : IsCubeExtension N g C G) (hC : SameRegion L.sheets c₀ C) (hy : y ∈ closedCube C) :
    ‖G y‖ = 1 :=
  closure_minimal (s := openCube C) (t := {x | ‖G x‖ = 1})
    (fun x hx => by
      rw [mem_ofPred_eq, hG.eqOn hx]
      exact hi.placed.norm_eq_one _
        (latticeSpace_mem_openRegion_of_mem_openCube hi.pos hi.regular.acute hC hx))
    (isClosed_eq hG.contDiff.continuous.norm continuous_const) (mem_closure_openCube hy)

/-- The sign of a face is one in size. -/
theorem Layout.abs_sideFactor (L : Layout) (s : Square) (up : Bool) :
    |L.sideFactor s up| = 1 := by
  unfold Layout.sideFactor
  split <;> simp

/-- A point is another moved along an axis if only that coordinate differs. -/
theorem eq_add_smul_axisUnit {x x' : ℝ × ℝ × ℝ} {r : Plane}
    (h : ∀ q, q ≠ r → pointCoord q x' = pointCoord q x) :
    x' = x + (pointCoord r x' - pointCoord r x) • axisUnit r := by
  have key : ∀ q, pointCoord q x' =
      pointCoord q (x + (pointCoord r x' - pointCoord r x) • axisUnit r) := fun q => by
    rw [pointCoord_add_axisUnit]
    by_cases hq : q = r
    · subst hq; simp
    · simp [h q hq, hq]
  exact Prod.ext (key .yz) (Prod.ext (key .xz) (key .xy))

/-- About the zero `y` of a map on the face `s`, the values `k * Im G` grow along `σ` times the
axis `r` at least at the rate `c` and change at most at the rate `Λ`, within `ρ` of the point;
the width `η` across the axis is small. -/
structure IsRimBox (s : Square) (k : ℝ) (G : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) (r : Plane)
    (ρ c σ Λ η : ℝ) : Prop where
  ne_plane : r ≠ s.plane
  mem : y ∈ s.carrier
  abs_factor : |k| = 1
  sign : σ = 1 ∨ σ = -1
  rate_pos : 0 < c
  lip_pos : 0 < Λ
  width_pos : 0 < η
  width_le : η ≤ ρ / 4
  lip_width : Λ * η ≤ c * ρ / 8
  le_one : ρ ≤ 1
  lo : (normalCoord r s.base : ℝ) + ρ ≤ pointCoord r y
  hi : pointCoord r y + ρ ≤ normalCoord r s.base + 1
  zero : (G y).im = 0
  re_pos : ∀ x, ‖x - y‖ ≤ ρ → 0 < (G x).re
  lip : ∀ x x', ‖x - y‖ ≤ ρ → ‖x' - y‖ ≤ ρ → |(G x').im - (G x).im| ≤ Λ * ‖x' - x‖
  grow : ∀ x t, ‖x - y‖ ≤ ρ → ‖x + t • axisUnit r - y‖ ≤ ρ → 0 ≤ σ * t →
    c * (σ * t) ≤ k * ((G (x + t • axisUnit r)).im - (G x).im)

/-- The half widths of the box: `ρ` along the axis and `η` across. -/
def rimWidths (r : Plane) (ρ η : ℝ) (q : Plane) : ℝ := if q = r then ρ else η

namespace IsRimBox

variable {k ρ c σ Λ η : ℝ} (h : IsRimBox s k G y r ρ c σ Λ η)
include h

/-- The width along the axis is positive. -/
theorem length_pos : 0 < ρ := by linarith [h.width_pos, h.width_le]

/-- The box is within `ρ` of the point. -/
theorem norm_sub_le (hx : InBox y (rimWidths r ρ η) x) : ‖x - y‖ ≤ ρ :=
  norm_sub_le_iff_inBox.2 fun q => (hx q).trans (by
    simp only [rimWidths]; split_ifs <;> linarith [h.width_le, h.width_pos])

/-- The points within `η` are in the box. -/
theorem inBox (hx : ‖x - y‖ ≤ η) : InBox y (rimWidths r ρ η) x := fun q =>
  (norm_sub_le_iff_inBox.1 hx q).trans (by
    simp only [rimWidths]; split_ifs <;> linarith [h.width_le, h.width_pos])

/-- **At the far end against the growth** the values are negative, away from zero. -/
theorem le_of_farEnd (hx : InBox y (rimWidths r ρ η) x)
    (hxr : σ * (pointCoord r x - pointCoord r y) ≤ -(ρ / 2)) :
    k * (G x).im ≤ -(3 * c * ρ / 8) := by
  set t := -(pointCoord r x - pointCoord r y) with ht
  have hx₀ : ‖x + t • axisUnit r - y‖ ≤ η := norm_sub_le_iff_inBox.2 fun q => by
    rw [pointCoord_add_axisUnit]
    have := hx q
    simp only [rimWidths] at this
    split_ifs at this ⊢ with hq
    · subst hq; rw [ht]; simp [h.width_pos.le]
    · simpa using this
  have hρ := h.length_pos
  have hst : ρ / 2 ≤ σ * t := by rw [ht, mul_neg]; linarith
  have h₁ := h.grow x t (h.norm_sub_le hx) (h.norm_sub_le (h.inBox hx₀)) (by linarith)
  have h₂ := h.lip y (x + t • axisUnit r) (by simp [hρ.le]) (h.norm_sub_le (h.inBox hx₀))
  rw [h.zero, sub_zero] at h₂
  have h₃ : k * (G (x + t • axisUnit r)).im ≤ |(G (x + t • axisUnit r)).im| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, h.abs_factor, one_mul]
  have h₄ : Λ * ‖x + t • axisUnit r - y‖ ≤ Λ * η := mul_le_mul_of_nonneg_left hx₀ h.lip_pos.le
  have h₅ : c * (ρ / 2) ≤ c * (σ * t) := mul_le_mul_of_nonneg_left hst h.rate_pos.le
  linarith [h.lip_width]

/-- Near the point there are points of the face where the values are negative. -/
theorem exists_neg {η' : ℝ} (hη' : 0 < η') :
    ∃ t : ℝ, |t| < η' ∧ k * (G (y + t • axisUnit r)).im < 0 := by
  have hpos := lt_min h.width_pos hη'
  have hσ1 : |σ| = 1 := by rcases h.sign with e | e <;> simp [e]
  have hσσ : σ * σ = 1 := by rcases h.sign with e | e <;> simp [e]
  set u := min η η' / 2 with hu
  have habs : |-σ * u| = u := by
    rw [abs_mul, abs_neg, hσ1, one_mul, abs_of_pos (half_pos hpos)]
  refine ⟨-σ * u, by rw [habs, hu]; linarith [min_le_right η η'], ?_⟩
  have hn : ‖y + (-σ * u) • axisUnit r - y‖ ≤ ρ := norm_sub_le_iff_inBox.2 fun q => by
    rw [pointCoord_add_axisUnit, add_sub_cancel_left]
    split_ifs
    · rw [habs, hu]; linarith [min_le_left η η', h.width_le, h.width_pos]
    · simp [h.length_pos.le]
  have h₁ := h.grow (y + (-σ * u) • axisUnit r) (σ * u) hn
    (by rw [add_assoc, ← add_smul, neg_mul, neg_add_cancel, zero_smul, add_zero]
        simp [h.length_pos.le])
    (by rw [← mul_assoc, hσσ, one_mul]; exact (half_pos hpos).le)
  have e : σ * (σ * u) = u := by rw [← mul_assoc, hσσ, one_mul]
  rw [add_assoc, ← add_smul, neg_mul, neg_add_cancel, zero_smul, add_zero, h.zero, zero_sub,
    mul_neg, e] at h₁
  rw [neg_mul]
  have h₂ : 0 < c * u := mul_pos h.rate_pos (half_pos hpos)
  linarith

end IsRimBox

/-- **About every zero on a face there is such a box.** -/
theorem IsInsertable.exists_rimBox (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) (hy : y ∈ s.carrier)
    (h1 : G y = 1) :
    ∃ r ρ c σ Λ η, IsRimBox s (L.sideFactor s up) G y r ρ c σ Λ η := by
  obtain ⟨r, hr, hD, hlo, hhi⟩ :=
    hi.placed.exists_faceAxis hi.pos hi.regular.acute hs hG hy h1
  have hbase : normalCoord r (s.cubeOn up) = normalCoord r s.base := by
    obtain ⟨b, p⟩ := s
    cases p <;> cases r <;> cases up <;> simp [normalCoord, Square.cubeOn, Plane.normal] at hr ⊢
  rw [hbase] at hlo hhi
  set k := L.sideFactor s up
  have hk1 : |k| = 1 := L.abs_sideFactor s up
  set F : ℝ × ℝ × ℝ → ℝ := fun x => (G x).im with hF
  have hFd : ContDiff ℝ ∞ F := Complex.imCLM.contDiff.comp hG.contDiff
  set D := fderiv ℝ F y (axisUnit r) with hDdef
  have hD0 : 0 < |D| := abs_pos.2 hD
  set σ : ℝ := if 0 ≤ k * D then 1 else -1 with hσ
  have hσ' : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
  have hσD : σ * (k * D) = |D| := by
    have : |D| = |k * D| := by rw [abs_mul, hk1, one_mul]
    rw [this, hσ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  obtain ⟨ρ, hρ, hsub⟩ : ∃ ρ > 0, closedBall y ρ ⊆
      {x | 0 < (G x).re ∧ ‖fderiv ℝ F x - fderiv ℝ F y‖ < |D| / 4} := by
    refine nhds_basis_closedBall.mem_iff.1 (IsOpen.mem_nhds ?_ ⟨by simp [h1], by simpa using hD0⟩)
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp hG.contDiff.continuous)).inter
      (isOpen_lt ((hFd.continuous_fderiv (by simp)).sub continuous_const).norm continuous_const)
  set ρ' := min (min ρ 1) (min (pointCoord r y - normalCoord r s.base)
    (normalCoord r s.base + 1 - pointCoord r y))
  have hρ'0 : 0 < ρ' := lt_min (lt_min hρ one_pos) (lt_min (by linarith) (by linarith))
  set Λ := ‖fderiv ℝ F y‖ + |D| / 4 + 1
  have hΛ : 0 < Λ := by positivity
  have hin : ∀ x, ‖x - y‖ ≤ ρ' → x ∈ closedBall y ρ := fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    exact hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have happ : ∀ x x', ‖x - y‖ ≤ ρ' → ‖x' - y‖ ≤ ρ' →
      |F x' - F x - fderiv ℝ F y (x' - x)| ≤ |D| / 4 * ‖x' - x‖ := fun x x' hx hx' =>
    (convex_closedBall y ρ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun _ _ => (hFd.differentiable (by simp)).differentiableAt) (fun z hz => (hsub hz).2.le)
      (hin x hx) (hin x' hx')
  refine ⟨r, ρ', |D| / 2, σ, Λ, min (ρ' / 4) (|D| / 2 * ρ' / 8 / Λ), hr, hy, hk1, hσ',
    half_pos hD0, hΛ, lt_min (by positivity) (by positivity), min_le_left _ _, ?_,
    (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, by simp [h1],
    fun x hx => (hsub (hin x hx)).1, fun x x' hx hx' => ?_, fun x t hx hx' ht => ?_⟩
  · rw [mul_comm, ← le_div_iff₀ hΛ]; exact min_le_right _ _
  · linarith [(min_le_right _ _ : ρ' ≤ _).trans (min_le_left _ _)]
  · linarith [(min_le_right _ _ : ρ' ≤ _).trans (min_le_right _ _)]
  · have h₁ := happ x x' hx hx'
    have h₂ := (fderiv ℝ F y).le_opNorm (x' - x)
    rw [Real.norm_eq_abs] at h₂
    have h₃ := abs_add_le (F x' - F x - fderiv ℝ F y (x' - x)) (fderiv ℝ F y (x' - x))
    rw [sub_add_cancel] at h₃
    change |F x' - F x| ≤ Λ * ‖x' - x‖
    simp only [Λ, add_mul]
    linarith [norm_nonneg (x' - x), one_mul ‖x' - x‖]
  · have h₁ := happ x (x + t • axisUnit r) hx hx'
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, ← hDdef, norm_smul] at h₁
    have hu : ‖axisUnit r‖ = 1 := by cases r <;> simp [axisUnit, directionVec, Prod.norm_def]
    have habs : |t| = σ * t := by
      rw [← abs_of_nonneg ht, abs_mul, (by rcases hσ' with e | e <;> simp [e] : |σ| = 1),
        one_mul]
    rw [hu, mul_one, Real.norm_eq_abs, habs] at h₁
    have h₂ := abs_mul k (F (x + t • axisUnit r) - F x - t * D)
    rw [hk1, one_mul] at h₂
    have h₃ := (neg_le_abs (k * (F (x + t • axisUnit r) - F x - t * D))).trans (h₂.trans_le h₁)
    have h₄ : k * (t * D) = σ * t * |D| := by
      rw [← hσD]
      rcases hσ' with e | e <;> rw [e] <;> ring
    change |D| / 2 * (σ * t) ≤ k * (F (x + t • axisUnit r) - F x)
    rw [mul_sub, h₄] at h₃
    linarith [mul_nonneg hD0.le ht]

end FloerLinks.Lattice

end
