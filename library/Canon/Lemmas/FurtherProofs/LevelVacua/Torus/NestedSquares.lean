/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Circles
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.NestedDiscs

/-!
# Squares of the sphere inside a large square

The square `(0, 1) × (0, 1)` with the stretch `16` is a disc of the sphere which contains the
squares `(a, a + 2 / 3) × (0, 1)` with the stretch `1`, for `0 ≤ a ≤ 1 / 3`.  So the sphere which
caps the large square is glued from the spheres which cap the two squares.

## Main definitions and results

* `LevelVacua.axisPoint`: the point of the large square over a colatitude.
* `LevelVacua.exists_nested_square`: the glueing of the two spheres.
* `LevelVacua.exists_numbering_meridianSphere`: the marked points of the sphere, numbered.
-/

open Set Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace LevelVacua

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point of the large square over the colatitude `π t`. -/
def axisPoint (t : ℝ) : E2 :=
  !₂[Real.tan ((t - 1 / 2) * Real.pi) / 32, 0]

/-- The colatitude of the point. -/
theorem squareChart_axisPoint {t : ℝ} (ht : t ∈ Ioo 0 1) :
    squareChart 0 1 16 (axisPoint t) = !₂[t, 1 / 2] := by
  have hπ := Real.pi_pos
  have h : Real.arctan (Real.tan ((t - 1 / 2) * Real.pi)) = (t - 1 / 2) * Real.pi :=
    Real.arctan_tan (by nlinarith [ht.1]) (by nlinarith [ht.2])
  ext i
  fin_cases i
  · have e : 2 * 16 * (Real.tan ((t - 1 / 2) * Real.pi) / 32) =
        Real.tan ((t - 1 / 2) * Real.pi) := by ring
    simp only [squareChart, axisPoint, Fin.zero_eta, Matrix.cons_val_zero, e, h]
    field_simp
    ring
  · simp [squareChart, axisPoint]

private theorem three_mul_arctan_le : 3 * Real.arctan (1 / 16) ≤ 2 * Real.arctan (1 / 8) := by
  have h1 : Real.arctan (1 / 16) + Real.arctan (1 / 16) = Real.arctan (32 / 255) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (1 / 16) + Real.arctan (32 / 255) = Real.arctan (767 / 4048) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h3 : Real.arctan (1 / 8) + Real.arctan (1 / 8) = Real.arctan (16 / 63) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h4 : Real.arctan (767 / 4048) ≤ Real.arctan (16 / 63) :=
    Real.arctan_mono (by norm_num)
  linarith

private theorem abs_tan_le {θ : ℝ} (hθ : |θ| ≤ Real.arctan 16) : |Real.tan θ| ≤ 16 := by
  have h1 := Real.arctan_lt_pi_div_two 16
  obtain ⟨h2, h3⟩ := abs_le.1 hθ
  have h : Real.arctan (Real.tan θ) = θ := Real.arctan_tan (by linarith) (by linarith)
  refine abs_le.2 ⟨?_, ?_⟩
  · refine Real.arctan_strictMono.le_iff_le.1 ?_
    rw [h, Real.arctan_neg]
    exact h2
  · refine Real.arctan_strictMono.le_iff_le.1 ?_
    rw [h]
    exact h3

private theorem pi_div_three_le : Real.pi / 3 ≤ Real.arctan 16 := by
  have h : Real.arctan (Real.tan (Real.pi / 3)) = Real.pi / 3 :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← h, Real.tan_pi_div_three]
  refine Real.arctan_mono (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)

private theorem norm_lt_of_abs {x : E2} (h0 : |x 0| ≤ 1 / 2) (h1 : |x 1| ≤ 1 / 4) : ‖x‖ < 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The points between the colatitudes `π / 6` and `5 π / 6` lie in the unit disc. -/
theorem axisPoint_mem {t : ℝ} (ht : t ∈ Icc (1 / 6) (5 / 6)) :
    ‖axisPoint t‖ < 1 ∧ axisPoint t 1 = 0 := by
  refine ⟨norm_lt_of_abs ?_ (by simp [axisPoint]), rfl⟩
  have h : |(t - 1 / 2) * Real.pi| ≤ Real.pi / 3 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have := abs_tan_le (h.trans pi_div_three_le)
  show |Real.tan ((t - 1 / 2) * Real.pi) / 32| ≤ 1 / 2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith

/-- **The ball of radius four of a smaller square lies in the unit disc of the large one.** -/
theorem exists_squareChart_eq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 3) {x : E2} (hx : ‖x‖ < 4) :
    ∃ z, ‖z‖ < 1 ∧ squareChart 0 1 16 z = squareChart a (a + 2 / 3) 1 x := by
  have hx0 : |x 0| < 4 := (PiLp.norm_apply_le x 0).trans_lt hx
  have hx1 : |x 1| < 4 := (PiLp.norm_apply_le x 1).trans_lt hx
  have hπ := Real.pi_pos
  set θ := (a - 1 / 6) * Real.pi + 2 / 3 * Real.arctan (2 * x 0) with hθ'
  have hθ : |θ| ≤ Real.arctan 16 := by
    have h1 : Real.arctan 16 = Real.pi / 2 - Real.arctan (1 / 16) := by
      rw [← Real.arctan_inv_of_pos (by norm_num)]
      norm_num
    have h2 : Real.arctan 8 = Real.pi / 2 - Real.arctan (1 / 8) := by
      rw [← Real.arctan_inv_of_pos (by norm_num)]
      norm_num
    have h3 : |Real.arctan (2 * x 0)| ≤ Real.arctan 8 := by
      rw [abs_le, ← Real.arctan_neg]
      rw [abs_lt] at hx0
      exact ⟨Real.arctan_mono (by linarith), Real.arctan_mono (by linarith)⟩
    have h4 := three_mul_arctan_le
    rw [abs_le] at h3 ⊢
    constructor <;> nlinarith
  have ht : Real.arctan (Real.tan θ) = θ := by
    have h1 := Real.arctan_lt_pi_div_two 16
    obtain ⟨h2, h3⟩ := abs_le.1 hθ
    exact Real.arctan_tan (by linarith) (by linarith)
  refine ⟨!₂[Real.tan θ / 32, x 1 / 16], norm_lt_of_abs ?_ ?_, ?_⟩
  · show |Real.tan θ / 32| ≤ 1 / 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [abs_tan_le hθ]
  · show |x 1 / 16| ≤ 1 / 4
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  · ext i
    fin_cases i
    · show 0 + (1 - 0) * (1 / 2 + Real.arctan (2 * 16 * (Real.tan θ / 32)) / Real.pi) =
        a + (a + 2 / 3 - a) * (1 / 2 + Real.arctan (2 * 1 * x 0) / Real.pi)
      rw [show 2 * 16 * (Real.tan θ / 32) = Real.tan θ by ring, ht, mul_one]
      simp only [θ]
      field_simp
      ring
    · show 1 / 2 - Real.arctan (16 * (x 1 / 16)) / Real.pi =
        1 / 2 - Real.arctan (1 * x 1) / Real.pi
      rw [mul_div_cancel₀ _ (by norm_num : (16 : ℝ) ≠ 0), one_mul]

/-- The first direction of a square on the sphere. -/
theorem exists_mfderiv_sphPt_eq {a b L : ℝ} (hab : a < b) (hL : 0 < L) (x : E2) :
    ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 2) (𝓡 2) (sphPt ∘ squareChart a b L) x (polar 1 0) : E2) =
      r • (mfderiv (𝓡 2) (𝓡 2) sphPt (squareChart a b L x) (polar 1 0) : E2) := by
  obtain ⟨D, hD, hDr, -⟩ := exists_mfderiv_squareChart hab hL x
  have h0 : (polar 1 0 : E2) ≠ 0 := fun h => by
    have := congrArg (fun v : E2 => v 0) h
    simp [MarkedSurface.polar] at this
  have hs : SameRay ℝ (polar 1 0 : E2) (D (polar 1 0)) :=
    ((ray_eq_iff (D.map_ne_zero_iff.2 h0) h0).1 hDr).symm
  obtain ⟨r, hr, e⟩ := hs.exists_pos_left h0 (D.map_ne_zero_iff.2 h0)
  refine ⟨r, hr, ?_⟩
  refine (mfderiv_comp_apply x (contMDiff_sphPt.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_squareChart hab hL x).1.mdifferentiableAt (by simp)) _).trans ?_
  refine (congrArg _ ((hD _).symm.trans e.symm)).trans ?_
  exact map_smul (mfderiv (𝓡 2) (𝓡 2) sphPt (squareChart a b L x)) r _

/-- **A square in the large square**: the sphere which caps the large square is glued from the
spheres which cap the two squares. -/
theorem exists_nested_square (κ : CapModel) {φ ψ : CapChart (meridianSphere ∅)}
    (hφ : ∀ x, φ.toFun x = sphPt (squareChart 0 1 16 x)) {a r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 3)
    (hψ : ∀ x, ψ.toFun x = sphPt (squareChart a (a + 2 / 3) 1 x)) (hr : r ∈ Icc (1 / 6) (5 / 6))
    (hr' : r ∉ Ioo a (a + 2 / 3)) {P P₃ : Finset E2}
    (hP : ∀ x, x ∈ P ↔ x = axisPoint (a + 1 / 3) ∨ x = axisPoint r)
    (hP₃ : ∀ x, x ∈ P₃ ↔ (x = axisPoint (a + 1 / 6) ∨ x = axisPoint (a + 1 / 2)) ∨ x = axisPoint r)
    {b : (κ.sphere P).points} (hb : b.1 = κ.opening (axisPoint (a + 1 / 3))) :
    ∃ (c : _) (K : ((κ.sphere P).union (κ.sphere innerPair)).Glueing (sumInl _ _ b)
        (sumInr _ _ (κ.point innerPair)) c (κ.sphere P₃)),
      K.collapse (standardPoint 1 0) = Sum.inl (standardPoint 1 0) ∧
      ∀ y ∉ φ.toFun '' Metric.sphere 0 1,
        Equiv.sumAssoc _ _ _ (Sum.map (φ.collapse κ) id (ψ.collapse κ y)) =
          Sum.map id K.collapse (φ.collapse κ y) := by
  have hab : a < a + 2 / 3 := by linarith
  have hax : ∀ {t : ℝ}, t ∈ Icc (1 / 6) (5 / 6) → φ.toFun (axisPoint t) = sphPt !₂[t, 1 / 2] :=
    fun ht => (hφ _).trans (congrArg sphPt (squareChart_axisPoint
      ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  -- a point of the small square and its coordinates in the large one
  have key : ∀ {x z : E2}, ‖x‖ < 4 → ‖z‖ < 1 → φ.toFun z = ψ.toFun x →
      squareChart 0 1 16 z = squareChart a (a + 2 / 3) 1 x := fun {x z} hx hz e => by
    obtain ⟨z', hz', h⟩ := exists_squareChart_eq ha ha' hx
    have : φ.toFun z' = φ.toFun z :=
      ((hφ _).trans ((congrArg sphPt h).trans (hψ x).symm)).trans e.symm
    exact φ.injOn (mem_ball_zero_iff.2 (hz'.trans (by norm_num)))
      (mem_ball_zero_iff.2 (hz.trans (by norm_num))) this ▸ h
  refine CapChart.exists_nested_glueing φ ψ κ (P₀ := {axisPoint r}) (z₀ := axisPoint (a + 1 / 3))
    ?_ ?_ (axisPoint_mem ⟨by linarith, by linarith⟩).1 ?_
    (fun x hx => (norm_lt_of_mem_innerPair hx).1) (fun x => (hP x).trans (by simp))
    (fun x => (hP₃ x).trans (or_congr ?_ (by simp))) ?_ hb
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, h⟩ := exists_squareChart_eq ha ha' (mem_ball_zero_iff.1 hx)
    exact ⟨z, mem_ball_zero_iff.2 hz, (hφ z).trans ((congrArg sphPt h).trans (hψ x).symm)⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.1 hx
    refine ⟨(axisPoint_mem hr).1, ?_⟩
    rintro ⟨x, hx, e⟩
    have := key (mem_ball_zero_iff.1 hx) (axisPoint_mem hr).1 e.symm
    rw [squareChart_axisPoint ⟨by linarith [hr.1], by linarith [hr.2]⟩] at this
    have h0 : r = squareChart a (a + 2 / 3) 1 x 0 := congrArg (fun v : E2 => v 0) this
    exact hr' (h0 ▸ (squareChart_mem hab 1 x).1)
  · refine (hax ⟨by linarith, by linarith⟩).trans (Eq.trans ?_ (hψ 0).symm)
    rw [squareChart_zero, show (a + (a + 2 / 3)) / 2 = a + 1 / 3 by ring]
  · have himg := image_innerPair a (a + 2 / 3)
    rw [show (3 * a + (a + 2 / 3)) / 4 = a + 1 / 6 by ring,
      show (a + 3 * (a + 2 / 3)) / 4 = a + 1 / 2 by ring] at himg
    have hψi : ∀ y ∈ innerPair, ψ.toFun y = sphPt !₂[squareChart a (a + 2 / 3) 1 y 0, 1 / 2] :=
      fun y hy => (hψ y).trans (congrArg sphPt
        (squareChart_of_mem_axis _ _ _ (norm_lt_of_mem_innerPair hy).2))
    have hi : ∀ t ∈ ({a + 1 / 6, a + 1 / 2} : Finset ℝ), t ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨by linarith, by linarith⟩
      · obtain rfl := Finset.mem_singleton.1 ht
        exact ⟨by linarith, by linarith⟩
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ ({a + 1 / 6, a + 1 / 2} : Finset ℝ), x = axisPoint t := by
        rcases hx with rfl | rfl
        exacts [⟨_, by simp, rfl⟩, ⟨_, by simp, rfl⟩]
      refine ⟨(axisPoint_mem (hi t ht)).1, ?_⟩
      rw [← himg] at ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨y, hy, (hax (hi _ (himg ▸ ht))).trans (hψi y hy).symm⟩
    · rintro ⟨hx, y, hy, e⟩
      have ht := himg ▸ Finset.mem_image_of_mem (fun x => squareChart a (a + 2 / 3) 1 x 0) hy
      have hx' : x = axisPoint (squareChart a (a + 2 / 3) 1 y 0) :=
        φ.injOn (mem_ball_zero_iff.2 (hx.trans (by norm_num)))
          (mem_ball_zero_iff.2 ((axisPoint_mem (hi _ ht)).1.trans (by norm_num)))
          (e.trans ((hψi y hy).trans (hax (hi _ ht)).symm))
      rcases Finset.mem_insert.1 ht with h | h
      · exact Or.inl (hx'.trans (congrArg axisPoint h))
      · exact Or.inr (hx'.trans (congrArg axisPoint (Finset.mem_singleton.1 h)))
  · intro x z hx hz e
    have h := key (hx.trans (by norm_num)) hz e
    obtain ⟨r₁, hr₁, e₁⟩ := exists_mfderiv_sphPt_eq one_pos (by norm_num : (0 : ℝ) < 16) z
    obtain ⟨r₂, hr₂, e₂⟩ := exists_mfderiv_sphPt_eq hab one_pos x
    rw [show φ.toFun = sphPt ∘ squareChart 0 1 16 from funext hφ,
      show ψ.toFun = sphPt ∘ squareChart a (a + 2 / 3) 1 from funext hψ]
    have hv : ∀ v : E2, r₂ • v = (r₂ / r₁) • r₁ • v := fun v => by
      rw [smul_smul, div_mul_cancel₀ _ hr₁.ne']
    refine ⟨r₂ / r₁, div_pos hr₂ hr₁, e₂.trans ((hv _).trans ?_)⟩
    exact congrArg (fun v : E2 => (r₂ / r₁) • v) (h ▸ e₁.symm)

/-- **The marked points of the sphere, numbered by their colatitudes.** -/
theorem exists_numbering_meridianSphere {M : Finset ℝ} {ι : Type} (τ : ι → ℝ)
    (hτ : Function.Injective τ) (h01 : ∀ k, τ k ∈ Icc 0 1)
    (hM : ∀ t, t ∈ range τ ↔ (t = 0 ∨ t = 1) ∨ t ∈ M) :
    ∃ w : ι ≃ (meridianSphere M).points, ∀ k, (w k).1 = sphPt !₂[τ k, 1 / 2] := by
  have h0 : sphPt !₂[0, 1 / 2] = north := sphPt_of_fst_eq_zero rfl
  have h1 : sphPt !₂[1, 1 / 2] = south := sphPt_of_fst_eq_one rfl
  have hm : ∀ k, sphPt !₂[τ k, 1 / 2] ∈ (meridianSphere M).points := fun k => by
    refine mem_points_meridianSphere.2 ?_
    rcases (hM _).1 (mem_range_self k) with (h | h) | h
    · exact Or.inl (Or.inl ((congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) h).trans h0))
    · exact Or.inl (Or.inr ((congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) h).trans h1))
    · exact Or.inr ⟨_, h, rfl⟩
  refine ⟨Equiv.ofBijective (fun k => ⟨_, hm k⟩) ⟨fun k k' e => hτ ?_, fun ⟨p, hp⟩ => ?_⟩,
    fun _ => rfl⟩
  · exact eq_of_sphPt_eq_sphPt (h01 k).1 (h01 k).2 (h01 k').1 (h01 k').2 (congrArg Subtype.val e)
  · obtain ⟨t, ht, e⟩ : ∃ t ∈ range τ, sphPt !₂[t, 1 / 2] = p := by
      rcases mem_points_meridianSphere.1 hp with (h | h) | ⟨t, ht, h⟩
      · exact ⟨0, (hM 0).2 (Or.inl (Or.inl rfl)), h0.trans h.symm⟩
      · exact ⟨1, (hM 1).2 (Or.inl (Or.inr rfl)), h1.trans h.symm⟩
      · exact ⟨t, (hM t).2 (Or.inr ht), h⟩
    obtain ⟨k, rfl⟩ := ht
    exact ⟨k, Subtype.ext e⟩

end LevelVacua

end
