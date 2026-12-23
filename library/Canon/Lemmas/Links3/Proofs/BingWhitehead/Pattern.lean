import Canon.Lemmas.DecompositionSpace.BingWhitehead.Patterns
import Canon.Lemmas.Links3.BingWhitehead.Pattern

/-!
# The images of the models of Bing and Whitehead doubles

The proofs on Bing–Whitehead towers parametrise the components of a Bing double and the Whitehead
doubles by embeddings of the solid torus in itself. The images of these embeddings are the official
solid tori. The solid torus of the proofs is `D² × ℝ/ℤ`, and the official one is `S¹ × D²`.

## Main definitions and results

* `torusHomeomorph`: the identification of the two solid tori.
* `image_range_bingComponent`, `image_range_whiteheadComponent`: the doubles. The signs of the
  clasps are opposite in the two lists of Whitehead doubles.
* `image_range_ramifiedBing`, `image_range_ramifiedWhitehead`: the ramified doubles.
-/

open BingWhitehead Metric Real Set

noncomputable section

namespace Published3.Links.BingWhiteheadPattern

/-- The solid torus `D² × ℝ/ℤ` is `S¹ × D²`, with the point `exp (2 π i t)` of the circle for the
class of `t`. -/
def torusHomeomorph : _root_.BingWhitehead.SolidTorus ℂ ≃ₜ Circle × closedBall (0 : ℂ) 1 :=
  ((Homeomorph.refl _).prodCongr (AddCircle.homeomorphCircle one_ne_zero)).trans
    (Homeomorph.prodComm _ _)

/-- The identification in coordinates. -/
theorem torusHomeomorph_mk (x : closedBall (0 : ℂ) 1) (t : ℝ) :
    torusHomeomorph (x, (t : UnitAddCircle)) = (Circle.exp (2 * π * t), x) := by
  refine Prod.ext ?_ rfl
  change AddCircle.homeomorphCircle one_ne_zero (t : UnitAddCircle) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The size of a point in the plane of a band is the official level function. -/
theorem gauge_eq (u v p t : ℝ) :
    Band.gauge u v (p, t) = BingWhitehead.level ((u + v) / 2) ((v - u) / 2) p t := by
  rw [Band.gauge, BingWhitehead.level]
  congr 1
  rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [abs_eq_max_neg, ← max_sub_sub_right]
  congr 1 <;> ring

/-- The image of a band is the set of the points near the boundary of a rectangle. -/
theorem image_range_band {u v : ℝ} (huv : 1 / 2 ≤ v - u) (ω : Circle) (s : ℝ) :
    torusHomeomorph '' range (band u v ω s) = {x | ∃ t : ℝ, x.1 = Circle.exp (2 * π * t) ∧
      ((bandTurn ω s t)⁻¹ * x.2, t) ∈ BingWhitehead.ring ((u + v) / 2) ((v - u) / 2)} := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨t, ht, hp⟩ := exists_param p
    obtain ⟨h1, h2⟩ := band_apply (u := u) (v := v) ω s p.1 (Ico_subset_Icc_self ht)
    have h3 : torusHomeomorph (band u v ω s p) =
        (Circle.exp (2 * π * (bandLift u v p.1 t).2), (band u v ω s (p.1, t)).1) := by
      rw [← torusHomeomorph_mk, ← h2, ← hp]
    have hr := (bandRadius_mem (mem_closedBall_zero_iff.1 p.1.2)).1
    have h4 : BingWhitehead.level ((u + v) / 2) ((v - u) / 2) (bandLift u v p.1 t).1.re
        (bandLift u v p.1 t).2 = bandRadius p.1 :=
      (gauge_eq ..).symm.trans (Band.gauge_plane huv (by linarith))
    refine ⟨(bandLift u v p.1 t).2, by rw [h3], ?_⟩
    rw [h3, h1, inv_mul_cancel_left₀ (bandTurn_ne_zero _ _ _), BingWhitehead.mem_ring, h4]
    have h5 := Complex.sq_norm_sub_sq_re (p.1 : ℂ)
    have h6 := mem_closedBall_zero_iff.1 p.1.2
    simp only [bandRadius, bandLift]
    nlinarith [norm_nonneg (p.1 : ℂ)]
  · rintro ⟨t, h1, h2⟩
    set w : ℂ := (bandTurn ω s t)⁻¹ * x.2
    obtain ⟨⟨h3, -⟩, -⟩ := BingWhitehead.level_mem_of_mem_ring h2
    rw [← gauge_eq] at h3
    rw [BingWhitehead.mem_ring, ← gauge_eq] at h2
    obtain ⟨τ, hτ, h4⟩ := Band.exists_plane_eq huv (w.re, t) (by linarith)
    set g := Band.gauge u v (w.re, t)
    set z : ℂ := ⟨16 * (g - 1 / 4), 16 * w.im⟩
    have hz : ‖z‖ ≤ 1 := by
      refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have h5 : bandRadius z = g := by
      simp only [bandRadius, z]
      ring
    have h6 : bandLift u v z τ = (w, t) := by
      simp only [bandLift, h5, h4]
      refine Prod.ext (Complex.ext rfl ?_) rfl
      simp only [z]
      ring
    obtain ⟨h7, h8⟩ := band_apply (u := u) (v := v) ω s ⟨z, mem_closedBall_zero_iff.2 hz⟩ hτ
    refine ⟨_, ⟨(⟨z, mem_closedBall_zero_iff.2 hz⟩, (τ : UnitAddCircle)), rfl⟩, ?_⟩
    rw [← Prod.mk.eta (p := band u v ω s _), h8, h6, torusHomeomorph_mk]
    refine Prod.ext h1.symm (Subtype.ext ?_)
    rw [h7, h6]
    exact mul_inv_cancel_left₀ (bandTurn_ne_zero _ _ _) _

/-- The images of the components of the Bing double are the official solid tori. -/
theorem image_range_bingComponent (j : Fin 2) :
    torusHomeomorph '' range (bingComponent (finTwoEquiv j)) = BingWhitehead.bingTorus j := by
  fin_cases j
  · refine (image_range_band (by norm_num) _ _).trans (ext fun x => exists_congr fun t => ?_)
    norm_num [bandTurn]
  · refine (image_range_band (by norm_num) _ _).trans (ext fun x => exists_congr fun t => ?_)
    norm_num [bandTurn, coe_quarter]

/-- The images of the Whitehead doubles are the official ones with the opposite signs. -/
theorem image_range_whiteheadComponent (b : Bool) :
    torusHomeomorph '' range (whiteheadComponent b) = BingWhitehead.whiteheadTorus (!b) := by
  cases b <;>
  · refine (image_range_band (by norm_num) _ _).trans (ext fun x => exists_congr fun t => ?_)
    norm_num [bandTurn, Complex.exp_neg]

/-- The parallel copies are the official ones. -/
theorem image_range_parallel_comp {n : ℕ} (j : Fin n)
    (c : C(_root_.BingWhitehead.SolidTorus ℂ, _root_.BingWhitehead.SolidTorus ℂ)) :
    torusHomeomorph '' range ((parallel n j).comp c) =
      BingWhitehead.parallelCopy n j (torusHomeomorph '' range c) := by
  have h (p) : torusHomeomorph (parallel n j p) =
      BingWhitehead.copyMap n j (torusHomeomorph p) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (((2 * (j : ℝ) + 1) / n - 1 : ℝ) + (p.1 : ℂ) / (2 * n : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [BingWhitehead.parallelCopy_eq, ContinuousMap.coe_comp, range_comp, image_image, image_image]
  exact image_congr fun p _ => h p

/-- The images of the components of a ramified Bing double are the official solid tori. -/
theorem image_range_ramifiedBing (n : ℕ) (i : Fin n × Fin 2) :
    torusHomeomorph '' range (_root_.BingWhitehead.ramifiedBing n (i.1, finTwoEquiv i.2)) =
      BingWhitehead.ramifiedBing n i := by
  rw [BingWhitehead.ramifiedBing, ← image_range_bingComponent, ← image_range_parallel_comp]
  rfl

/-- The images of the components of a ramified Whitehead double are the official solid tori for the
opposite signs. -/
theorem image_range_ramifiedWhitehead {n : ℕ} (σ : Fin n → Bool) (j : Fin n) :
    torusHomeomorph '' range (_root_.BingWhitehead.ramifiedWhitehead σ j) =
      BingWhitehead.ramifiedWhitehead (fun i => !σ i) j := by
  rw [BingWhitehead.ramifiedWhitehead, ← image_range_whiteheadComponent,
    ← image_range_parallel_comp]
  rfl

end Published3.Links.BingWhiteheadPattern
