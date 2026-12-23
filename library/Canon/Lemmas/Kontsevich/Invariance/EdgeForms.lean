/-
Signs, positions, slopes and chord forms of the points of a knot on the edges of a picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Signs and forms of the chords of a knot in terms of a picture

Let the picture `M` present the knot `K` with the critical parameters `s`. At a height `t` of the
edge `e`, the point of the knot on the arc of `e` has the sign of the direction of `e`, the
position `M.pos e t` and the slope `deriv (M.pos e) t`. Hence the signed form of the chord of two
edges at a common height is the product of the signs of the edges and of the form of the pair of
edges in the picture.

## Main statements

* `Picture.PresentsBy.sign_edgePoint`, `Picture.PresentsBy.planar_edgePoint`,
  `Picture.PresentsBy.slope_edgePoint`: the sign, the position and the slope of the point of an
  edge.
* `Picture.PresentsBy.sign_mul_sign_mul_chordForm_edgeChord`: the signed form of the chord of two
  edges.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A function with period `2π` has the same value at a parameter and at its representative in
`[0, 2π)`. -/
theorem apply_toIcoMod_two_pi {α : Type*} {g : ℝ → α} (hg : Function.Periodic g (2 * Real.pi))
    (x : ℝ) : g (toIcoMod Real.two_pi_pos 0 x) = g x := by
  rw [← self_sub_toIcoDiv_zsmul]
  exact hg.sub_zsmul_eq _

/-- The complex coordinate along a knot has period `2π`. -/
theorem periodic_planar (K : Knot3) :
    Function.Periodic (integral.planar K 0) (2 * Real.pi) := fun x => by
  change (⟨K 0 (x + 2 * Real.pi) 0, K 0 (x + 2 * Real.pi) 1⟩ : ℂ) = ⟨K 0 x 0, K 0 x 1⟩
  rw [K.periodic 0 x]

/-- The derivative of the complex coordinate along a knot has period `2π`. -/
theorem periodic_deriv_planar (K : Knot3) :
    Function.Periodic (deriv (integral.planar K 0)) (2 * Real.pi) := fun x => by
  have h : (fun y => integral.planar K 0 (y + 2 * Real.pi)) = integral.planar K 0 :=
    funext (periodic_planar K)
  rw [← deriv_comp_add_const, h]

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The derivative of the height at the point of an edge is its derivative at the parameter of
the point in the arc of the edge. -/
theorem deriv_height_edgePoint (K : Knot3) (s : Fin (M.c + 1) → ℝ) (e : Fin M.c) (t : ℝ) :
    deriv (K.height (edgePoint K s e t).1) (edgePoint K s e t).2 =
      deriv (K.height 0) (edgeParam K s e t) :=
  apply_toIcoMod_two_pi (periodic_deriv_height K) _

/-- The sign of the point of an edge at one of its heights is the direction of the edge. -/
theorem sign_edgePoint (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    integral.sign K (edgePoint K s e t) = if M.up e then 1 else -1 := by
  rw [integral.sign, deriv_height_edgePoint]
  cases he : M.up e
  · simp [hP.deriv_height_neg he (hP.edgeParam_mem ht)]
  · simp [(hP.deriv_height_pos he (hP.edgeParam_mem ht)).le]

/-- The complex coordinate of the point of an edge at one of its heights is the position of the
edge at that height. -/
theorem planar_edgePoint (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    integral.planar K (edgePoint K s e t).1 (edgePoint K s e t).2 = M.pos e t := by
  have h : integral.planar K (edgePoint K s e t).1 (edgePoint K s e t).2 =
      integral.planar K 0 (edgeParam K s e t) := apply_toIcoMod_two_pi (periodic_planar K) _
  rw [h, ← hP.pos e _ (hP.edgeParam_mem ht), hP.height_edgeParam ht]

/-- The slope of the knot at the point of an edge at one of its heights is the derivative of the
position of the edge at that height. -/
theorem slope_edgePoint (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    integral.slope K (edgePoint K s e t) = deriv (M.pos e) t := by
  have hx : edgeParam K s e t ∈ Ioo (s e.castSucc) (s e.succ) := hP.edgeParam_mem ht
  have hxt : K.height 0 (edgeParam K s e t) = t := hP.height_edgeParam ht
  have h0 : deriv (K.height 0) (edgeParam K s e t) ≠ 0 := hP.deriv_height_ne_zero hx
  have h1 : deriv (integral.planar K (edgePoint K s e t).1) (edgePoint K s e t).2 =
      deriv (integral.planar K 0) (edgeParam K s e t) :=
    apply_toIcoMod_two_pi (periodic_deriv_planar K) _
  have hpos : DifferentiableAt ℝ (M.pos e) (K.height 0 (edgeParam K s e t)) := by
    rw [hxt]
    exact ((hP.contDiffOn_pos e).contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (K.height 0) (edgeParam K s e t) :=
    ((K.contDiff_height 0).differentiable (by simp)).differentiableAt
  have h2 : deriv (integral.planar K 0) (edgeParam K s e t) =
      deriv (K.height 0) (edgeParam K s e t) • deriv (M.pos e) t := by
    have he : integral.planar K 0 =ᶠ[nhds (edgeParam K s e t)] M.pos e ∘ K.height 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hP.pos e y hy).symm
    rw [he.deriv_eq, deriv.scomp _ hpos hh, hxt]
  rw [integral.slope, h1, deriv_height_edgePoint, h2, Complex.real_smul,
    mul_div_cancel_left₀ _ (by exact_mod_cast h0)]

/-- The signed form of the chord joining the points of two edges is the signed form of the pair
of edges in the picture. -/
theorem sign_mul_sign_mul_chordForm_edgeChord (hP : M.PresentsBy K s)
    {e f : Fin M.c} {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    integral.sign K (edgeChord K s (e, f) t).1 * integral.sign K (edgeChord K s (e, f) t).2 *
        integral.chordForm K (edgeChord K s (e, f) t) =
      ((if M.up e then 1 else -1) * (if M.up f then 1 else -1)) * M.form (e, f) t := by
  have key : ∀ q : (Fin 1 × ℝ) × (Fin 1 × ℝ),
      q = (edgePoint K s e t, edgePoint K s f t) ∨ q = (edgePoint K s f t, edgePoint K s e t) →
      integral.sign K q.1 * integral.sign K q.2 * integral.chordForm K q =
        ((if M.up e then 1 else -1) * (if M.up f then 1 else -1)) * M.form (e, f) t := by
    rintro q (rfl | rfl)
    · simp only [integral.chordForm, Picture.form, hP.sign_edgePoint he, hP.sign_edgePoint hf,
        hP.planar_edgePoint he, hP.planar_edgePoint hf, hP.slope_edgePoint he,
        hP.slope_edgePoint hf]
    · simp only [integral.chordForm, Picture.form, hP.sign_edgePoint he, hP.sign_edgePoint hf,
        hP.planar_edgePoint he, hP.planar_edgePoint hf, hP.slope_edgePoint he,
        hP.slope_edgePoint hf]
      rw [← neg_sub (deriv (M.pos e) t), ← neg_sub (M.pos e t), neg_div_neg_eq]
      ring
  refine key _ ?_
  unfold edgeChord
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Picture.PresentsBy

end Invariance

end Kontsevich

end
