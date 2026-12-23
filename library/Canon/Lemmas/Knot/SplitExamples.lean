/-
Two explicit links in Euclidean three-space used to test split links.
-/
import Canon.Knot.Standard
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two test links: a sheared trivial link, and a Hopf link with a distant circle

* `Knot.parabolicShear`: the homeomorphism `(x, y, z) ↦ (x - 3 y², y, z)` of `ℝ³`.
* `Knot.shearedUnlink`: the image of the two-component trivial link under this shear.  Its two
  components are unlinked, but they are not separated by any plane: the segment between two points
  of the first component crosses the segment between two points of the second.
* `Knot.hopfWithCircle`: the Hopf link together with a third round circle far away from it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The shear `(x, y, z) ↦ (x - 3 y², y, z)` of `ℝ³`, a homeomorphism with inverse
`(x, y, z) ↦ (x + 3 y², y, z)`. -/
def parabolicShear : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0 - 3 * p 1 ^ 2, p 1, p 2]
  invFun p := !₂[p 0 + 3 * p 1 ^ 2, p 1, p 2]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem parabolicShear_apply (p : EuclideanSpace ℝ (Fin 3)) :
    parabolicShear p = !₂[p 0 - 3 * p 1 ^ 2, p 1, p 2] := rfl

/-- The shear is a smooth map. -/
theorem contDiff_parabolicShear : ContDiff ℝ ∞ parabolicShear := by
  rw [contDiff_euclidean]
  intro i
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    contDiff_euclidean.mp contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.mp contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.mp contDiff_id 2
  fin_cases i
  · exact h0.sub (contDiff_const.mul (h1.pow 2))
  · exact h1
  · exact h2

/-- The inverse of the shear is a smooth map. -/
theorem contDiff_parabolicShear_symm : ContDiff ℝ ∞ parabolicShear.symm := by
  rw [contDiff_euclidean]
  intro i
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    contDiff_euclidean.mp contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.mp contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.mp contDiff_id 2
  fin_cases i
  · exact h0.add (contDiff_const.mul (h1.pow 2))
  · exact h1
  · exact h2

/-- The differential of the shear is injective at every point. -/
theorem injective_fderiv_parabolicShear (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ parabolicShear x) := by
  have hf : DifferentiableAt ℝ parabolicShear x :=
    (contDiff_parabolicShear.differentiable (by simp)) x
  have hg : DifferentiableAt ℝ parabolicShear.symm (parabolicShear x) :=
    (contDiff_parabolicShear_symm.differentiable (by simp)) _
  have hcomp : (fderiv ℝ parabolicShear.symm (parabolicShear x)).comp
      (fderiv ℝ parabolicShear x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x hg hf]
    have : (parabolicShear.symm ∘ parabolicShear : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3)) = id := by
      funext p
      exact parabolicShear.symm_apply_apply p
    rw [this]
    exact fderiv_id
  intro v w hvw
  have h1 := congrArg (fun φ => φ v) hcomp
  have h2 := congrArg (fun φ => φ w) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hvw]

/-- The sheared trivial link: the image of the trivial link with two components under the shear
`(x, y, z) ↦ (x - 3 y², y, z)`.  Its components are
`t ↦ (cos t - 3 sin² t, sin t, 0)` and `t ↦ (3 + cos t - 3 sin² t, sin t, 0)`. -/
def shearedUnlink : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  (unlink 2).map parabolicShear contDiff_parabolicShear.contMDiff parabolicShear.injective
    (fun x => by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_parabolicShear x)

theorem shearedUnlink_apply (i : Fin 2) (t : ℝ) :
    shearedUnlink i t = parabolicShear (unlink 2 i t) := rfl

theorem unlink_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    unlink n i t = !₂[3 * ((i : ℕ) : ℝ) + Real.cos t, Real.sin t, 0] := rfl

/-- The point `(1, 0, 0)` lies on the first component of the sheared trivial link. -/
theorem shearedUnlink_zero_zero : shearedUnlink 0 0 = !₂[1, 0, 0] := by
  rw [shearedUnlink_apply, unlink_apply, parabolicShear_apply]
  ext i
  fin_cases i <;> simp

/-- The point `(-1, 0, 0)` lies on the first component of the sheared trivial link. -/
theorem shearedUnlink_zero_pi : shearedUnlink 0 Real.pi = !₂[-1, 0, 0] := by
  rw [shearedUnlink_apply, unlink_apply, parabolicShear_apply]
  ext i
  fin_cases i <;> simp

/-- The point `(0, 1, 0)` lies on the second component of the sheared trivial link. -/
theorem shearedUnlink_one_pi_div_two : shearedUnlink 1 (Real.pi / 2) = !₂[0, 1, 0] := by
  rw [shearedUnlink_apply, unlink_apply, parabolicShear_apply]
  ext i
  fin_cases i <;> simp

/-- The point `(0, -1, 0)` lies on the second component of the sheared trivial link. -/
theorem shearedUnlink_one_neg_pi_div_two : shearedUnlink 1 (-(Real.pi / 2)) = !₂[0, -1, 0] := by
  rw [shearedUnlink_apply, unlink_apply, parabolicShear_apply]
  ext i
  fin_cases i <;> simp

/-- No plane separates the two components of the sheared trivial link: a linear form `⟪v, ·⟫`
cannot be smaller than `c` on one component and larger than `c` on the other. -/
theorem shearedUnlink_not_separated (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i j : Fin 2)
    (hij : i ≠ j) (hi : ∀ t, inner ℝ v (shearedUnlink i t) < c)
    (hj : ∀ t, c < inner ℝ v (shearedUnlink j t)) : False := by
  have e1 : inner ℝ v (shearedUnlink 0 0) + inner ℝ v (shearedUnlink 0 Real.pi) = 0 := by
    rw [← inner_add_right, shearedUnlink_zero_zero, shearedUnlink_zero_pi]
    have : (!₂[1, 0, 0] + !₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext k
      fin_cases k <;> simp
    rw [this, inner_zero_right]
  have e2 : inner ℝ v (shearedUnlink 1 (Real.pi / 2)) +
      inner ℝ v (shearedUnlink 1 (-(Real.pi / 2))) = 0 := by
    rw [← inner_add_right, shearedUnlink_one_pi_div_two, shearedUnlink_one_neg_pi_div_two]
    have : (!₂[0, 1, 0] + !₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext k
      fin_cases k <;> simp
    rw [this, inner_zero_right]
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h1 := hi 0
    have h2 := hi Real.pi
    have h3 := hj (Real.pi / 2)
    have h4 := hj (-(Real.pi / 2))
    simp only [Fin.zero_eta, Fin.mk_one] at h1 h2 h3 h4
    linarith
  · have h1 := hj 0
    have h2 := hj Real.pi
    have h3 := hi (Real.pi / 2)
    have h4 := hi (-(Real.pi / 2))
    simp only [Fin.zero_eta, Fin.mk_one] at h1 h2 h3 h4
    linarith
  · exact hij rfl

/-! ### The Hopf link with a distant circle -/

/-- The three circles of the Hopf link with a distant circle: the two circles of the Hopf link,
`t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)`, and the circle `t ↦ (10 + cos t, sin t, 0)`. -/
def hopfWithCircleCurve (i : Fin 3) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![xyCircle 0, xzCircle 1, xyCircle 10] i

/-- The vertical unit circle centred at `(1, 0, 0)` and the horizontal unit circle centred at
`(10, 0, 0)` are disjoint. -/
theorem xzCircle_one_ne_xyCircle_ten (s t : ℝ) : xzCircle 1 s ≠ xyCircle 10 t := by
  intro h
  have h0 : 1 + Real.cos s = 10 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  linarith [Real.cos_le_one s, Real.neg_one_le_cos t]

/-- The three circles are pairwise disjoint, and each is injective modulo its period. -/
theorem hopfWithCircleCurve_injective {i j : Fin 3} {s t : ℝ}
    (h : hopfWithCircleCurve i s = hopfWithCircleCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, xyCircle_injective (c := 0) h⟩
  · exact absurd h (xyCircle_zero_ne_xzCircle_one s t)
  · have h2 := abs_sub_le_two_of_xyCircle_eq (c := 0) (d := 10) h
    norm_num at h2
  · exact absurd h.symm (xyCircle_zero_ne_xzCircle_one t s)
  · exact ⟨rfl, xzCircle_injective (c := 1) h⟩
  · exact absurd h (xzCircle_one_ne_xyCircle_ten s t)
  · have h2 := abs_sub_le_two_of_xyCircle_eq (c := 10) (d := 0) h
    norm_num at h2
  · exact absurd h.symm (xzCircle_one_ne_xyCircle_ten t s)
  · exact ⟨rfl, xyCircle_injective (c := 10) h⟩

/-- The Hopf link with a distant circle: the link with three components in `ℝ³` whose first two
components are the circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` of the Hopf
link and whose third component is the circle `t ↦ (10 + cos t, sin t, 0)`. -/
def hopfWithCircle : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff hopfWithCircleCurve
    (fun i => by
      fin_cases i
      · exact contDiff_xyCircle 0
      · exact contDiff_xzCircle 1
      · exact contDiff_xyCircle 10)
    (fun i => by
      fin_cases i
      · exact periodic_xyCircle 0
      · exact periodic_xzCircle 1
      · exact periodic_xyCircle 10)
    (fun i t => by
      fin_cases i
      · exact deriv_xyCircle_ne_zero 0 t
      · exact deriv_xzCircle_ne_zero 1 t
      · exact deriv_xyCircle_ne_zero 10 t)
    (fun _ _ _ _ h => hopfWithCircleCurve_injective h)

theorem hopfWithCircle_apply (i : Fin 3) (t : ℝ) :
    hopfWithCircle i t = hopfWithCircleCurve i t := rfl

theorem hopfLink_apply (i : Fin 2) (t : ℝ) : hopfLink i t = hopfCurve i t := rfl

/-- The first two components of the Hopf link with a distant circle form the Hopf link. -/
theorem hopfWithCircle_sublink :
    hopfWithCircle.sublink (Fin.castLEEmb (by norm_num : 2 ≤ 3)) = hopfLink := by
  refine Link.ext fun i t => ?_
  fin_cases i
  · change xyCircle 0 t = hopfCurve 0 t
    rw [hopfCurve_zero, unknotCurve_eq_xyCircle]
  · change xzCircle 1 t = hopfCurve 1 t
    rw [hopfCurve_one]

end Knot
