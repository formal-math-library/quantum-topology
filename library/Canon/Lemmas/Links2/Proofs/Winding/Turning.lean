/-
The turning of a path about a point and the official degree of a loop.
-/
import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.Lemmas.NormalSurfaces.SeifertClass.Turning

/-!
# Turning about a point

The turning `NormalSurfaces.SeifertClass.turning y γ` of the proofs is the change of the angle at
which a path `γ` is seen from a point `y` off it, in turns; the path may be open.  The official
degree `BraidGroup.loopDegree` is the winding number of a loop about `0`.  The turning of a loop is
its degree.  The turning of an open path is the angle between its ends, as seen from `y`, plus the
degree of the loop that the path forms with the way back along a logarithmic spiral.  For curves
that are not continuous or meet `y` the turning is zero.

## Main results

* `Published2.Links.Winding.turning_eq_loopDegree`: loops.
* `Published2.Links.Winding.turning_sub_turning`: paths with the same ends.
* `Published2.Links.Winding.turning_eq_arg_add_loopDegree`: all paths.
* `Published2.Links.Winding.turning_eq_zero`: the other curves.
-/

open BraidGroup NormalSurfaces.SeifertClass
open scoped unitInterval

namespace Published2.Links.Winding

variable {a b c : {z : ℂ // z ≠ 0}}

/-- A path of non-zero numbers moved by `y` has a logarithm as seen from `y`. -/
private theorem exists_log (y : ℂ) (γ : Path a b) :
    ∃ L : C(I, ℂ), ∀ t, y + γ t - y = Complex.exp (L t) :=
  exists_log_path (by fun_prop) fun t => by simpa using (γ t).2

/-- The turning is additive under composition of paths. -/
theorem turning_trans (y : ℂ) (γ : Path a b) (δ : Path b c) :
    turning y (fun t => y + γ.trans δ t) =
      turning y (fun t => y + γ t) + turning y fun t => y + δ t := by
  obtain ⟨L, hL⟩ := exists_log y (γ.trans δ)
  let l : C(I, I) := ⟨fun t => ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  let r : C(I, I) := ⟨fun t => ⟨(1 + t) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
    by fun_prop⟩
  have hl (t : I) : γ.trans δ (l t) = γ t := by
    rw [Path.trans_apply, dif_pos (show (l t : ℝ) ≤ 1 / 2 by
      show (t : ℝ) / 2 ≤ 1 / 2
      linarith [t.2.2])]
    exact congrArg γ (Subtype.ext (mul_div_cancel₀ (t : ℝ) two_ne_zero))
  have hr (t : I) : γ.trans δ (r t) = δ t := by
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have ht : t = 0 := Subtype.ext h0.symm
      have : r t = l 1 := Subtype.ext (by simp [r, l, ht])
      rw [this, hl, ht, γ.target, δ.source]
    · rw [Path.trans_apply, dif_neg (show ¬ (r t : ℝ) ≤ 1 / 2 by
        show ¬ (1 + (t : ℝ)) / 2 ≤ 1 / 2
        linarith)]
      exact congrArg δ (Subtype.ext (show 2 * ((1 + (t : ℝ)) / 2) - 1 = t by ring))
  rw [turning_eq L hL, turning_eq (L.comp l) fun t => by rw [← hl]; exact hL (l t),
    turning_eq (L.comp r) fun t => by rw [← hr]; exact hL (r t)]
  have h0 : l 0 = 0 := Subtype.ext (by simp [l])
  have h1 : r 1 = 1 := Subtype.ext (by simp [r])
  have hlr : l 1 = r 0 := Subtype.ext (by simp [r, l])
  simp only [ContinuousMap.comp_apply, h0, h1, hlr]
  ring

/-- The turning of the reversed path is the negative. -/
theorem turning_symm (y : ℂ) (γ : Path a b) :
    turning y (fun t => y + γ.symm t) = -turning y fun t => y + γ t := by
  obtain ⟨L, hL⟩ := exists_log y γ
  have h : ∀ t, y + γ.symm t - y = Complex.exp (L.comp ⟨σ, by fun_prop⟩ t) := fun t => hL (σ t)
  rw [turning_eq L hL, turning_eq _ h]
  simp
  ring

/-- **The turning of a loop is its official degree**: for a loop `γ` of non-zero numbers the turning
about a point `y` of the loop `y + γ` is the winding number `BraidGroup.loopDegree` of `γ`. -/
theorem turning_eq_loopDegree (y : ℂ) (γ : Path a a) :
    turning y (fun t => y + γ t) =
      (loopDegree a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  obtain ⟨L, hL⟩ := exists_log y γ
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by rw [← hL, ← hL, γ.source, γ.target])
  rw [turning_eq L hL, loopDegree_eq_ofAdd_of_exp_lift γ L (fun t => by rw [← hL]; ring) m
    (by rw [hm]; ring), hm]
  simp

/-- The turnings of two paths with the same ends differ by the official degree of the loop that runs
along the first and back along the second. -/
theorem turning_sub_turning (y : ℂ) (γ δ : Path a b) :
    turning y (fun t => y + γ t) - turning y (fun t => y + δ t) =
      (loopDegree a (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.trans δ.symm)))).toAdd := by
  rw [← turning_eq_loopDegree y, turning_trans, turning_symm, sub_eq_add_neg]

/-- The path from `a` to `b` along a logarithmic spiral, the short way round `0`. -/
noncomputable def spiral (a b : {z : ℂ // z ≠ 0}) : Path a b where
  toFun t := ⟨a * Complex.exp (t * Complex.log (b / a)), mul_ne_zero a.2 (Complex.exp_ne_zero _)⟩
  source' := by simp
  target' := Subtype.ext <| by
    simp [Complex.exp_log (div_ne_zero b.2 a.2), mul_div_cancel₀ _ a.2]

/-- The turning of the spiral is the angle between its ends. -/
theorem turning_spiral (y : ℂ) (a b : {z : ℂ // z ≠ 0}) :
    turning y (fun t => y + spiral a b t) = Complex.arg (b / a) / (2 * Real.pi) := by
  rw [turning_eq (⟨fun t => Complex.log a + t * Complex.log (b / a), by fun_prop⟩ : C(I, ℂ))
    fun t => by simp [spiral, Complex.exp_add, Complex.exp_log a.2]]
  simp [Complex.log_im]

/-- **The turning of a path** `γ` from `a` to `b` is the angle from `a` to `b`, between `-1/2` and
`1/2`, plus the official degree of the loop that runs along `γ` and back along the spiral. -/
theorem turning_eq_arg_add_loopDegree (y : ℂ) (γ : Path a b) :
    turning y (fun t => y + γ t) = Complex.arg (b / a) / (2 * Real.pi) +
      (loopDegree a (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.trans (spiral a b).symm)))).toAdd := by
  rw [← turning_sub_turning y, turning_spiral, add_sub_cancel]

/-- The turning of a curve that is not continuous or meets the point is zero. -/
theorem turning_eq_zero {y : ℂ} {γ : I → ℂ} (h : ¬ (Continuous γ ∧ ∀ t, γ t ≠ y)) :
    turning y γ = 0 := by
  refine dif_neg fun ⟨L, hL⟩ => h ⟨?_, fun t ht => ?_⟩
  · rw [show γ = fun t => Complex.exp (L t) + y from funext fun t => by rw [← hL, sub_add_cancel]]
    fun_prop
  · exact Complex.exp_ne_zero (L t) (by rw [← hL, ht, sub_self])

end Published2.Links.Winding
