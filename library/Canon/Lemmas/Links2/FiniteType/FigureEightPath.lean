/-
Paths in the figure-eight family of closed curves.
-/
import Canon.Lemmas.Clasper.FigureEight
import Canon.Lemmas.Clasper.SingularLink

/-!
# Paths in the figure-eight family

For a smooth function `u` of the time `t` the closed curves `(cos s, sin 2s, u(t) sin s)` are immersed.
They have a double point exactly at the zeros of `u`, and there the two strands pass through each other
transversally exactly if the zero is simple.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published2.FiniteType.FigureEightPath

/-- The closed curve `(cos s, sin 2s, u(t) sin s)` at the time `t`. -/
def path (u : ℝ → ℝ) (t : ℝ) : CurveParam 0 1 → EuclideanSpace ℝ (Fin 3) :=
  figureEightFamily fun _ => u t

variable {u : ℝ → ℝ} {t : ℝ} {x y : CurveParam 0 1}

/-- The family is smooth exactly if `u` is smooth. -/
theorem contMDiff_path_iff : (∀ j : Fin 1, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    fun p : ℝ × ℝ => path u p.1 (Sum.inr (j, p.2))) ↔ ContDiff ℝ ∞ u := by
  refine ⟨fun h => ?_, fun hu j => ?_⟩
  · have h₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun t : ℝ => (t, Real.pi / 2) :=
      contMDiff_id.prodMk contMDiff_const
    have h₁ := (h 0).comp h₀
    convert (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h₁.contDiff using 1
    funext t
    exact ((Vassiliev.figureEight_apply_two (u t) (Real.pi / 2)).trans
      (by rw [Real.sin_pi_div_two, mul_one])).symm
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => Vassiliev.figureEight (u p.1) p.2 :=
      (Vassiliev.contDiff_figureEight.comp ((hu.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h

/-- Parameters of the same point of the circle have the same image. -/
theorem path_eq_of_sameParam (h : SameParam x y) : path u t x = path u t y :=
  (figureEightFamily_eq_iff _ x y).2 (.inl h)

/-- Different points of the circle have the same image only at the zeros of `u`, and then they are the two
parameters of the double point of the figure-eight. -/
theorem path_eq_iff (h : ¬ SameParam x y) : path u t x = path u t y ↔ u t = 0 ∧
    ((SameParam x (figureEightA 0) ∧ SameParam y (figureEightB 0)) ∨
      (SameParam x (figureEightB 0) ∧ SameParam y (figureEightA 0))) := by
  rw [path, figureEightFamily_eq_iff, or_iff_right h]
  simp [Fin.exists_fin_one]

/-- The two parameters of the double point of the figure-eight are different points of the circle. -/
theorem not_sameParam_figureEight : ¬ SameParam (figureEightA 0) (figureEightB 0) := by
  rw [figureEightA, figureEightB, sameParam_inr_inr]
  rintro ⟨-, n, hn⟩
  have h : (2 * n + 1 : ℝ) * Real.pi = 0 := by linarith
  have h' : (2 * n + 1 : ℝ) = 0 := (mul_eq_zero.1 h).resolve_right Real.pi_ne_zero
  have : 2 * n + 1 = 0 := by exact_mod_cast h'
  omega

/-- The velocity with which a point of the curve moves in the course of time. -/
theorem velocity_path (hu : Differentiable ℝ u) (j : Fin 1) (s : ℝ) :
    Knot.velocity (𝓡 3) (fun t => path u t (Sum.inr (j, s))) t =
      !₂[0, 0, deriv u t * Real.sin s] := by
  have h₁ : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => path u t (Sum.inr (j, s))) t =
      fderiv ℝ (fun t => path u t (Sum.inr (j, s))) t := mfderiv_eq_fderiv
  have h₂ := ((Vassiliev.hasDerivAt_figureEight_left (u t) s).scomp t (hu t).hasDerivAt).deriv
  rw [Knot.velocity, h₁]
  refine fderiv_apply_one_eq_deriv.trans (h₂.trans ?_)
  ext i
  fin_cases i <;> simp

/-- Two vectors of the plane with a non-zero determinant and a vertical vector are linearly independent
exactly if the latter is not zero. -/
theorem linearIndependent_vertical {a b c d r : ℝ} (h : a * d - b * c ≠ 0) :
    LinearIndependent ℝ ![(!₂[a, b, 0] : EuclideanSpace ℝ (Fin 3)), !₂[c, d, 0], !₂[0, 0, r]] ↔
      r ≠ 0 := by
  refine ⟨?_, fun hr => ((Module.Basis.is_basis_iff_det
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2 (IsUnit.mk0 _ ?_)).1⟩
  · rintro h₁ rfl
    exact h₁.ne_zero 2 (by ext i; fin_cases i <;> rfl)
  · rw [det_basisFun_eq]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero h hr)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- At a double point the velocities of the strands and their relative velocity are linearly independent
exactly if the function `u` has a simple zero. -/
theorem linearIndependent_iff (hu : ContDiff ℝ ∞ u) (h : ¬ SameParam x y)
    (h' : path u t x = path u t y) :
    LinearIndependent ℝ ![velocity (𝓡 3) (path u t) x, velocity (𝓡 3) (path u t) y,
      Knot.velocity (𝓡 3) (fun s => path u s x) t - Knot.velocity (𝓡 3) (fun s => path u s y) t] ↔
      deriv u t ≠ 0 := by
  have hv : ∀ z w : CurveParam 0 1, SameParam z w →
      velocity (𝓡 3) (path u t) z = velocity (𝓡 3) (path u t) w := fun z w hzw =>
    velocity_eq_of_sameParam (fun _ _ => path_eq_of_sameParam)
      (fun _ => (Vassiliev.contDiff_figureEight_right (u t)).contMDiff) hzw
  have hw : ∀ z w : CurveParam 0 1, SameParam z w →
      (fun s => path u s z) = fun s => path u s w := fun z w hzw =>
    funext fun _ => path_eq_of_sameParam hzw
  have hA : velocity (𝓡 3) (path u t) (figureEightA 0) = !₂[-1, -2, 0] :=
    (velocity_figureEightFamily _ _ _).trans (Vassiliev.deriv_figureEight_pi_div_two _)
  have hB : velocity (𝓡 3) (path u t) (figureEightB 0) = !₂[1, -2, 0] :=
    (velocity_figureEightFamily _ _ _).trans (Vassiliev.deriv_figureEight_three_pi_div_two _)
  have hA' : Knot.velocity (𝓡 3) (fun s => path u s (figureEightA 0)) t = !₂[0, 0, deriv u t] :=
    (velocity_path (hu.differentiable (by simp)) _ _).trans (by rw [Real.sin_pi_div_two, mul_one])
  have hB' : Knot.velocity (𝓡 3) (fun s => path u s (figureEightB 0)) t = !₂[0, 0, -deriv u t] :=
    (velocity_path (hu.differentiable (by simp)) _ _).trans (by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two, mul_neg_one])
  have hsub (a b : ℝ) : (!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, b] = !₂[0, 0, a - b] := by
    ext i
    fin_cases i <;> simp
  rcases ((path_eq_iff h).1 h').2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hv _ _ hx, hv _ _ hy, hw _ _ hx, hw _ _ hy, hA, hB, hA', hB', hsub,
      linearIndependent_vertical (by norm_num), sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero_iff_left two_ne_zero
  · rw [hv _ _ hx, hv _ _ hy, hw _ _ hx, hw _ _ hy, hA, hB, hA', hB', hsub,
      linearIndependent_vertical (by norm_num), ← neg_add', neg_ne_zero, ← two_mul]
    exact mul_ne_zero_iff_left two_ne_zero

end Published2.FiniteType.FigureEightPath

end
