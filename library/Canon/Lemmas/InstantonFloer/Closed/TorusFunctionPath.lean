/-
Paths of constant imaginary functions on the flat torus, moved by a real function of time.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# Paths of constant functions on the torus

For a smooth `f : ℝ → ℝ` the path `t ↦ (f t • i, 0)` of pairs on the flat torus has all
derivatives along the frame zero, and the derivatives in time are those of `f`.

* `InstantonFloer.Closed.timeDeriv_iterate_functionPath`: the derivatives in time.
* `InstantonFloer.Closed.norm_iteratedDeriv_functionPath_le`: the bound by the derivatives of `f`.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton (imUnit)

noncomputable section

namespace InstantonFloer.Closed

/-- All derivatives along the frame of a constant function on the torus have at most its norm. -/
theorem norm_iteratedDeriv_torusModel_const_le (w : List (Fin 3)) (p : ℍ[ℝ])
    (x : Manifold.FlatTorus 3) : ‖torusModel.iteratedDeriv w (fun _ => p) x‖ ≤ ‖p‖ := by
  suffices h : ∀ w, ∃ q : ℍ[ℝ], ‖q‖ ≤ ‖p‖ ∧ torusModel.iteratedDeriv w (fun _ => p) = fun _ => q by
    obtain ⟨q, hq, he⟩ := h w
    rw [he]
    exact hq
  intro w
  induction w with
  | nil => exact ⟨p, le_rfl, rfl⟩
  | cons c v ih =>
    obtain ⟨q, -, he⟩ := ih
    refine ⟨0, by simp, ?_⟩
    change torusModel.deriv c (torusModel.iteratedDeriv v fun _ => p) = _
    rw [he]
    exact funext (torusModel_deriv_const c q)

/-- The derivatives in time of `t ↦ (f t • i, 0)` are those of `f`. -/
theorem timeDeriv_iterate_functionPath {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    timeDeriv^[j] (fun t => ((fun _ => f t • imUnit 0), 0) :
        PairPath (Manifold.FlatTorus 3)) =
      fun t => ((fun _ => deriv^[j] f t • imUnit 0), 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · rw [Function.iterate_succ_apply']
      exact (((hf.iterate_deriv j).differentiable (by simp) t).hasDerivAt.smul_const _).deriv
    · simp [timeDeriv]

/-- A bound on the derivatives of `f` bounds all derivatives of `t ↦ (f t • i, 0)`. -/
theorem norm_iteratedDeriv_functionPath_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (w : List (Fin 3)) (t : ℝ) (x : Manifold.FlatTorus 3) {R : ℝ} (h : |deriv^[j] f t| ≤ R) :
    ‖torusModel.iteratedDeriv w (timeDeriv^[j] (fun t => ((fun _ => f t • imUnit 0), 0) :
        PairPath (Manifold.FlatTorus 3)) t).1 x‖ ≤ R ∧
      ∀ a, ‖torusModel.iteratedDeriv w ((timeDeriv^[j] (fun t => ((fun _ => f t • imUnit 0), 0) :
        PairPath (Manifold.FlatTorus 3)) t).2 a) x‖ ≤ R := by
  rw [timeDeriv_iterate_functionPath hf j]
  refine ⟨(norm_iteratedDeriv_torusModel_const_le w _ x).trans ?_,
    fun a => (norm_iteratedDeriv_torusModel_const_le w 0 x).trans ?_⟩
  · exact (((norm_smul (deriv^[j] f t) (imUnit 0)).trans
      (by rw [SingularInstanton.norm_imUnit, mul_one, Real.norm_eq_abs])).le).trans h
  · simpa using (abs_nonneg _).trans h

/-- The path `t ↦ (f t • i, 0)` is smooth and imaginary. -/
theorem contMDiff_functionPath {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Manifold.FlatTorus 3 => f p.1 • imUnit 0) :=
  ((hf.smul contDiff_const).contMDiff).comp contMDiff_fst

end InstantonFloer.Closed
