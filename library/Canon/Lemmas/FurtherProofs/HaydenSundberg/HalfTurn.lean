/-
Links near paths after a half turn of three-space.
-/
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.NearPath

/-!
# Half turns

A link that is near a family of paths after the half turn about the first axis is isotopic to the
links near the paths themselves, as the half turn is the end of a rotation.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.axisTurn`: the rotations about the first axis.
* `FurtherProofs.HaydenSundberg.nearIso_of_halfTurn`
* `FurtherProofs.HaydenSundberg.polygonLoop_halfTurn`
-/

noncomputable section

open Knot Set
open scoped ContDiff InnerProductSpace Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The rotation by the angle `θ` about the first axis. -/
def axisTurn (θ : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, Real.cos θ * x 1 - Real.sin θ * x 2,
        Real.sin θ * x 1 + Real.cos θ * x 2]
      map_add' := fun x y => by
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := fun a x => by
        ext k
        fin_cases k <;> simp <;> ring }

theorem axisTurn_apply (θ : ℝ) (x : E3) : axisTurn θ x =
    !₂[x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2] := rfl

/-- The half turn changes the signs of the last two coordinates. -/
theorem axisTurn_pi (x : E3) : axisTurn Real.pi x = !₂[x 0, -x 1, -x 2] := by
  simp [axisTurn_apply]

theorem injective_axisTurn (θ : ℝ) : Function.Injective (axisTurn θ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h0 := congrArg (fun y : E3 => y 0) hx
  have h1 := congrArg (fun y : E3 => y 1) hx
  have h2 := congrArg (fun y : E3 => y 2) hx
  simp only [axisTurn_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hs := Real.sin_sq_add_cos_sq θ
  ext k
  fin_cases k
  · exact h0
  · show x 1 = 0
    linear_combination -x 1 * hs + Real.cos θ * h1 + Real.sin θ * h2
  · show x 2 = 0
    linear_combination -x 2 * hs - Real.sin θ * h1 + Real.cos θ * h2

/-- The half turn is symmetric. -/
theorem inner_axisTurn_pi (x y : E3) :
    ⟪axisTurn Real.pi x, y⟫_ℝ = ⟪x, axisTurn Real.pi y⟫_ℝ := by
  simp [axisTurn_pi, PiLp.inner_apply, Fin.sum_univ_three]

variable {n : ℕ}

/-- A link is isotopic to its half turns. -/
theorem isotopicB_halfTurn {L L' : Link 𝓘(ℝ, E3) E3 n}
    (h : ∀ i t, L' i t = axisTurn Real.pi (L i t)) : L.IsotopicB L' := by
  refine Link.isotopic_of_linearFamily L L L' (fun u => axisTurn (u * Real.pi)) (fun _ => 0) ?_
    contDiff_const (fun u _ => injective_axisTurn _) (fun i t => ?_) fun i t => by simp [h]
  · simp only [axisTurn_apply]
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  · rw [zero_mul, add_zero]
    ext k
    fin_cases k <;> simp [axisTurn_apply]

/-- **Links near paths after the half turn.** -/
theorem nearIso_of_halfTurn {p : Fin n → ℝ → E3} {L : Link 𝓘(ℝ, E3) E3 n}
    (h : NearIso (fun i t => axisTurn Real.pi (p i t)) L) : NearIso p L := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  refine ⟨ρ, hρ, ε, hε, fun L' hL' => ?_⟩
  let M := L'.mapAffine (axisTurn Real.pi) (injective_axisTurn _) 0
  have hM : ∀ i t, M i t = axisTurn Real.pi (L' i t) := fun i t => by simp [M]
  refine (isotopicB_halfTurn hM).trans (H M ⟨fun i t => ?_, fun i x w m hm hmono => ?_⟩)
  · have hn : ∀ y : E3, ‖axisTurn Real.pi y‖ = ‖y‖ := fun y => by
      simp [axisTurn_pi, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [hM, ← map_sub, hn]
    exact hL'.1 i t
  · have h1 := hL'.2 i x (axisTurn Real.pi w) m hm fun a b ha hab hb => by
      rw [← inner_axisTurn_pi, map_sub]
      exact hmono a b ha hab hb
    have hd := (axisTurn Real.pi).hasFDerivAt.comp_hasDerivAt x
      ((((L'.contDiff i).differentiable (by simp)) x).hasDerivAt)
    rw [show (M i : ℝ → E3) = axisTurn Real.pi ∘ L' i from funext (hM i), hd.deriv,
      inner_axisTurn_pi]
    exact h1

/-- The half turn of a closed polygon. -/
theorem polygonLoop_halfTurn {m : ℕ} (w : Fin (m + 1) → E3) (θ : ℝ) :
    Diagram.polygonLoop (fun r => axisTurn Real.pi (w r)) θ =
      axisTurn Real.pi (Diagram.polygonLoop w θ) := by
  simp only [Diagram.polygonLoop, Diagram.polygonRun_eq, AffineMap.lineMap_apply_module, map_add,
    map_smul]

end FurtherProofs.HaydenSundberg

end
