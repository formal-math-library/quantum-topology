/-
Velocities of representations read in a unitary representation of the group.
-/
import Canon.Lemmas.ChernSimons.Universal.RepresentationExists
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.FurtherProofs.ThetaMetric.Marking
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic

/-!
# Velocities of representations

## Main results

* `ThetaMetric.velocity_rep`: the velocity of `V ∘ φ` is the velocity of `φ`, read by the
  differential of `V`.
-/

noncomputable section

open Goldman LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace ThetaMetric

variable {g N : ℕ} {π G : Type*} [Group π] [Group G]
  {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ} {e : π ≃* SurfaceGroup g}

/-- The value of `V ∘ φ` at a word. -/
theorem holonomy_rep (φ : π →* G) (w : FreeGroup (Fin g × Fin 2)) :
    holonomy (rep V e φ) w = (V (φ (e.symm (FreeGroup.lift (pairGenerator g) w)))).1 := by
  have h : FreeGroup.lift (fun x => (rep V e φ).1 (some x)) =
      (V.comp (φ.comp e.symm.toMonoidHom)).comp (FreeGroup.lift (pairGenerator g)) :=
    FreeGroup.ext_hom _ _ fun x => by simp [rep]
  rw [holonomy, h]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The differential of `V` has skew-Hermitian values. -/
theorem star_repDeriv (hV : Continuous V) (X : E) :
    star (repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) X) =
      -repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) X := by
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := Module.Finite.trans ℂ _
  exact ChernSimons.Universal.star_eq_neg_of_unitary
    (hasFDerivAt_rep_param (continuous_subtype_val.comp hV)) (by rw [param_origin, map_one])
    (fun a => Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (V _).2).1) X

/-- The differential of `V` intertwines the adjoint action with conjugation. -/
theorem repDeriv_chartAd (hV : Continuous V) (k : G) (X : E) :
    repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) (chartAd 𝓘(ℝ, E) k X) =
      (V k).1 * repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) X *
        star (V k).1 := by
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := Module.Finite.trans ℂ _
  refine (LieGroup.repDeriv_chartAd (continuous_subtype_val.comp hV) k X).trans
    (congrArg _ (left_inv_eq_right_inv (a := (V k).1) ?_ ?_).symm)
  · exact Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (V k).2).1
  · exact congrArg Subtype.val ((map_mul V k k⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]))

/-- **The velocity of `V ∘ φ`.** -/
theorem velocity_rep (hV : Continuous V) {a : ℝ → π →* G} (ha : IsSmoothCurve 𝓘(ℝ, E) a)
    (w : FreeGroup (Fin g × Fin 2)) :
    velocity (fun t => rep V e (a t)) 0 1 w =
      repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V)
        (Goldman.velocity 𝓘(ℝ, E) a (e.symm (FreeGroup.lift (pairGenerator g) w))) := by
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := Module.Finite.trans ℂ _
  set γ := e.symm (FreeGroup.lift (pairGenerator g) w) with hγ
  set φ := (Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V
  have hd : HasFDerivAt (fun t => φ (a t γ)) _ 0 :=
    hasFDerivAt_rep_comp_right (E := E) (continuous_subtype_val.comp hV) (ha.contMDiffAt γ)
  have hu : φ (a 0 γ) * star (φ (a 0 γ)) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (V (a 0 γ)).2).1
  have hm : Matrix.of (fun i j => lineDeriv ℝ (fun s => holonomy (rep V e (a s)) w i j) 0 1) =
      repDeriv φ (rightLogDeriv 𝓘(ℝ, E) (fun t => a t γ) 0 1) * φ (a 0 γ) := by
    ext i j
    simp only [holonomy_rep, ← hγ]
    have hij := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hd i) j
    exact (hij.hasLineDerivAt (1 : ℝ)).lineDeriv
  rw [velocity, hm, holonomy_rep, velocity_eq_rightLogDeriv γ (ha.contMDiffAt γ)]
  exact (mul_assoc _ _ _).trans ((congrArg _ hu).trans (mul_one _))

end ThetaMetric
