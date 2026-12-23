/-
Hyperbolic space in coordinates and its quotient by a translation, as complete structures.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two models of complete hyperbolic structures

* `Hyperbolic.CoordinateModels.euclideanStructure`: hyperbolic space itself, as a structure on
  `ℝ³` through the coordinates `(x, y, log t)`.
* `Hyperbolic.CoordinateModels.translationQuotient`: the quotient of hyperbolic space by the
  translation `z ↦ z + 1`.
-/

noncomputable section

namespace Hyperbolic.CoordinateModels

open UpperHalfSpace

/-- The coordinates `(x, y, log t)` on hyperbolic space. -/
def logChart (x : EuclideanSpace ℝ (Fin 3)) : UpperHalfSpace :=
  UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _)

def logChartHomeomorph : (EuclideanSpace ℝ (Fin 3)) ≃ₜ UpperHalfSpace where
  toFun := logChart
  invFun p := WithLp.toLp 2 ![p.z.re, p.z.im, Real.log p.t]
  left_inv x := by
    ext i
    fin_cases i <;> simp [logChart]
  right_inv p := by
    refine UpperHalfSpace.ext ?_ ?_
    · simp [logChart, Complex.re_add_im]
    · simp [logChart, Real.exp_log p.t_pos]
  continuous_toFun := continuous_mk_coordinates (f := fun x : (EuclideanSpace ℝ (Fin 3)) =>
    (((x 0 : ℂ) + x 1 * Complex.I), Real.exp (x 2))) (by fun_prop) fun _ => Real.exp_pos _
  continuous_invFun := by
    have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp hz
    · exact Complex.continuous_im.comp hz
    · exact ht.log fun p => p.t_pos.ne'

theorem orbitRel_bot (p q : UpperHalfSpace) :
    MulAction.orbitRel (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) UpperHalfSpace p q ↔
      p = q := by
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain rfl := Subgroup.mem_bot.1 hg
    rfl
  · rintro rfl
    exact MulAction.mem_orbit_self _

/-- The orbit space of the trivial group is hyperbolic space. -/
def botQuotient : UpperHalfSpace ≃ₜ MulAction.orbitRel.Quotient
    (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) UpperHalfSpace where
  toFun := Quotient.mk _
  invFun := Quotient.lift id fun p q h => (orbitRel_bot p q).1 h
  left_inv _ := rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := continuous_quotient_mk'
  continuous_invFun := continuous_id.quotient_lift _

/-- Hyperbolic space itself, on `ℝ³` through the coordinates `(x, y, log t)`. -/
def euclideanStructure : CompleteStructure (EuclideanSpace ℝ (Fin 3)) where
  Γ := ⊥
  free _ hg _ _ := Subgroup.mem_bot.1 hg
  properlyDiscontinuous _ _ := (Set.finite_singleton 1).subset fun _ hg => Subgroup.mem_bot.1 hg.1
  homeomorph := logChartHomeomorph.trans botQuotient

theorem euclideanStructure_proj_logChart (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanStructure.proj (logChart x) = x :=
  euclideanStructure.homeomorph.symm_apply_eq.2 rfl

/-- The quotient of hyperbolic space by the translation `z ↦ z + 1`. -/
def translationQuotient :
    CompleteStructure
      (MulAction.orbitRel.Quotient (Subgroup.zpowers (translation 1)) UpperHalfSpace) where
  Γ := Subgroup.zpowers (translation 1)
  free := fun _ hg p hp =>
    eq_one_of_mem_zpowers_translation_of_fixed (show (1 : ℂ).re ≠ 0 by simp) _ hg p hp
  properlyDiscontinuous :=
    finite_zpowers_translation_closedBall_inter (show (1 : ℂ).re ≠ 0 by simp)
  homeomorph := Homeomorph.refl _

end Hyperbolic.CoordinateModels
