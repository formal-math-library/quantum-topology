/-
A connection that is not flat on the orbifold bundle on the product of two spheres.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Canon.Lemmas.InstantonFloer.ConeSpheres

/-!
# A connection along the axis on the product of two spheres

The differential of a height of the first sphere, times the axis of the half turn, is an orbifold
1-form with values in the adjoint bundle.  With it as connection the bundle
`ConeBundleSanity.spheres` becomes `ConeBundleSanity.twistedSpheres`, whose connection acts on
the sections across the axis.

## Main definitions

* `ConeBundleSanity.height`: a height on the Riemann sphere.
* `ConeBundleSanity.twistedSpheres`: the bundle with the connection `d height` along the axis.
-/

noncomputable section

namespace ConeBundleSanity

open Matrix InstantonFloer
open scoped ContDiff

/-- A height on the Riemann sphere, in the coordinate `b`. -/
def height (b : Bool) (a : ℂ) : ℝ :=
  if b then Complex.normSq a / (1 + Complex.normSq a) else 1 / (1 + Complex.normSq a)

/-- The height does not depend on the chart of the Riemann sphere. -/
theorem height_eq {b b' : Bool} {a a' : ℂ} (h : affine b a = affine b' a') :
    height b a = height b' a' := by
  obtain ⟨ha', hb⟩ := eq_change h
  rw [ha']
  rcases eq_or_ne b b' with rfl | hne
  · simp [change']
  · have ha : a ≠ 0 := hb.resolve_left hne
    have hn : Complex.normSq a ≠ 0 := fun e => ha (Complex.normSq_eq_zero.1 e)
    have hp : 1 + Complex.normSq a ≠ 0 := by linarith [Complex.normSq_nonneg a]
    cases b <;> cases b' <;> first | exact absurd rfl hne | skip
    all_goals
      simp only [height, change', if_neg hne, Complex.normSq_inv, ↓reduceIte, Bool.false_eq_true]
      field_simp
      rw [add_comm (Complex.normSq a) 1, div_self hp]

/-- The height is smooth in each chart. -/
theorem contDiff_height (b : Bool) : ContDiff ℝ ∞ fun r : Coord => height b (complexA r) := by
  have hd : ∀ r : Coord, (1 : ℝ) + Complex.normSq (complexA r) ≠ 0 := fun r => by
    linarith [Complex.normSq_nonneg (complexA r)]
  have hc : ContDiff ℝ ∞ fun r : Coord => Complex.normSq (complexA r) := by
    simp only [Complex.normSq_apply, complexA]
    fun_prop
  unfold height
  split_ifs
  · exact hc.div (contDiff_const.add hc) hd
  · exact contDiff_const.div (contDiff_const.add hc) hd

/-- The bundle on the two spheres with the connection `d height` along the axis. -/
def twistedSpheres : ConeBundle (OnePoint ℂ × OnePoint ℂ) surface :=
  { spheres with
    connection := fun (i : Bool × Bool) r μ =>
      partialDeriv μ (fun y => height i.1 (complexA y)) r • ![(0 : ℝ), 0, 1]
    contDiffOn_connection := fun i μ a => by
      refine ContDiff.contDiffOn ?_
      have h : ContDiff ℝ ∞ fun r => partialDeriv μ (fun y => height i.1 (complexA y)) r :=
        ((contDiff_height i.1).fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
      simp only [Pi.smul_apply, smul_eq_mul]
      exact h.mul contDiff_const
    exists_lift := fun i j x _ y _ h => by
      obtain ⟨U, φ, E, hE, hU, hxU, hφx, hφ, hall⟩ := exists_lift_frames h
      refine ⟨U, φ, fun _ => E, hU, hxU, Set.subset_univ _, hφx, Set.mapsTo_univ _ _, hφ,
        fun _ _ => contDiffOn_const, fun r hr => ⟨(hall r hr).1, (hall r hr).2.1,
          (hall r hr).2.2.1, (hall r hr).2.2.2, fun μ v => ?_⟩⟩
      have hd : DifferentiableAt ℝ φ r :=
        (hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
      have hg : DifferentiableAt ℝ (fun y => height j.1 (complexA y)) (φ r) :=
        ((contDiff_height j.1).differentiable (by simp)).differentiableAt
      have he : (fun y => height i.1 (complexA y)) =ᶠ[nhds r]
          (fun y => height j.1 (complexA y)) ∘ φ :=
        Filter.eventually_of_mem (hU.mem_nhds hr) fun q hq => height_eq (by
          have := congrArg Prod.fst (hall q hq).1
          simp only [chart, complexA_cover] at this
          exact this.symm)
      have key : ∑ ν, jacobian φ r ν μ * partialDeriv ν (fun y => height j.1 (complexA y)) (φ r) =
          partialDeriv μ (fun y => height i.1 (complexA y)) r := by
        simp only [partialDeriv, jacobian, of_apply, he.fderiv_eq, fderiv_comp r hg hd,
          ContinuousLinearMap.comp_apply]
        conv_rhs => rw [pi_eq_sum_univ' (fderiv ℝ φ r (Pi.single μ 1)), map_sum]
        simp
      simp only [smul_smul, ← Finset.sum_smul, key]
      rcases hE with rfl | rfl
      · simp [partialDeriv]
      · funext s
        fin_cases s <;> simp [partialDeriv, halfTurn, mulVec_diagonal, cross_apply] }

end ConeBundleSanity
