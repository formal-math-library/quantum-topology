/-
The model deformation of a cusp as a path of hyperbolic structures with developing pairs.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Lemmas.Hyperbolic.CuspDeformationPath

/-!
# The model deformation of a cusp as a path of developing pairs

Let `S` be a complete hyperbolic structure whose group consists of horizontal translations
`(z, t) ↦ (z + c, t)`, such as the model of a rank two cusp. The model deformations
`Hyperbolic.DevelopingPair.cuspDeformation hΓ w` and their collars
`Hyperbolic.DevelopingPair.cuspCollar hΓ w σ` depend continuously on the parameters, for the
topology on developing pairs of `Canon.Hyperbolic.DeformationSpace`.

* `Hyperbolic.DevelopingPair.continuous_cuspDeformation`: the model deformation depends
  continuously on `w`.
* `Hyperbolic.DevelopingPair.cuspDeformationPath hΓ w`: the path `s ↦ cuspDeformation hΓ (s w)`
  from the complete structure.
* `Hyperbolic.DevelopingPair.cuspCollarPath hΓ w`: a path from the complete structure to the
  collar of the model deformation, along which the holonomy is that of the model deformation.
-/

noncomputable section

namespace Hyperbolic

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The model deformation depends continuously on the parameter `w`. -/
theorem continuous_cuspDeformation : Continuous (cuspDeformation hΓ) :=
  continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_uncurry_cuspDev)

/-- The model deformation of a cusp as a path of developing pairs: at time `s` the model
deformation with parameter `s w`. It starts at the complete structure. -/
def cuspDeformationPath (w : ℂ) : Path S.developingPair (cuspDeformation hΓ w) where
  toFun s := cuspDeformation hΓ ((s : ℝ) * w)
  continuous_toFun := (continuous_cuspDeformation hΓ).comp (by fun_prop)
  source' := by simp [cuspDeformation_zero hΓ]
  target' := by simp

/-- The path of the model deformation at time `s`. -/
theorem cuspDeformationPath_apply (w : ℂ) (s : unitInterval) :
    cuspDeformationPath hΓ w s = cuspDeformation hΓ ((s : ℝ) * w) :=
  rfl

/-- The collar structure depends continuously on the parameters. -/
theorem continuous_cuspCollar :
    Continuous fun q : ℂ × ℝ => cuspCollar hΓ q.1 q.2 := by
  have h2 : Continuous fun x : (ℂ × ℝ) × UpperHalfSpace => ((x.1.2, x.2) : ℝ × UpperHalfSpace) :=
    Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd
  have h3 : Continuous fun x : (ℂ × ℝ) × UpperHalfSpace => UpperHalfSpace.squeeze x.1.2 x.2 :=
    UpperHalfSpace.continuous_uncurry_squeeze.comp h2
  have h1 : Continuous fun x : (ℂ × ℝ) × UpperHalfSpace =>
      ((x.1.1, UpperHalfSpace.squeeze x.1.2 x.2) : ℂ × UpperHalfSpace) :=
    Continuous.prodMk (continuous_fst.comp continuous_fst) h3
  have h := continuous_uncurry_cuspDev.comp h1
  exact continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ h)

/-- The collar of the model deformation as a path of developing pairs: at time `s` the model
deformation with parameter `s w`, restricted to the part of the cusp below the height `1 / s`.
It starts at the complete structure and has, at each time, the holonomy of the model
deformation. -/
def cuspCollarPath (w : ℂ) : Path S.developingPair (cuspCollar hΓ w 1) where
  toFun s := cuspCollar hΓ ((s : ℝ) * w) s
  continuous_toFun := by
    have h : Continuous fun s : unitInterval => ((((s : ℝ) : ℂ) * w, (s : ℝ)) : ℂ × ℝ) := by
      fun_prop
    have h2 := (continuous_cuspCollar hΓ).comp h
    exact h2
  source' := by
    show cuspCollar hΓ (((0 : ℝ) : ℂ) * w) 0 = S.developingPair
    rw [Complex.ofReal_zero, zero_mul, cuspCollar_zero, cuspDeformation_zero]
  target' := by
    show cuspCollar hΓ (((1 : ℝ) : ℂ) * w) 1 = cuspCollar hΓ w 1
    rw [Complex.ofReal_one, one_mul]

/-- The collar path at time `s`. -/
theorem cuspCollarPath_apply (w : ℂ) (s : unitInterval) :
    cuspCollarPath hΓ w s = cuspCollar hΓ ((s : ℝ) * w) s :=
  rfl

end DevelopingPair

end Hyperbolic

end
