/-
The lifted holonomy of the model deformation of a cusp.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.CuspDeformationPaths
import Mathlib.Topology.Instances.Matrix

/-!
# The lifted holonomy of the model deformation of a cusp

Let `Γ` be a group of horizontal translations of the upper half-space. In the model deformation
with parameter `w` the translation by `c` has holonomy the Möbius transformation of the matrix
`cuspHolMatrix w c` of `SL(2, ℂ)`.

* `Hyperbolic.cuspHolSL hΓ w`: the homomorphism from `Γ` to `SL(2, ℂ)` that sends the translation
  by `c` to `cuspHolMatrix w c`, a lift of the holonomy `cuspHol hΓ w`; it depends continuously
  on `w`, and the trace of the image of the translation by `c` is
  `exp (w c / 2) + exp (-(w c / 2))`.
* `Hyperbolic.cuspParameter dev`: the parameter `w` read off from the developing map of the
  model deformation, a continuous function of the hyperbolic structure.
-/

open Complex Matrix Topology

noncomputable section

namespace Hyperbolic

/-! ### The lifted holonomy of the model deformation -/

/-- The trace of the holonomy matrix of the translation by `c` in the model deformation with
parameter `w`. -/
theorem trace_cuspHolMatrix (w c : ℂ) :
    (cuspHolMatrix w c : Matrix (Fin 2) (Fin 2) ℂ).trace =
      exp (w * c / 2) + exp (-(w * c / 2)) :=
  trace_affineMatrix _ _

/-- The holonomy matrix of the translation by `c` depends continuously on the parameter `w`. -/
theorem continuous_cuspHolMatrix (c : ℂ) : Continuous fun w : ℂ => cuspHolMatrix w c := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  exact continuous_iff_continuousAt.2 fun w => (analyticAt_cuspHolMatrix c w i j).continuousAt

/-- The lifted holonomy of the model deformation with parameter `w` on a group `Γ` of horizontal
translations: the translation by `c` is sent to the matrix `cuspHolMatrix w c` of `SL(2, ℂ)`. -/
def cuspHolSL {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) : Γ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun γ := cuspHolMatrix w (shiftOf γ)
  map_one' := by
    have h : shiftOf ((1 : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 0 := rfl
    rw [h, cuspHolMatrix_zero_right]
  map_mul' γ γ' := by
    obtain ⟨c, hc⟩ := hΓ γ γ.2
    obtain ⟨c', hc'⟩ := hΓ γ' γ'.2
    have h : shiftOf ((γ * γ' : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = c + c' := by
      refine shiftOf_eq fun p => ?_
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hc', hc]
      exact UpperHalfSpace.ext (by simp only [UpperHalfSpace.mk_z]; ring) rfl
    rw [h, shiftOf_eq hc, shiftOf_eq hc', cuspHolMatrix_add]

/-- The lifted holonomy of the translation by `c`. -/
theorem cuspHolSL_apply {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) (γ : Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    cuspHolSL hΓ w γ = cuspHolMatrix w c := by
  show cuspHolMatrix w (shiftOf γ) = _
  rw [shiftOf_eq hc]

/-- The Möbius transformation of the lifted holonomy is the holonomy of the model deformation. -/
theorem moebius_cuspHolSL {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) (γ : Γ) : moebius (cuspHolSL hΓ w γ) = cuspHol hΓ w γ :=
  rfl

/-- The lifted holonomy of each translation depends continuously on the parameter. -/
theorem continuous_cuspHolSL {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (γ : Γ) : Continuous fun w : ℂ => cuspHolSL hΓ w γ :=
  continuous_cuspHolMatrix _

/-! ### The parameter of a model deformation from its developing map -/

/-- The parameter of the model deformation of a cusp, read off from a developing map: the complex
number whose real and imaginary parts are the logarithms of the ratios of the heights of the
images of the points `(1, 1)` and `(-i, 1)` to the height of the image of `(0, 1)`. -/
def cuspParameter (dev : UpperHalfSpace → UpperHalfSpace) : ℂ :=
  (Real.log ((dev (UpperHalfSpace.mk 1 1 one_pos)).t /
      (dev (UpperHalfSpace.mk 0 1 one_pos)).t) : ℂ) +
    (Real.log ((dev (UpperHalfSpace.mk (-I) 1 one_pos)).t /
      (dev (UpperHalfSpace.mk 0 1 one_pos)).t) : ℂ) * I

/-- The ratio of the heights of the images of `(z, 1)` and `(0, 1)` under the developing map of
the model deformation with parameter `w` is `exp (re (w z))`. -/
theorem cuspDev_t_div_cuspDev_t (w z : ℂ) :
    (cuspDev w (UpperHalfSpace.mk z 1 one_pos)).t / (cuspDev w (UpperHalfSpace.mk 0 1 one_pos)).t =
      Real.exp (w * z).re := by
  have hr : √(1 + ‖w‖ ^ 2 * (1 : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [cuspDev_t, cuspDev_t, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t,
    UpperHalfSpace.mk_t, mul_zero, Complex.exp_zero, norm_one, Complex.norm_exp]
  field_simp

/-- The developing map of the model deformation with parameter `w` has parameter `w`. -/
theorem cuspParameter_cuspDev (w : ℂ) : cuspParameter (cuspDev w) = w := by
  rw [cuspParameter, cuspDev_t_div_cuspDev_t, cuspDev_t_div_cuspDev_t, Real.log_exp,
    Real.log_exp]
  apply Complex.ext <;> simp

variable {X : Type*} [TopologicalSpace X] {Γ : Type*} [Group Γ] [MulAction Γ UpperHalfSpace]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace}

/-- The parameter read off from the developing map of a hyperbolic structure depends
continuously on the structure. -/
theorem continuous_cuspParameter_dev :
    Continuous fun P : DevelopingPair e => cuspParameter P.dev := by
  have hdev : ∀ p : UpperHalfSpace, Continuous fun P : DevelopingPair e => P.dev p := fun p =>
    Continuous.comp (g := fun f : C(UpperHalfSpace, UpperHalfSpace) => f p)
      (f := DevelopingPair.devMap) (continuous_eval_const p) continuous_induced_dom
  have hev : ∀ p : UpperHalfSpace, Continuous fun P : DevelopingPair e => (P.dev p).t := fun p =>
    (continuous_snd.comp UpperHalfSpace.continuous_coords).comp (hdev p)
  have hlog : ∀ p : UpperHalfSpace, Continuous fun P : DevelopingPair e =>
      Real.log ((P.dev p).t / (P.dev (UpperHalfSpace.mk 0 1 one_pos)).t) := fun p =>
    ((hev p).div (hev _) fun P => (P.dev _).t_pos.ne').log
      fun P => (div_pos (P.dev _).t_pos (P.dev _).t_pos).ne'
  exact (Complex.continuous_ofReal.comp (hlog _)).add
    ((Complex.continuous_ofReal.comp (hlog _)).mul continuous_const)

end Hyperbolic
