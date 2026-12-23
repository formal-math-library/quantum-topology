/-
Rotations of Euclidean three-space about the vertical axis, and the isotopies they give.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Reparam
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotating a link about the `z`-axis

The rotations of `ℝ³` about the `z`-axis form a smooth one-parameter family of linear
isomorphisms starting at the identity.  Hence a link in `ℝ³` is isotopic to each of its rotated
copies.

## Main definitions and results

* `Knot.rotZ θ`: the rotation of `ℝ³` about the `z`-axis by the angle `θ`.
* `Knot.Link.rotZ K θ`: the link `K` rotated by the angle `θ`.
* `Knot.Link.isotopic_rotZ`: a link is isotopic to its rotated copies.
* `Knot.Link.swapSides K`: the link `K` after a half turn about the `z`-axis, with the parameters
  of all components shifted by `π`; it is isotopic to `K`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The rotation of `ℝ³` about the `z`-axis by the angle `θ`, as a linear map. -/
noncomputable def rotZLin (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p :=
    !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1, p 2]
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp <;> ring

/-- The rotation of `ℝ³` about the `z`-axis by the angle `θ`, as a continuous linear map. -/
noncomputable def rotZ (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (rotZLin θ)

/-- The coordinates of a rotated point. -/
theorem rotZ_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ p =
      !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1, p 2] :=
  rfl

/-- The rotation by the angle zero is the identity. -/
theorem rotZ_zero (p : EuclideanSpace ℝ (Fin 3)) : rotZ 0 p = p := by
  rw [rotZ_apply]
  ext i; fin_cases i <;> simp

/-- The rotation by the angle `π` is the half turn `(x, y, z) ↦ (-x, -y, z)`. -/
theorem rotZ_pi (p : EuclideanSpace ℝ (Fin 3)) : rotZ Real.pi p = !₂[-p 0, -p 1, p 2] := by
  rw [rotZ_apply]
  ext i; fin_cases i <;> simp

/-- The rotation by `-θ` undoes the rotation by `θ`. -/
theorem rotZ_neg_rotZ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : rotZ (-θ) (rotZ θ p) = p := by
  simp only [rotZ_apply]
  ext i; fin_cases i
  · simp
    linear_combination (p 0) * Real.cos_sq_add_sin_sq θ
  · simp
    linear_combination (p 1) * Real.cos_sq_add_sin_sq θ
  · simp

/-- A rotation about the `z`-axis is injective. -/
theorem rotZ_injective (θ : ℝ) : Function.Injective (rotZ θ) :=
  Function.LeftInverse.injective (rotZ_neg_rotZ θ)

/-- The first coordinate of a rotated point. -/
theorem rotZ_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := rfl

/-- The second coordinate of a rotated point. -/
theorem rotZ_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := rfl

/-- The third coordinate of a rotated point. -/
theorem rotZ_apply_two (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : rotZ θ p 2 = p 2 := rfl

/-- Rotating a smoothly moving point by a smoothly varying angle gives a smoothly moving
point. -/
theorem contDiff_rotZ_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => rotZ (f x) (g x) := by
  rw [contDiff_euclidean]
  have hc : ContDiff ℝ ∞ fun x => Real.cos (f x) := Real.contDiff_cos.comp hf
  have hs : ContDiff ℝ ∞ fun x => Real.sin (f x) := Real.contDiff_sin.comp hf
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => g x j := fun j => (contDiff_euclidean.1 hg) j
  intro i
  fin_cases i
  · exact (hc.mul (hp 0)).sub (hs.mul (hp 1))
  · exact (hs.mul (hp 0)).add (hc.mul (hp 1))
  · exact hp 2

/-- The derivative of a rotation, as a map of manifolds, is injective at every point. -/
theorem mfderiv_rotZ_injective (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (rotZ θ) x) := by
  rw [mfderiv_eq_fderiv, (rotZ θ).hasFDerivAt.fderiv]
  exact rotZ_injective θ

namespace Link

variable {n : ℕ}


/-- The link `K` in `ℝ³` rotated about the `z`-axis by the angle `θ`. -/
noncomputable def rotZ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (θ : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  K.map (Knot.rotZ θ) (Knot.rotZ θ).contDiff.contMDiff (rotZ_injective θ)
    (mfderiv_rotZ_injective θ)

/-- The components of a rotated link. -/
theorem rotZ_apply
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) (i : Fin n)
    (t : ℝ) : K.rotZ θ i t = Knot.rotZ θ (K i t) := rfl

/-- A link in `ℝ³` is isotopic to each of its rotated copies about the `z`-axis: the rotations
by the angles between `0` and `θ` move the one to the other. -/
theorem isotopic_rotZ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (θ : ℝ) : K.IsotopicB (K.rotZ θ) := by
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Knot.rotZ (p.1 * θ) (K i p.2) := by
    intro i
    exact contDiff_rotZ_comp (contDiff_fst.mul contDiff_const)
      ((K.contDiff i).comp contDiff_snd)
  have hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Function.Periodic (fun t => Knot.rotZ (u * θ) (K i t)) (2 * Real.pi) := by
    intro u _ i t
    exact congrArg (Knot.rotZ (u * θ)) (K.periodic i t)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      deriv (fun t => Knot.rotZ (u * θ) (K i t)) t ≠ 0 := by
    intro u _ i t
    have h : HasDerivAt (fun s => Knot.rotZ (u * θ) (K i s))
        (Knot.rotZ (u * θ) (deriv (K i) t)) t :=
      (Knot.rotZ (u * θ)).hasFDerivAt.comp_hasDerivAt t
        ((K.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [h.deriv]
    intro h0
    exact K.deriv_ne_zero i t (rotZ_injective (u * θ) (h0.trans (map_zero _).symm))
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      Knot.rotZ (u * θ) (K i s) = Knot.rotZ (u * θ) (K j t) →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u _ i j s t h
    exact K.injective (rotZ_injective (u * θ) h)
  have h0 : ∀ i t, Knot.rotZ (0 * θ) (K i t) = K i t := by
    intro i t
    rw [zero_mul, rotZ_zero]
  have h1 : ∀ i t, Knot.rotZ (1 * θ) (K i t) = K.rotZ θ i t := by
    intro i t
    rw [one_mul, rotZ_apply]
  exact isotopic_of_curveFamily K (K.rotZ θ) (fun u i t => Knot.rotZ (u * θ) (K i t)) hΓ hper
    hderiv hinj h0 h1


/-- The link `K` after a half turn about the `z`-axis, with the parameter of every component
shifted by `π`.  The half turn exchanges the two sides of the plane `x = 0`, and the shift makes
the point with parameter `t` the image of the point that had parameter `t + π`. -/
noncomputable def swapSides
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  (K.rotZ Real.pi).reparam (fun _ t => t + Real.pi) (fun _ => contDiff_id.add contDiff_const)
    (fun _ t => by
      have hd : HasDerivAt (fun t : ℝ => t + Real.pi) 1 t := (hasDerivAt_id t).add_const Real.pi
      rw [hd.deriv]
      exact one_pos)
    (fun _ t => by ring)

/-- The components of a link after the half turn and the shift of the parameters. -/
theorem swapSides_apply
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    K.swapSides i t = Knot.rotZ Real.pi (K i (t + Real.pi)) := rfl

/-- A link is isotopic to its image under the half turn with shifted parameters. -/
theorem isotopic_swapSides
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    K.swapSides.IsotopicB K :=
  ((K.isotopic_rotZ Real.pi).trans (isotopic_reparam _ _ _ _ _)).symm

end Link

end Knot
