/-
Images of links under linear automorphisms, and rotations of Euclidean 3-space about an axis.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear isotopies

A smooth family of linear automorphisms of a normed space moves a link through links, so the
images of a link under the automorphisms of the family are isotopic.  The rotations of `ℝ³` about
the first coordinate axis form such a family through the identity, so a link in `ℝ³` is isotopic
to each of its rotated copies.

## Main results

* `Knot.Link.mapEquiv L e`: the image of a link under a continuous linear equivalence.
* `Knot.Link.isotopic_mapEquiv_of_family`: the images of a link under the members of a smooth
  family of continuous linear equivalences are isotopic.
* `Knot.rotX θ`: the rotation of `ℝ³` of angle `θ` about the first coordinate axis.
* `Knot.Link.isotopic_mapEquiv_rotX`: a link in `ℝ³` is isotopic to its image under `rotX θ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The image of a link in a normed space under a continuous linear equivalence. -/
def mapEquiv (L : Link 𝓘(ℝ, F) F n) (e : F ≃L[ℝ] F) : Link 𝓘(ℝ, F) F n :=
  L.map e e.contDiff.contMDiff e.injective (fun x => by
    rw [mfderiv_eq_fderiv, e.fderiv]
    exact e.injective)

@[simp] theorem mapEquiv_apply (L : Link 𝓘(ℝ, F) F n) (e : F ≃L[ℝ] F) (i : Fin n) (t : ℝ) :
    L.mapEquiv e i t = e (L i t) := rfl

/-- The image of a link under the identity is the link. -/
theorem mapEquiv_refl (L : Link 𝓘(ℝ, F) F n) : L.mapEquiv (ContinuousLinearEquiv.refl ℝ F) = L := by
  ext i t
  simp

/-- The images of a link under the members `A 0` and `A 1` of a family of continuous linear
equivalences that depends smoothly on its parameter are isotopic. -/
theorem isotopic_mapEquiv_of_family (L : Link 𝓘(ℝ, F) F n) (A : ℝ → F ≃L[ℝ] F)
    (hA : ContDiff ℝ ∞ fun p : ℝ × F => A p.1 p.2) :
    (L.mapEquiv (A 0)).IsotopicB (L.mapEquiv (A 1)) := by
  refine isotopic_of_curveFamily _ _ (fun u i t => A u (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, L i p.2) :=
      contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd)
    exact hA.comp h
  · intro u _ i t
    simp only [L.periodic i t]
  · intro u _ i t
    have h : HasDerivAt (fun s => A u (L i s)) (A u (deriv (L i) t)) t :=
      (A u).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [h.deriv]
    intro h0
    exact L.deriv_ne_zero i t ((A u).injective (by rw [h0, map_zero]))
  · intro u _ i j s t h
    exact L.injective ((A u).injective h)
  · intro i t
    simp
  · intro i t
    simp

end Link

/-- The rotation of `ℝ³` of angle `θ` about the first coordinate axis:
`(x, y, z) ↦ (x, y cos θ - z sin θ, y sin θ + z cos θ)`. -/
def rotX (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, p 1 * Real.cos θ - p 2 * Real.sin θ,
        p 1 * Real.sin θ + p 2 * Real.cos θ]
      map_add' := fun p q => by
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
          ring
      map_smul' := fun c p => by
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
          ring
      invFun := fun p => !₂[p 0, p 1 * Real.cos θ + p 2 * Real.sin θ,
        -(p 1 * Real.sin θ) + p 2 * Real.cos θ]
      left_inv := fun p => by
        ext i
        fin_cases i
        · simp
        · simp
          linear_combination (p 1) * Real.cos_sq_add_sin_sq θ
        · simp
          linear_combination (p 2) * Real.cos_sq_add_sin_sq θ
      right_inv := fun p => by
        ext i
        fin_cases i
        · simp
        · simp
          linear_combination (p 1) * Real.cos_sq_add_sin_sq θ
        · simp
          linear_combination (p 2) * Real.cos_sq_add_sin_sq θ }

theorem rotX_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotX θ p = !₂[p 0, p 1 * Real.cos θ - p 2 * Real.sin θ,
      p 1 * Real.sin θ + p 2 * Real.cos θ] := rfl

@[simp] theorem rotX_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : rotX θ p 0 = p 0 := rfl

@[simp] theorem rotX_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotX θ p 1 = p 1 * Real.cos θ - p 2 * Real.sin θ := rfl

@[simp] theorem rotX_apply_two (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotX θ p 2 = p 1 * Real.sin θ + p 2 * Real.cos θ := rfl

/-- The rotation of angle `0` is the identity. -/
theorem rotX_zero : rotX 0 = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext p i
  fin_cases i <;> simp [rotX_apply]

/-- The rotations about the first axis depend smoothly on the angle, jointly with the point. -/
theorem contDiff_rotX_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => rotX (f x) (g x) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => g x j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hg
  have hcos : ContDiff ℝ ∞ fun x => Real.cos (f x) := Real.contDiff_cos.comp hf
  have hsin : ContDiff ℝ ∞ fun x => Real.sin (f x) := Real.contDiff_sin.comp hf
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact hc 0
  · exact ((hc 1).mul hcos).sub ((hc 2).mul hsin)
  · exact ((hc 1).mul hsin).add ((hc 2).mul hcos)

namespace Link

variable {n : ℕ}

/-- A link in `ℝ³` is isotopic to its image under a rotation about the first coordinate axis. -/
theorem isotopic_mapEquiv_rotX
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (θ : ℝ) :
    L.IsotopicB (L.mapEquiv (rotX θ)) := by
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => rotX (p.1 * θ) (L i p.2) := by
    intro i
    exact contDiff_rotX_comp (contDiff_fst.mul contDiff_const) ((L.contDiff i).comp contDiff_snd)
  have hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Function.Periodic (fun t => rotX (u * θ) (L i t)) (2 * Real.pi) := by
    intro u _ i t
    exact congrArg (rotX (u * θ)) (L.periodic i t)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      deriv (fun t => rotX (u * θ) (L i t)) t ≠ 0 := by
    intro u _ i t
    have h : HasDerivAt (fun s => rotX (u * θ) (L i s)) (rotX (u * θ) (deriv (L i) t)) t :=
      (rotX (u * θ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [h.deriv]
    intro h0
    exact L.deriv_ne_zero i t ((rotX (u * θ)).injective (h0.trans (map_zero _).symm))
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      rotX (u * θ) (L i s) = rotX (u * θ) (L j t) →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u _ i j s t h
    exact L.injective ((rotX (u * θ)).injective h)
  have h0 : ∀ i t, rotX (0 * θ) (L i t) = L i t := by
    intro i t
    rw [zero_mul, rotX_zero]
    rfl
  have h1 : ∀ i t, rotX (1 * θ) (L i t) = L.mapEquiv (rotX θ) i t := by
    intro i t
    rw [one_mul]
    rfl
  exact isotopic_of_curveFamily L (L.mapEquiv (rotX θ)) (fun u i t => rotX (u * θ) (L i t)) hΓ
    hper hderiv hinj h0 h1

end Link

end Knot
