/-
The weights of the torus of a toric Calabi-Yau threefold for generic parameters.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.TorusWeight
import Canon.Lemmas.TopologicalVertex.Gluing.Geometry
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generic parameters of the torus

The three-torus of a toric threefold acts on the tangent space at a fixed point with three weights.
For generic values of its parameters any two of them are linearly independent over `ℚ`.  Then no
weight by which the integral over the fixed stable maps is divided is zero.  This holds for the
torus that fixes the volume form, if its two parameters are linearly independent over `ℚ`.

## Main definitions

* `GromovWitten.ToricTriangulation.IsGeneric`: generic parameters.

## Main results

* `GromovWitten.ToricTriangulation.isGeneric_of_linearIndependent`: the torus that fixes the volume
  form.
* `GromovWitten.ToricTriangulation.IsGeneric.torusWeight_ne_zero`: the weights of tangent lines.
* `GromovWitten.ToricTriangulation.IsGeneric.div_add_div_ne_zero`: the weights of the smoothings of
  nodes.
* `GromovWitten.ToricTriangulation.IsGeneric.sub_mul_div_ne_zero`: the weights of the sections on
  covers.
-/

noncomputable section

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The parameters `u` of the three-torus are **generic** if any two weights of the tangent space at
a fixed point are linearly independent over the rational numbers. -/
def IsGeneric (u : Fin 3 → ℂ) : Prop :=
  ∀ σ i j, i ≠ j → LinearIndependent ℚ ![X.torusWeight u σ i, X.torusWeight u σ j]

/-- **The torus that fixes the volume form** has generic parameters if they are linearly independent
over the rational numbers. -/
theorem isGeneric_of_linearIndependent {s : Fin 2 → ℂ} (hs : LinearIndependent ℚ s) :
    X.IsGeneric ![s 0, s 1, 0] := by
  refine fun σ i j hij => LinearIndependent.pair_iff.2 fun x y h => ?_
  have h1 := Fintype.linearIndependent_iff.1 hs
    ![-(x * (X.edgeVector σ i).2 + y * (X.edgeVector σ j).2),
      x * (X.edgeVector σ i).1 + y * (X.edgeVector σ j).1] (by
    simp only [Fin.sum_univ_two, Rat.smul_def, torusWeight_eq, edgeVector] at h ⊢
    simp at h ⊢
    linear_combination h)
  have h2 : x * (X.edgeVector σ i).2 + y * (X.edgeVector σ j).2 = 0 := neg_eq_zero.1 (h1 0)
  have h3 : x * (X.edgeVector σ i).1 + y * (X.edgeVector σ j).1 = 0 := h1 1
  have h4 : planeDet (X.edgeVector σ i) (X.edgeVector σ j) ≠ 0 := fun h => by
    obtain rfl | rfl := (show ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 by decide) i j hij
    · exact one_ne_zero ((X.planeDet_edgeVector σ i).symm.trans h)
    · have := X.planeDet_edgeVector σ j
      simp only [planeDet] at this h
      linarith
  have h5 : (planeDet (X.edgeVector σ i) (X.edgeVector σ j) : ℚ) ≠ 0 := Int.cast_ne_zero.2 h4
  refine ⟨mul_right_cancel₀ h5 ?_, mul_right_cancel₀ h5 ?_⟩ <;> rw [planeDet] <;> push_cast
  · linear_combination ((X.edgeVector σ j).2 : ℚ) * h3 - ((X.edgeVector σ j).1 : ℚ) * h2
  · linear_combination ((X.edgeVector σ i).1 : ℚ) * h2 - ((X.edgeVector σ i).2 : ℚ) * h3

namespace IsGeneric

variable {X} {u : Fin 3 → ℂ} (hu : X.IsGeneric u) (σ : Fin X.numTriangles)

include hu

/-- The weights of the tangent lines at a fixed point are not zero. -/
theorem torusWeight_ne_zero (i : Fin 3) : X.torusWeight u σ i ≠ 0 :=
  (hu σ i (i + 1) (by decide +revert)).ne_zero 0

/-- The weights of the smoothings of nodes between covers are not zero. -/
theorem div_add_div_ne_zero (i j : Fin 3) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    X.torusWeight u σ i / d + X.torusWeight u σ j / e ≠ 0 := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have he' : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  intro h
  by_cases hij : i = j
  · subst hij
    have h1 : X.torusWeight u σ i * ((d + e : ℕ) : ℂ) = 0 := by
      push_cast
      field_simp at h
      linear_combination h
    exact mul_ne_zero (hu.torusWeight_ne_zero σ i) (Nat.cast_ne_zero.2 (by omega)) h1
  · have h1 := (LinearIndependent.pair_iff.1 (hu σ i j hij) (e : ℚ) (d : ℚ) (by
      simp only [Rat.smul_def]
      push_cast
      field_simp at h
      linear_combination h)).1
    exact he.ne' (by exact_mod_cast h1)

/-- The ratios of the weights of a tangent space are not rational. -/
theorem ne_ratCast_mul {i j : Fin 3} (hij : i ≠ j) (q : ℚ) :
    X.torusWeight u σ i ≠ q * X.torusWeight u σ j := fun h =>
  one_ne_zero (LinearIndependent.pair_iff.1 (hu σ i j hij) 1 (-q) (by simp [h, Rat.smul_def])).1

/-- The weights of the sections of the normal bundles of covers are not zero. -/
theorem sub_mul_div_ne_zero {i j : Fin 3} (hij : i ≠ j) (k : ℤ) (d : ℕ) :
    X.torusWeight u σ i - k * (X.torusWeight u σ j / d) ≠ 0 := fun h =>
  hu.ne_ratCast_mul σ hij (k / d) (by push_cast; linear_combination h)

end IsGeneric

end GromovWitten.ToricTriangulation
