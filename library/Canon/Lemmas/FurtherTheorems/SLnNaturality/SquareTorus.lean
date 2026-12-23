/-
The arc matrices of a square in the torus of the square.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareDegree
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareSystem
import Mathlib.Algebra.GradedMonoid

/-!
# The torus of a square

The monomials of the torus of the faces whose exponents are balanced on the two triangles of a
square and agree along the diagonal span a quantum torus.  It contains the values of all arcs of the
square, although the values of the arcs of one triangle that end on the diagonal do not lie in it.

## Main definitions

* `FurtherTheorems.SLnNaturality.squareForm`: the form of this torus.
* `FurtherTheorems.SLnNaturality.squareToFace`: its inclusion in the torus of the faces.
* `FurtherTheorems.SLnNaturality.homogeneous`: the elements with given exponents on the boundary.
* `FurtherTheorems.SLnNaturality.squareArc`: the arc matrices.

## Main results

* `FurtherTheorems.SLnNaturality.isSquareSystem_squareArc`: their relations.
* `FurtherTheorems.SLnNaturality.squareArc_mem`: their degrees.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

variable {n : ℕ} {R : Type*} [CommRing R] {F : Type*} [Fintype F] (w : Rˣ) (f₁ f₂ : F)
  (k₁ k₂ : Fin 3)

variable (n) in
/-- The form of the faces on the exponents of a square. -/
abbrev squareForm :
    squareLattice n f₁ f₂ k₁ k₂ →+ squareLattice n f₁ f₂ k₁ k₂ →+ ℤ :=
  ((faceForm n F).compl₂ (squareLattice n f₁ f₂ k₁ k₂).subtype).comp
    (squareLattice n f₁ f₂ k₁ k₂).subtype

variable (n) in
/-- The torus of a square in the torus of the faces. -/
def squareToFace :
    QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R] QuantumTorus R w (faceForm n F) :=
  QuantumTorus.map (squareLattice n f₁ f₂ k₁ k₂).subtype (QuantumTorus.restrict_apply _ _)

/-- The inclusion sends monomials to monomials. -/
theorem squareToFace_e (x : squareLattice n f₁ f₂ k₁ k₂) :
    squareToFace n w f₁ f₂ k₁ k₂ (QuantumTorus.e w _ x) = QuantumTorus.e w (faceForm n F) x :=
  QuantumTorus.map_e _ _ x

/-- The torus of a square embeds in the torus of the faces. -/
theorem squareToFace_injective :
    Function.Injective (squareToFace (R := R) n w f₁ f₂ k₁ k₂) :=
  QuantumTorus.map_injective _ _ (AddSubgroup.subtype_injective _)

/-- The elements of the torus of a square whose monomials have given exponents on the boundary. -/
def homogeneous (d : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ)) :
    Submodule R (QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)) :=
  Submodule.span R (QuantumTorus.e w _ '' {x | boundaryValue f₁ f₂ k₁ k₂ x.1 = d})

/-- Monomials are homogeneous. -/
theorem e_mem_homogeneous (x : squareLattice n f₁ f₂ k₁ k₂) :
    QuantumTorus.e w (squareForm n f₁ f₂ k₁ k₂) x ∈
      homogeneous (R := R) w f₁ f₂ k₁ k₂ (boundaryValue f₁ f₂ k₁ k₂ x.1) :=
  Submodule.subset_span ⟨x, rfl, rfl⟩

/-- The degrees add up in products. -/
instance : SetLike.GradedMonoid (homogeneous (n := n) (R := R) w f₁ f₂ k₁ k₂) where
  one_mem := by
    rw [← QuantumTorus.e_zero (q := w) (ω := squareForm n f₁ f₂ k₁ k₂)]
    exact Submodule.subset_span ⟨0, map_zero _, rfl⟩
  mul_mem d d' x y hx hy := by
    have h := Submodule.mul_mem_mul hx hy
    rw [homogeneous, homogeneous, Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl, rfl⟩, _, ⟨b, rfl, rfl⟩, rfl⟩
    show QuantumTorus.e w _ a * QuantumTorus.e w _ b ∈ _
    rw [QuantumTorus.e_mul_e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, map_add _ _ _, rfl⟩)

/-- The monomials of one face multiply like those of a triangle. -/
theorem isQuiverFamily_faceFamily (f : F) :
    IsQuiverFamily n w (faceFamily (R := R) n w f) where
  map_zero := by
    rw [faceFamily, map_zero, QuantumTorus.e_zero]
  map_mul a b := by
    rw [faceFamily, faceFamily, faceFamily, QuantumTorus.e_mul_e, faceForm_singleFace_self, map_add]

/-- The monomials of two faces. -/
theorem isSquare_faceFamily (hf : f₁ ≠ f₂) :
    IsSquare n w (faceFamily (R := R) n w f₁) (faceFamily n w f₂) :=
  ⟨isQuiverFamily_faceFamily w f₁, isQuiverFamily_faceFamily w f₂, commute_singleFace w hf⟩

variable {f₁ f₂} in
/-- The values of the arcs of a square lie in the torus of the square. -/
theorem exists_squareArc (hf : f₁ ≠ f₂) :
    ∃ Q : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) (QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)),
      ∀ i j, i ≠ j → ∀ s t,
        Q i j s t ∈ homogeneous w f₁ f₂ k₁ k₂ (tailValue i s + headValue j t) ∧
        squareToFace n w f₁ f₂ k₁ k₂ (Q i j s t) =
          squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t := by
  have h : ∀ i j : Fin 4, i ≠ j → ∀ s t : Fin n,
      ∃ x ∈ homogeneous (R := R) w f₁ f₂ k₁ k₂ (tailValue i s + headValue j t),
        squareToFace n w f₁ f₂ k₁ k₂ x =
          squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t := by
    intro i j hij s t
    have h1 := squareMatrix_mem_span (R := R) w hf k₁ k₂ hij s t
    have h2 : Submodule.span R (QuantumTorus.e w (faceForm n F) ''
        {x | IsSquareExponent f₁ f₂ k₁ k₂ i j s t x}) ≤
        (homogeneous (R := R) w f₁ f₂ k₁ k₂ (tailValue i s + headValue j t)).map
          (squareToFace n w f₁ f₂ k₁ k₂).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨⟨x, hx.mem⟩, hx.value, rfl⟩, squareToFace_e _ _ _ _ _ _⟩
    exact h2 h1
  choose! Q hQ using h
  exact ⟨Q, hQ⟩

variable (n R) in
open Classical in
/-- The arc matrices of a square in its torus. -/
def squareArc : Fin 4 → Fin 4 →
    Matrix (Fin n) (Fin n) (QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)) :=
  if hf : f₁ ≠ f₂ then (exists_squareArc w k₁ k₂ hf).choose else 0

variable {f₁ f₂}

/-- The entries of the arc matrices are homogeneous. -/
theorem squareArc_mem (hf : f₁ ≠ f₂) {i j : Fin 4} (hij : i ≠ j) (s t : Fin n) :
    squareArc n R w f₁ f₂ k₁ k₂ i j s t ∈
      homogeneous w f₁ f₂ k₁ k₂ (tailValue i s + headValue j t) := by
  rw [squareArc, dif_pos hf]
  exact ((exists_squareArc w k₁ k₂ hf).choose_spec i j hij s t).1

/-- The arc matrices in the torus of the faces. -/
theorem squareToFace_squareArc (hf : f₁ ≠ f₂) {i j : Fin 4} (hij : i ≠ j) (s t : Fin n) :
    squareToFace n w f₁ f₂ k₁ k₂ (squareArc n R w f₁ f₂ k₁ k₂ i j s t) =
      squareMatrix (faceFamily n w f₁) (faceFamily n w f₂) k₁ k₂ i j s t := by
  rw [squareArc, dif_pos hf]
  exact ((exists_squareArc w k₁ k₂ hf).choose_spec i j hij s t).2

/-- **The relations of the arc matrices.** -/
theorem isSquareSystem_squareArc (hn : 0 < n) (hf : f₁ ≠ f₂) :
    IsSquareSystem (w ^ n) (squareArc n R w f₁ f₂ k₁ k₂) :=
  .of_injective (squareToFace_injective w f₁ f₂ k₁ k₂)
    ((isSquare_faceFamily w f₁ f₂ hf).isSquareSystem hn k₁ k₂) fun hij =>
      Matrix.ext fun s t => squareToFace_squareArc w k₁ k₂ hf hij s t

end FurtherTheorems.SLnNaturality
