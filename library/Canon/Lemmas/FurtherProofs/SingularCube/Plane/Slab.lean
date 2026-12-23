/-
Coordinates over a graph over the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Pictures

/-!
# Coordinates over a graph

## Main definitions

* `FurtherProofs.SingularCube.overGraph`: coordinates of space with the heights over the graph of
  a function on the plane.
* `FurtherProofs.SingularCube.slab`: coordinates in a thin slab around the graph.

## Main results

* `FurtherProofs.SingularCube.isLocalDiffeomorph_overGraph`
* `FurtherProofs.SingularCube.isLocalDiffeomorph_slab`
-/

open Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The point of space over a point of the plane, at a given height over the graph of `H`. -/
def overGraph (H : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1.re, p.1.im, H (Complex.orthonormalBasisOneI.repr p.1) + p.2]

/-- Coordinates in a thin slab around the graph of `H`. -/
def slab (H : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  overGraph H (p.1, ε * Real.arctan p.2)

variable {H : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ}

/-- The coordinates keep the point of the plane. -/
theorem vertProj_overGraph (p : ℂ × ℝ) :
    vertProj (overGraph H p) = Complex.orthonormalBasisOneI.repr p.1 := by
  ext k
  fin_cases k <;> simp [overGraph, vertProj]

/-- The coordinates keep the shadow. -/
theorem shadow_overGraph (p : ℂ × ℝ) : shadow (overGraph H p) = p.1 := by
  rw [shadow, vertProj_overGraph, LinearIsometryEquiv.symm_apply_apply]

/-- The height over the graph. -/
theorem overGraph_apply_two (p : ℂ × ℝ) :
    overGraph H p 2 = H (vertProj (overGraph H p)) + p.2 := by
  rw [vertProj_overGraph]
  rfl

/-- The coordinates of a point of space. -/
theorem overGraph_shadow (q : EuclideanSpace ℝ (Fin 3)) :
    overGraph H (shadow q, q 2 - H (vertProj q)) = q := by
  have h : vertProj (overGraph H (shadow q, q 2 - H (vertProj q))) = vertProj q := by
    rw [vertProj_overGraph, shadow, LinearIsometryEquiv.apply_symm_apply]
  exact eq_of_vertProj_eq_of_apply_two_eq h (by rw [overGraph_apply_two, h]; ring)

/-- The coordinates are injective. -/
theorem injective_overGraph : Function.Injective (overGraph H) := fun p q h => by
  have h1 := overGraph_apply_two (H := H) p
  rw [h, overGraph_apply_two, add_right_inj] at h1
  exact Prod.ext (by rw [← shadow_overGraph (H := H) p, h, shadow_overGraph]) h1.symm

/-- **The coordinates over a graph** are a local diffeomorphism. -/
theorem isLocalDiffeomorph_overGraph (hH : ContDiff ℝ ∞ H) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (overGraph H) := by
  let Φ : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
  { toFun := overGraph H
    invFun := fun q => (shadow q, q 2 - H (vertProj q))
    left_inv := fun p => injective_overGraph (overGraph_shadow _)
    right_inv := overGraph_shadow
    contMDiff_toFun := by
      refine (contDiff_euclidean.2 fun k => ?_).contMDiff
      fin_cases k
      · exact Complex.reCLM.contDiff.comp contDiff_fst
      · exact Complex.imCLM.contDiff.comp contDiff_fst
      · exact (hH.comp (Complex.orthonormalBasisOneI.repr.contDiff.comp contDiff_fst)).add
          contDiff_snd
    contMDiff_invFun := ((Complex.orthonormalBasisOneI.repr.symm.contDiff.comp
      vertProjL.contDiff).prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub
        (hH.comp vertProjL.contDiff))).contMDiff }
  exact Φ.isLocalDiffeomorph

/-- The coordinates in the slab keep the shadow. -/
theorem shadow_slab (p : ℂ × ℝ) : shadow (slab H ε p) = p.1 := shadow_overGraph _

/-- The coordinates in the slab are injective. -/
theorem injective_slab (hε : ε ≠ 0) : Function.Injective (slab H ε) := fun p q h => by
  have h1 := Prod.ext_iff.1 (injective_overGraph h)
  exact Prod.ext h1.1 (Real.arctan_injective (mul_left_cancel₀ hε h1.2))

/-- A thin slab around the plane is diffeomorphic to the product of the plane and the line. -/
theorem isLocalDiffeomorph_mul_arctan (hε : ε ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ fun p : ℂ × ℝ => (p.1, ε * Real.arctan p.2) := by
  intro p
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1, ε * Real.arctan p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)).prodMk
    (((Real.hasDerivAt_arctan p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_mul ε)
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => h1.contDiffAt) h2 ?_
  have h3 : 1 / (1 + p.2 ^ 2) ≠ 0 := one_div_ne_zero (by positivity)
  refine ⟨fun v w h => ?_, fun y => ⟨(y.1, y.2 / (1 / (1 + p.2 ^ 2)) / ε), ?_⟩⟩
  · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
    exact Prod.ext h4 (mul_left_cancel₀ h3 (mul_left_cancel₀ hε h5))
  · refine Prod.ext rfl ?_
    show ε * (1 / (1 + p.2 ^ 2) * (y.2 / (1 / (1 + p.2 ^ 2)) / ε)) = y.2
    field_simp

/-- **The coordinates in the slab** are a local diffeomorphism. -/
theorem isLocalDiffeomorph_slab (hH : ContDiff ℝ ∞ H) (hε : ε ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (slab H ε) := fun p =>
  (isLocalDiffeomorph_mul_arctan hε p).comp _ _ (isLocalDiffeomorph_overGraph hH _)

end FurtherProofs.SingularCube
