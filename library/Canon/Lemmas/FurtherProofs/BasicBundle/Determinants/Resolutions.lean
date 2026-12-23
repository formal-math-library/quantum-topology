/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Product
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.SquareDet

/-!
# Resolutions with a given determinant of the differential

A resolution of the complex of the sections over two affine opens gives a resolution of the direct
image with the same determinant of the differential.

## Main results

* `AlgebraicGeometry.DetCohomology.exists_resolution_squareDet`
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- A resolution of the complex of two opens gives one of the direct image with the same determinant
of the differential. -/
theorem exists_resolution_squareDet {U₀ U₁ : X.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    [IsSeparated f] [E.IsQuasicoherent] (V : S.left.affineOpens)
    [Module.Projective Γ(S.left, V.1) Γ(E, box f S (U₀.1 ⊓ U₁.1) V.1)]
    (b : _root_.DetCohomology.Res (pairDiff E V.1 U₀.1 U₁.1)) :
    ∃ ρ : Resolution E V, ρ.res.1.cx.squareDet = b.1.cx.squareDet := by
  obtain ⟨a, g, h, hg, hdet⟩ := _root_.DetCohomology.exists_push_eq (isQuis_toPair V.2 U₀ U₁ hcov) b
  refine ⟨⟨ofApprox a.1, fun W h => (isQuasiIso_ofApprox a.2).restrict hcov V.2 W.2 h⟩, ?_⟩
  have h1 := _root_.DetCohomology.TwoTerm.Hom.squareDet_eq
    (_root_.DetCohomology.Approx.isQuis_of_isLift
      (a.push (isQuis_toPair V.2 U₀ U₁ hcov)).2 b.2 hg)
  rw [hdet, one_mul] at h1
  exact h1

end AlgebraicGeometry.DetCohomology
