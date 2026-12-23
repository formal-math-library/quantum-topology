/-
Seifert matrices of knots of the 3-sphere exist and are unimodular.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.SphereSeifertMatrixExistence
import Canon.Lemmas.LinearAlgebra.SkewCongruence

/-!
# Seifert matrices of knots of the 3-sphere

Every knot of the 3-sphere has a Seifert matrix `V`, and `det (V - Vᵀ) = ± 1` for every one.

## Main results

* `Knot.exists_isSphereSeifertMatrix_of_knot`: existence.
* `Knot.IsSphereSeifertMatrix.isUnit_det_sub_transpose`: unimodularity.
-/

open scoped Manifold
open Metric

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot of the 3-sphere has a Seifert matrix. -/
theorem exists_isSphereSeifertMatrix_of_knot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ), IsSphereSeifertMatrix K V := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨S, k', F, ν, hk', h⟩ := exists_isSphereSeifertMatrix_toSphere_genus k
  exact ⟨_, S, k', F, ν, hk.trans hk', h⟩

/-- For a Seifert matrix `V` of a knot `det (V - Vᵀ)` is a unit. -/
theorem IsSphereSeifertMatrix.isUnit_det_sub_transpose {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : IsSphereSeifertMatrix K V) : IsUnit (V - V.transpose).det := by
  obtain ⟨k, F, ν, -, ⟨hF, hν, hν1, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hV
  obtain ⟨G, μ, ⟨⟨g, hg⟩, hint, hedge, hμ, hμ1, hor⟩, x₀, c, b, hcs, hbc, hSc⟩ :=
    isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS₀
  refine Matrix.isUnit_det_sub_transpose_congr hP ?_
  rw [(det_seifertMatrix_sub_transpose k.isClosed_carrier
    (isCompact_iff_compactSpace.2 hg.compactSpace) hint hedge hμ hμ1
    (fun γ w h1 h2 => (hor γ w h1 h2).1) hg
    (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) c hcs b hbc S₀ hSc).2]
  exact isUnit_one

end Knot
