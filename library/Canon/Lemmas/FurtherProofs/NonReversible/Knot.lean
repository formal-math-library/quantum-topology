/-
A knot that is not isotopic to its reverse.
-/
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertMatrixSymmetry
import Canon.Lemmas.Knot.SeifertSurfaceChain
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherProofs.NonReversible.SeifertForm
import Canon.Lemmas.SEquivalence.BlanchfieldForm

/-!
# A knot that is not isotopic to its reverse

If a knot is isotopic to its reverse, then its Seifert matrices are S-equivalent to their
transposes, so its Alexander module has an additive automorphism that turns the action of `T` into
that of `T⁻¹`.  The module of the matrix with rows `5, 2` and `1, 9` has none, and this matrix
is realised by a knot.

## Main results

* `FurtherProofs.NonReversible.exists_semilinear_of_isotopic_reverse`: the symmetry of the
  Alexander module of a knot that is isotopic to its reverse.
* `FurtherProofs.NonReversible.exists_not_isotopic_reverse`: a knot that is not isotopic to its
  reverse.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace FurtherProofs.NonReversible

open Knot

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}

/-- If a knot is isotopic to its reverse, then the module of a Seifert matrix is isomorphic to the
module of the transposed matrix. -/
theorem nonempty_linearEquiv_transpose (hS : IsSeifertMatrix k S)
    (h : k.toSphere.IsotopicB k.toSphere.reverse) :
    Nonempty (S.seifertModule ≃ₗ[ℤ[T;T⁻¹]] S.transpose.seifertModule) := by
  have hdet : IsUnit (S - S.transpose).det := by
    obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ := IsSeifertMatrix.exists_curves one_pos hS
    exact IsSphereSeifertMatrix.isUnit_det_sub_transpose (K := k.toSphere)
      ⟨k, F, ν, Link.IsotopicB.refl _, ⟨hF, hν, hunit, ho⟩, a, S, 1, hsm, hb, hS, by simp, by simp⟩
  obtain ⟨F, ν, hF, hFS⟩ := hS
  obtain ⟨⟨hT, hint, hedge, hν, h1, ho⟩, hS'⟩ := exists_seifertSurface_reverse hF.1 hF.2.1 hF.2.2.1
    hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2 hFS
  obtain ⟨G, μ, hG, hGS⟩ := exists_seifertSurface_of_isotopic (L' := k)
    (Link.isotopic_of_isotopic_toSphere_both
      (Link.toSphere_reverse k ▸ Link.IsotopicB.refl _) h.symm) hT hint hedge hν h1 ho hS'
  obtain ⟨e, -⟩ := Matrix.blanchfieldIsometric_of_sEquivalent hdet (Matrix.IsSEquivalent.of_rel
    (rel_of_isOrientedSurface Matrix.isSEquivClosed_sEquivalent hF hG hFS hGS))
  exact ⟨e⟩

/-- **The symmetry of a reversible knot.**  If a knot is isotopic to its reverse, then its Alexander
module has an additive automorphism that turns the action of `T` into that of `T⁻¹`. -/
theorem exists_semilinear_of_isotopic_reverse (h : k.toSphere.IsotopicB k.toSphere.reverse)
    (x : ↥k.toSphere.complement)
    (φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) :
    ∃ g : Alexander.Module φ hφ ≃+ Alexander.Module φ hφ,
      ∀ m, g ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • g m := by
  obtain ⟨n, S, hS⟩ := exists_isSeifertMatrix k
  obtain ⟨e⟩ := nonempty_linearEquiv_transpose hS h
  exact exists_semilinear_of_linearEquiv hS e x φ hφ

/-- **A knot that is not isotopic to its reverse**, in the 3-sphere. -/
theorem exists_not_isotopic_reverse :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ¬ k.toSphere.IsotopicB k.toSphere.reverse := by
  obtain ⟨k, -, hk⟩ := Alexander.exists_knot_presentation_of_seifertMatrix
    (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ) (by simp [Matrix.det_fin_two])
  refine ⟨k, fun h => ?_⟩
  let x : ↥k.toSphere.complement := ⟨spherePole, (Link.mem_complement _ _).2 fun i t =>
    stereoInv_ne_spherePole (k i t)⟩
  obtain ⟨φ, hφ, hp⟩ := hk x
  obtain ⟨g, hg⟩ := exists_semilinear_of_isotopic_reverse h x φ hφ
  exact false_of_semilinear hp g hg

end FurtherProofs.NonReversible
