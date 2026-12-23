/-
The signature along a chain of Seifert surfaces.
-/
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.Signature.Sides

/-!
# The signature along a chain of Seifert surfaces

Seifert surfaces that meet in the knot only have matrices of equal signature, so the two ends of
a chain of oriented surfaces, neighbours of which meet in the knot only, do too.

## Main result

* `Knot.signature_eq_of_reflTransGen`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The signature along a chain of Seifert surfaces.**  A knot with a chain of oriented surfaces,
neighbours of which meet in the knot only, has on the last surface of the chain a Seifert matrix
of the signature of any matrix of the first. -/
theorem signature_eq_of_reflTransGen {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' : Set (EuclideanSpace ℝ (Fin 3))}
    (hR : Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
      (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F F')
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r' : ℕ)
      (T : Matrix (Fin r') (Fin r') ℤ), IsSeifertMatrix.IsOrientedSurface K F' μ ∧
      IsSeifertMatrix.OnSurface F' μ T ∧
      ((T + T.transpose).map (Int.cast : ℤ → ℝ)).signature =
        ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature := by
  induction hR with
  | refl => exact ⟨ν, r, S, h, hS, rfl⟩
  | tail _ hlast ih =>
    obtain ⟨μ, r', T, hA, hT, hsig⟩ := ih
    obtain ⟨-, ⟨μ', hB⟩, hcap⟩ := hlast
    obtain ⟨g, hg⟩ := hB.1
    have hBc : IsCompact _ := isCompact_iff_compactSpace.2 hg.compactSpace
    obtain ⟨rB, x₀, a, b, hsm, hrep⟩ := hB.exists_basis_smooth_loops (m := 0)
    obtain ⟨T', hT'⟩ := exists_isSeifertMatrixOfCurves hBc hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1
      (fun γ v h1 h2 => (hB.2.2.2.2.2 γ v h1 h2).1)
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
    exact ⟨μ', _, T', hB, ⟨x₀, a, b, hsm, hrep, hT'⟩,
      (signature_eq_of_inter_eq_carrier hA hB hcap hT
        ⟨x₀, a, b, hsm, hrep, hT'⟩).symm.trans hsig⟩

end Knot
