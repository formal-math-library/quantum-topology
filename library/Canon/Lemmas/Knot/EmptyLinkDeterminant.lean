import Canon.Knot.Determinant
import Canon.Lemmas.Knot.EmptyLinkSeifert
import Canon.Lemmas.Knot.SeifertClosedDuality
import Canon.Lemmas.Knot.SeifertClosedUnimodular
import Canon.Lemmas.Surface.TypeCompact

/-!
# The determinant of the link without components

The Seifert surfaces of the link of `ℝ³` without components are the closed connected surfaces of
`ℝ³`.  For a matrix `A` of the Seifert form of such a surface, `A - Aᵀ` is a matrix of the
intersection form of the surface, which is unimodular
(`Knot.det_seifertMatrix_sub_transpose_of_closed`), and then `A + Aᵀ` is unimodular as well, by
the Mayer–Vietoris argument for the two sides of the surface
(`Knot.natAbs_det_add_transpose_of_closed`).  The round sphere has the empty Seifert matrix
(`Knot.isSeifertMatrix_of_empty`).  So the link without components has the determinant `1`, and
no other.

## Main results

* `Knot.IsSeifertMatrix.natAbs_det_add_transpose_of_empty`: `det (A + Aᵀ) = ± 1` for every
  Seifert matrix `A` of the link without components.
* `Knot.isDeterminant_iff_of_empty`: the determinants of the link without components are the
  number `1` alone.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- **The Seifert matrices of the link without components.**  A Seifert matrix `A` of the link
of `ℝ³` without components is a matrix of the Seifert form of a closed connected surface, and
`A + Aᵀ` has determinant `1` or `-1`. -/
theorem IsSeifertMatrix.natAbs_det_add_transpose_of_empty
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix L A) : (A + A.transpose).det.natAbs = 1 := by
  obtain ⟨F, ν, ⟨⟨g, hType⟩, hint, -, hν, hunit, ho⟩, x₀, a, b, hsm, hb, hS⟩ := h
  have hL : L.carrier = ∅ := by simp [Link.carrier]
  have hint' : ∀ p ∈ F, IsSurfaceAt F p := fun p hp =>
    hint p ⟨hp, by rw [hL]; exact Set.notMem_empty p⟩
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have : ConnectedSpace F := hType.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface (C := ∅)
    (fun p hp => hint' p hp.1) (fun p hp => absurd hp (Set.notMem_empty p))
  exact natAbs_det_add_transpose_of_closed hF hint' hν hunit ho' a hsm b hb A hS
    (det_seifertMatrix_sub_transpose_of_closed hint' hν hunit ho' hType a hsm b hb A hS).2

/-- **The determinant of the link without components is `1`.**  A natural number `d` is a
determinant of the link of `ℝ³` without components if and only if `d = 1`. -/
theorem isDeterminant_iff_of_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (d : ℕ) :
    IsDeterminant L d ↔ d = 1 := by
  constructor
  · rintro ⟨r, A, hA, rfl⟩
    exact hA.natAbs_det_add_transpose_of_empty
  · rintro rfl
    exact ⟨0, 0, isSeifertMatrix_of_empty L 0, by
      simp [IsDeterminant.seifertMatrixDeterminant]⟩

end Knot
