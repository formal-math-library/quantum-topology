/-
The Arf invariant of a solvable knot.
-/
import Canon.Lemmas.Duality.ModTwo.Isotropic
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.HalfSolvable.CircleExtension
import Canon.Lemmas.Knot.HalfSolvable.ModTwoPages
import Canon.Lemmas.Knot.SeifertArf
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Knot.SpanType

/-!
# Solvable knots have Arf invariant zero

The zero surgery on a knot has a map to the circle whose levels near `1` are a Seifert surface with
a disc attached.  If it bounds a spin 4-manifold with the same first homology, the map extends, and
the quadratic form modulo two of the Seifert surface is zero on a subspace of half the dimension.

## Main results

* `Knot.IsSphereSeifertMatrix.seifertMatrixArf_eq_zero_of_isSolvable`.
-/

open AlgebraicTopology Matrix Metric Module Set TopManifold
open scoped Manifold

noncomputable section

namespace Knot

/-- **The Arf invariant of a solvable knot is zero.** -/
theorem IsSphereSeifertMatrix.seifertMatrixArf_eq_zero_of_isSolvable
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSphereSeifertMatrix K S) {m : ℕ} (h : IsSolvable m K) :
    IsArfInvariant.seifertMatrixArf S = 0 := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨Φ, rfl⟩ := hk.symm.exists_mapDiffeo_sphere
  obtain ⟨F, hFs⟩ := exists_isSeifertSurface k
  obtain ⟨g, hg⟩ := hFs.1
  obtain ⟨ν, S₀, hor, hon⟩ := hFs.exists_isSeifertMatrixOn hg
  obtain ⟨T, S₁, p, γ, hS₁, hT, hconn, hp⟩ := HalfSolvable.exists_isLevelSystem hor hon
  obtain ⟨T', M, _, W, _, i, hT', hM, hi⟩ := h
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed ((T.isZeroFramed_mapDiffeo_iff Φ).2 hT) hT'
    ((Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph (fun _ _ => rfl) _ _ _).2
      T.isDehnSurgery_zeroSurgerySpace) hM
  obtain ⟨hW, hWc, hie, hir, hH⟩ := hi.isH1Bordism.comp_homeomorph e
  have := hW.2.1
  have := hW.1.t2Space
  obtain ⟨c, f, hc, hci, -, -, hf, -⟩ := exists_circleExtension hW.1 hie hir hH (ι := Empty)
    (n := nofun) nofun (L := nofun) nofun nofun p 1
  set A : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod 2) := S₁.map (Int.castRingHom (ZMod 2))
  have hA : S₁ᵀ.map (Int.castRingHom (ZMod 2)) = Aᵀ := transpose_map
  rw [hA] at hp
  have hdet : IsUnit (A - Aᵀ).det := by
    rw [← transpose_map, ← Matrix.map_sub _ (map_sub _), ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact hS₁.isUnit_det_sub_transpose.map _
  have hN : ∀ y, (A - Aᵀ) *ᵥ y = 0 → y = 0 := fun y hy =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet) (hy.trans (mulVec_zero _).symm)
  obtain ⟨L, hL, hL0⟩ := ModTwo.exists_isotropic hp (fun y hy => hN y (by
    rw [transpose_transpose, ← neg_sub, neg_mulVec, neg_eq_zero] at hy
    exact hy)) hW hie hir hc hci hf
  obtain ⟨k', F', ν', hk', hS'⟩ := hS₁
  rw [hS.seifertMatrixArf_eq (S' := S₁) ⟨k', F', ν', hk.trans hk', hS'⟩]
  refine seifertMatrixArf_eq_zero_of_isotropic rfl hN (K := L) (by simpa using hL) fun y hy => ?_
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
  exact hL0 y hy

end Knot
