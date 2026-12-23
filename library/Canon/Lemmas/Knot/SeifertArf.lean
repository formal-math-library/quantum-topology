/-
The Arf invariant of the Seifert matrices of a knot of the 3-sphere.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.ArfLink
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The Arf invariant of Seifert matrices in the 3-sphere

The Arf invariant of a Seifert matrix of a knot of the 3-sphere depends only on the knot, and it is
zero when the quadratic form modulo two is zero on a subspace of half the dimension.

## Main results

* `Knot.IsSphereSeifertMatrix.seifertMatrixArf_eq`.
* `Knot.seifertMatrixArf_eq_zero_of_isotropic`.
-/

open Matrix Metric Module QuadraticForm
open scoped Manifold

noncomputable section

namespace Knot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of a matrix is the product of a vector with its image. -/
theorem toQuadraticForm'_apply (M : Matrix ι ι (ZMod 2)) (x : ι → ZMod 2) :
    M.toQuadraticForm' x = x ⬝ᵥ M *ᵥ x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply']

/-- A change of basis does not change the Arf invariant of a matrix. -/
theorem seifertMatrixArf_transpose_mul_mul (S : Matrix ι ι ℤ) {P : Matrix ι ι ℤ}
    (hP : IsUnit P.det) :
    IsArfInvariant.seifertMatrixArf (Pᵀ * S * P) = IsArfInvariant.seifertMatrixArf S := by
  rw [IsArfInvariant.seifertMatrixArf, IsArfInvariant.seifertMatrixArf, arfInvariant_eq_signClass,
    arfInvariant_eq_signClass]
  congr 1
  set P' : Matrix ι ι (ZMod 2) := P.map (Int.castRingHom (ZMod 2))
  have hP' : IsUnit P' := by
    rw [isUnit_iff_isUnit_det]
    have h := hP.map (Int.castRingHom (ZMod 2))
    rwa [RingHom.map_det] at h
  have hmap : (Pᵀ * S * P).map (Int.cast : ℤ → ZMod 2) =
      P'ᵀ * S.map (Int.castRingHom (ZMod 2)) * P' := by
    change (Pᵀ * S * P).map (Int.castRingHom (ZMod 2)) = _
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
  refine signedCount_congr _ _ (Equiv.ofBijective P'.mulVec
    ⟨mulVec_injective_iff_isUnit.2 hP', mulVec_surjective_iff_isUnit.2 hP'⟩) fun v => ?_
  rw [hmap, toQuadraticForm'_apply, toQuadraticForm'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_transpose, dotProduct_comm v, ← dotProduct_mulVec, dotProduct_comm]
  rfl

/-- **Isotropic subspaces of half the dimension.**  The Arf invariant of a matrix is zero if the
quadratic form modulo two is zero on a subspace of at least half the dimension and the difference
with the transposed matrix is invertible modulo two. -/
theorem seifertMatrixArf_eq_zero_of_isotropic {S : Matrix ι ι ℤ} {M : Matrix ι ι (ZMod 2)}
    (hM : S.map (Int.castRingHom (ZMod 2)) = M) (hN : ∀ y, (M - Mᵀ) *ᵥ y = 0 → y = 0)
    {K : Submodule (ZMod 2) (ι → ZMod 2)} (hK : Fintype.card ι ≤ 2 * finrank (ZMod 2) K)
    (h0 : ∀ y ∈ K, y ⬝ᵥ M *ᵥ y = 0) : IsArfInvariant.seifertMatrixArf S = 0 := by
  set Q := M.toQuadraticForm'
  have hQ : ∀ y ∈ K, Q y = 0 := fun y hy => (toQuadraticForm'_apply M y).trans (h0 y hy)
  have hpolar : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (M - Mᵀ) *ᵥ y := fun x y => by
    rw [QuadraticMap.polar, toQuadraticForm'_apply, toQuadraticForm'_apply, toQuadraticForm'_apply,
      mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, sub_mulVec, dotProduct_sub,
      mulVec_transpose, dotProduct_comm x (y ᵥ* M), ← dotProduct_mulVec,
      CharTwo.sub_eq_add (x ⬝ᵥ _)]
    ring
  let B : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) := Q.polarBilin
  have hBr : ∀ y, (∀ x, QuadraticMap.polar Q x y = 0) → y = 0 := fun y hy =>
    hN y (dotProduct_eq_zero _ fun x => by rw [dotProduct_comm, ← hpolar, hy])
  have hB : B.Nondegenerate :=
    ⟨fun y hy => hBr y fun x => (QuadraticMap.polar_comm Q x y).trans (hy x), hBr⟩
  have hle : K ≤ B.orthogonal K := fun y hy x hx => by
    change QuadraticMap.polar Q x y = 0
    rw [QuadraticMap.polar, hQ _ (K.add_mem hx hy), hQ x hx, hQ y hy]
    rfl
  have hKe : K = B.orthogonal K := Submodule.eq_of_le_of_finrank_le hle (by
    rw [LinearMap.BilinForm.finrank_orthogonal hB, finrank_fintype_fun_eq_card]
    omega)
  rw [IsArfInvariant.seifertMatrixArf, arfInvariant_eq_signClass,
    show S.map (Int.cast : ℤ → ZMod 2) = M from hM, signedCount_of_lagrangian Q K hQ fun v hv => by
      rw [hKe]
      exact fun x hx => (QuadraticMap.polar_comm Q x v).trans (hv x hx)]
  exact signClass_of_pos (by exact_mod_cast Nat.card_pos)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r r' : ℕ}

/-- A Seifert matrix in the sphere has the Arf invariant of a Seifert matrix in space. -/
theorem IsSphereSeifertMatrix.exists_isSeifertMatrix {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S₀ : Matrix (Fin r) (Fin r) ℤ),
      K.IsotopicB k.toSphere ∧ IsSeifertMatrix k S₀ ∧
        IsArfInvariant.seifertMatrixArf S = IsArfInvariant.seifertMatrixArf S₀ := by
  obtain ⟨k, F, ν, hk, ⟨hF, hν, hν1, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hS
  exact ⟨k, S₀, hk, isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS₀,
    seifertMatrixArf_transpose_mul_mul S₀ hP⟩

/-- **The Seifert matrices of a knot of the 3-sphere have the same Arf invariant.** -/
theorem IsSphereSeifertMatrix.seifertMatrixArf_eq {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSphereSeifertMatrix K S)
    (hS' : IsSphereSeifertMatrix K S') :
    IsArfInvariant.seifertMatrixArf S = IsArfInvariant.seifertMatrixArf S' := by
  obtain ⟨k, S₀, hk, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, h⟩ := hS.exists_isSeifertMatrix
  obtain ⟨k', S₀', hk', h₀', h'⟩ := hS'.exists_isSeifertMatrix
  rw [h, h']
  exact IsSeifertMatrix.seifertMatrixArf_eq one_pos (exists_seifertSurface_of_isotopic
    (Link.isotopic_of_isotopic_toSphere (hk.symm.trans hk')) hF hint hedge hν h1 ho hon) h₀'

end Knot
