/-
Seifert surfaces and Seifert matrices of knots with Alexander polynomial one, and transport of
slice discs along rotations.
-/
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# Seifert data of a knot with Alexander polynomial one

A smooth knot `K` of the 3-sphere is, after a rotation `A`, the image of a knot `k` of `ℝ³`.  The
knot `k` has a Seifert surface `F` of some genus `g` and a matrix `S` of its Seifert form.  Then
`det (S - Sᵀ) = 1`, and if `1` is an Alexander polynomial of `K` then `det (T S - Sᵀ)` is a unit
of `ℤ[T;T⁻¹]`.  A slice disc of the rotated knot with infinite cyclic complement gives one of
`K`.

## Main results

* `Knot.exists_seifert_data_of_isAlexanderPolynomial_one`: the rotation, the surface, the matrix.
* `Knot.exists_sliceDisc_pi_one_int_of_rotate`: the slice disc is carried back by the rotation.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric Set LaurentPolynomial

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Every Alexander polynomial of a space one of whose Alexander polynomials is `1` is a unit. -/
theorem isUnit_of_isAlexanderPolynomial_one {C : Type*} [TopologicalSpace C]
    (h : Alexander.IsAlexanderPolynomial C (1 : ℤ[T;T⁻¹])) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial C Δ) : IsUnit Δ := by
  rcases h.associated_or hΔ with h | h
  · exact h.isUnit isUnit_one
  · exact (isUnit_map_iff (LaurentPolynomial.invert (R := ℤ)) _).1 (h.isUnit isUnit_one)

/-- A rotated knot has the Alexander polynomials of the knot. -/
theorem isAlexanderPolynomial_complement_rotate
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : K.IsotopicB (K.rotate A)) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    Alexander.IsAlexanderPolynomial ↥(K.rotate A).complement Δ := by
  obtain ⟨c, -⟩ := hA.exists_homeomorph_isPeripheralPair
  exact hΔ.of_homeomorph c.symm

/-- **Seifert data of a knot with Alexander polynomial one.**  A rotation `A` carries the knot
`K` onto the image of a knot `k` of `ℝ³`; the rotated knot again has Alexander polynomial one;
`k` has a Seifert surface `F` of genus `g` with positive unit normal `ν` and a matrix `S` of its
Seifert form with `det (S - Sᵀ) = 1` and `det (T S - Sᵀ)` a unit. -/
theorem exists_seifert_data_of_isAlexanderPolynomial_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹])) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℕ)
      (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      K.rotate A = k.toSphere ∧
      Alexander.IsAlexanderPolynomial ↥k.toSphere.complement (1 : ℤ[T;T⁻¹]) ∧
      IsSeifertSurface k F ∧ Surface.IsOfType F g 1 0 ∧
      IsSeifertMatrix.IsOrientedSurface k F ν ∧ IsSeifertMatrix.OnSurface F ν S ∧
      (S - S.transpose).det = 1 ∧
      IsUnit ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det := by
  obtain ⟨k, A, hk, hiso⟩ := K.exists_rotate_eq_toSphere
  have hk1 : Alexander.IsAlexanderPolynomial ↥k.toSphere.complement (1 : ℤ[T;T⁻¹]) :=
    hk ▸ isAlexanderPolynomial_complement_rotate K hiso hK
  obtain ⟨F, hF⟩ := exists_isSeifertSurface k
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨ν, S, hor, hon⟩ := hF.exists_isSeifertMatrixOn hg
  -- the Seifert form is unimodular
  have hS1 : (S - S.transpose).det = 1 := by
    obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := hor
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hon
    exact (det_seifertMatrix_sub_transpose k.isClosed_carrier hF.isCompact hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hg
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hSev).2
  -- the normalised Alexander polynomial is a unit, so the Seifert determinant is one
  obtain ⟨⟨Δ, hΔ, hΔn⟩, hdet⟩ := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix k.toSphere k
    (Link.IsotopicB.refl _) S ⟨F, ν, hor, hon⟩
  obtain ⟨hnorm, hdouble⟩ := Alexander.isConwayNormalized_det_seifert S hS1
  have hmap := (hdet Δ hΔ hΔn).trans hdouble.symm
  have hinj : Function.Injective (fun j : ℤ => 2 * j) := fun a b h => by
    simpa using h
  have hΔeq : Δ = (T (-(g : ℤ)) : ℤ[T;T⁻¹]) *
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det :=
    AddMonoidAlgebra.mapDomain_injective hinj hmap
  refine ⟨k, A, g, F, ν, S, hk, hk1, hF, hg, hor, hon, hS1, ?_⟩
  have h := isUnit_of_isAlexanderPolynomial_one hk1 hΔ
  rw [hΔeq] at h
  exact isUnit_of_mul_isUnit_right h

/-- A linear isometry of `ℝ⁴`, restricted to the closed unit ball. -/
noncomputable def closedBallRotation
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  A.toHomeomorph.subtype fun x => by simp

/-- **Slice discs are carried back by rotations.**  If the rotated knot bounds a slice disc of the
closed ball whose complement is path connected with infinite cyclic fundamental group, then so
does the knot. -/
theorem exists_sliceDisc_pi_one_int_of_rotate
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (h : ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      TopManifold.IsSliceDisc D
          {p | ∃ q ∈ (K.rotate A).carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ)) :
    ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      TopManifold.IsSliceDisc D {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  obtain ⟨D, hD, hpc, hpi⟩ := h
  set φ := closedBallRotation A.symm with hφ
  have hK : φ '' {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ (K.rotate A).carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, hqp⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      refine ⟨K i t, mem_iUnion.2 ⟨i, t, rfl⟩, ?_⟩
      show _ = A.symm _
      rw [← hqp]
      simp
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      refine ⟨φ.symm p, ⟨K.rotate A i t, mem_iUnion.2 ⟨i, t, rfl⟩, ?_⟩, φ.apply_symm_apply p⟩
      show _ = A.symm.symm _
      rw [← hqp]
      simp
  let e : ↥Dᶜ ≃ₜ ↥(φ '' D)ᶜ := φ.subtype fun x => by
    simp only [mem_compl_iff, φ.injective.mem_set_image]
  refine ⟨φ '' D, hK ▸ hD.image_homeomorph φ, e.surjective.pathConnectedSpace e.continuous,
    fun y => ?_⟩
  obtain ⟨g⟩ := hpi (e.symm y)
  exact ⟨(MulEquiv.ofBijective (FundamentalGroup.map (e.symm : C(↥(φ '' D)ᶜ, ↥Dᶜ)) y)
    (FundamentalGroup.map_homeomorph_bijective e.symm y)).trans g⟩

end Knot
