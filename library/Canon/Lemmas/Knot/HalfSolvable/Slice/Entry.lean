/-
The data with which the construction of a half-solution starts, and the criterion with which it
ends.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Manifold3.SurgeryHomology
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.OrzechProperty

/-!
# Seifert data of a knot

A knot with a given Seifert matrix is isotopic to the image of a knot of `ℝ³` with a connected
Seifert surface on which the Seifert form has this matrix.  If the knot is algebraically slice, a
basis adapted to the metaboliser is a frame with vanishing first block.  Solvability may be read on
that knot.  At the other end, a map of the zero surgery to a space with infinite
cyclic first homology is bijective on it as soon as it is onto.

## Main results

* `Knot.IsSphereSeifertMatrix.exists_onSurface`: the surface.
* `Knot.IsAlgebraicallySlice.exists_seifert_frame`: the surface and the frame.
* `Knot.IsSolvable.of_isotopicB`: solvability is an isotopy invariant.
* `Knot.HalfSolvable.bijective_zeroSurgery_of_surjective`: the criterion.
-/

open CategoryTheory AlgebraicTopology Metric Function
open scoped Manifold Matrix

noncomputable section

namespace Knot

variable {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The frame of a direct sum decomposition: a unimodular change of basis whose first columns
span the first summand. -/
private theorem exists_frame_of_isCompl {g : ℕ} {M N : Submodule ℤ (Fin (2 * g) → ℤ)}
    (hMN : IsCompl M N) (hM : Module.finrank ℤ M = g) :
    ∃ (Q : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ) (Q' : Matrix (Fin g ⊕ Fin g) (Fin (2 * g)) ℤ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ i, Q.col (.inl i) ∈ M := by
  have hN : Module.finrank ℤ N = g := by
    have h := (Submodule.prodEquivOfIsCompl M N hMN).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h
    omega
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ (Fin (2 * g) → ℤ) :=
    ((Module.finBasisOfFinrankEq ℤ M hM).prod (Module.finBasisOfFinrankEq ℤ N hN)).map
      (Submodule.prodEquivOfIsCompl M N hMN)
  refine ⟨(Pi.basisFun ℤ (Fin (2 * g))).toMatrix b, b.toMatrix (Pi.basisFun ℤ (Fin (2 * g))),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun i => ?_⟩
  have h : ((Pi.basisFun ℤ (Fin (2 * g))).toMatrix b).col (.inl i) = b (.inl i) :=
    funext fun j => by simp [Matrix.col, Module.Basis.toMatrix_apply]
  rw [h]
  simp [b]

/-- **Seifert data of a Seifert matrix.**  A knot with the Seifert matrix `V` is isotopic to the
image of a knot `k` of `ℝ³` with a connected Seifert surface, whose genus is half the size of `V`,
and `V` is congruent to a Seifert matrix `S` on it. -/
theorem IsSphereSeifertMatrix.exists_onSurface {r : ℕ} {V : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSphereSeifertMatrix K V) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (g : ℕ)
      (S P : Matrix (Fin r) (Fin r) ℤ),
      K.IsotopicB k.toSphere ∧ IsSeifertMatrix.IsOrientedSurface k F ν ∧
        Surface.IsOfType F g 1 0 ∧ IsSeifertMatrix.OnSurface F ν S ∧ r = 2 * g ∧
        (S - Sᵀ).det = 1 ∧ IsUnit P.det ∧ V = Pᵀ * S * P := by
  obtain ⟨k, F₀, ν₀, hk, ⟨hF₀, hν₀, hunit₀, ho₀⟩, a₀, S, P, hsm₀, hb₀, hS₀, hP, hV⟩ := h
  obtain ⟨F, ν, hor, hon⟩ := isSeifertMatrix_of_curves hF₀ hν₀ hunit₀ ho₀ hsm₀ hb₀ hS₀
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := id hor
  obtain ⟨x₀, a, b, hsm, hb, hS⟩ := id hon
  obtain ⟨hr, hdet⟩ := det_seifertMatrix_sub_transpose k.isClosed_carrier
    (isCompact_iff_compactSpace.2 hg.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hg
    (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hS
  exact ⟨k, F, ν, g, S, P, hk, hor, hg, hon, hr, hdet, hP, hV⟩

/-- **Seifert data of an algebraically slice knot.**  It is isotopic to the image of a knot `k` of
`ℝ³` with a connected Seifert surface of genus `g`, a Seifert matrix `S` on it and a frame `P` on
which `S - Sᵀ` is unimodular and the first block of `Pᵀ S P` vanishes. -/
theorem IsAlgebraicallySlice.exists_seifert_frame (h : IsAlgebraicallySlice K) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (g : ℕ)
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (P : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ),
      K.IsotopicB k.toSphere ∧ IsSeifertMatrix.IsOrientedSurface k F ν ∧
        Surface.IsOfType F g 1 0 ∧ IsSeifertMatrix.OnSurface F ν S ∧
        IsUnit (Pᵀ * (S - Sᵀ) * P).det ∧ (Pᵀ * S * P).toBlocks₁₁ = 0 := by
  obtain ⟨g, V, hK, M, N, hMN, hM, hzero⟩ := h
  obtain ⟨k, F, ν, g', S, P, hk, hor, hg', hon, hr, hdet, hP, hV⟩ := hK.exists_onSurface
  obtain rfl : g' = g := by omega
  obtain ⟨Q, Q', hQQ', hQ'Q, hQM⟩ := exists_frame_of_isCompl hMN hM
  have hskew : ∀ A : Matrix (Fin (2 * g')) (Fin (2 * g')) ℤ,
      (P * Q)ᵀ * A * (P * Q) = Qᵀ * (Pᵀ * A * P) * Q := fun A => by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨k, F, ν, g', S, P * Q, hk, hor, hg', hon, ?_, ?_⟩
  · rw [hskew]
    set Y := Pᵀ * (S - Sᵀ) * P with hY
    have hYu : IsUnit Y.det := by
      simp [hY, hdet, hP.mul hP, Matrix.det_transpose]
    refine Matrix.isUnit_det_of_right_inverse (B := Q' * Y⁻¹ * Q'ᵀ) ?_
    calc Qᵀ * Y * Q * (Q' * Y⁻¹ * Q'ᵀ) = Qᵀ * (Y * (Q * Q') * Y⁻¹) * Q'ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (Q' * Q)ᵀ := by
          rw [hQQ', Matrix.mul_one, Matrix.mul_nonsing_inv _ hYu, Matrix.mul_one,
            Matrix.transpose_mul]
      _ = 1 := by rw [hQ'Q, Matrix.transpose_one]
  · rw [hskew, ← hV]
    ext i j
    show (Qᵀ * V * Q) (.inl i) (.inl j) = 0
    rw [← hzero _ (hQM i) _ (hQM j)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.col,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Solvability is an isotopy invariant. -/
theorem IsSolvable.of_isotopicB {m : ℕ} (h : IsSolvable m J) (hKJ : K.IsotopicB J) :
    IsSolvable m K :=
  h.of_concordant (Link.IsotopicB.concordant hKJ).symm

/-- A map of the zero surgery of a knot to a space with infinite cyclic first homology that is
onto on the first homology is bijective on it. -/
theorem HalfSolvable.bijective_zeroSurgery_of_surjective {T : Tube K} (hT : T.IsZeroFramed)
    {W : Type} [TopologicalSpace W] (i : C(T.ZeroSurgerySpace, W))
    (hW : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) ≃ₗ[ℤ] ℤ))
    (hi : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i))) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)) := by
  obtain ⟨e⟩ := hW
  obtain ⟨e₀⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_homologyOne_addEquiv_int hT
  let E : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T.ZeroSurgerySpace)) ≃ₗ[ℤ] ℤ :=
    e₀.toIntLinearEquiv
  set f := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)).hom
  let ψ : ℤ →ₗ[ℤ] ℤ := e.toLinearMap ∘ₗ f ∘ₗ E.symm.toLinearMap
  have hψ : Injective ψ := OrzechProperty.injective_of_surjective_endomorphism ψ
    (e.surjective.comp (hi.comp E.symm.surjective))
  refine ⟨fun x y hxy => E.injective (hψ ?_), hi⟩
  show e (f (E.symm (E x))) = e (f (E.symm (E y)))
  rw [E.symm_apply_apply, E.symm_apply_apply]
  exact congrArg e hxy

end Knot
