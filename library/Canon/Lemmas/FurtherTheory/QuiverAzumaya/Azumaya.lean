/-
The quantised quiver algebra over the big cell of the moment map.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CornerMinors
import Canon.Lemmas.Disproofs.QuantumQuiver.VanishingInvariant
import Canon.QuantumGroup.QuantumQuiver.BigCell

/-!
# The quantised quiver algebra over the big cell

Suppose that `D_q(Mat(Q, d))°` maps onto the matrices of size `ℓ ^ (Σ_e d_s d_t)` over the points
whose moment matrices have nonzero lower right corner minors.  Then it is an Azumaya algebra there,
and its centre is the image of the Frobenius embedding.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite
open scoped TensorProduct

section Corners

variable {R : Type*} [CommRing R]

/-- The corner blocks of the matrices of the big cell are invertible. -/
theorem hasCorners_of_mem_bigCell {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : M ∈ bigCell R n) :
    HasCorners M := by
  obtain ⟨U, L, hU, hL, hUd, hLd, rfl⟩ := h
  have := U.invertibleOfIsUnitDet hUd
  have := L.invertibleOfIsUnitDet hLd
  rw [← Matrix.mul_one U]
  exact hasCorners_one.mul_mul hU (Matrix.blockTriangular_inv_of_blockTriangular hU)
    (U.mul_nonsing_inv hUd) (U.nonsing_inv_mul hUd) hL
    (Matrix.blockTriangular_inv_of_blockTriangular hL) (L.mul_nonsing_inv hLd)
    (L.nonsing_inv_mul hLd)

end Corners

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

section Minors

variable [Fintype Q.I₀]

variable (Q d) in
/-- The product of the corner minors of the moment matrices. -/
def momentMinors : FramedCoordinateRing ℂ Q d :=
  ∏ v, cornerMinors (FramedCoordinateRing.momentMap ℂ Q d v)

/-- The value of the product at a point is a unit if and only if the corner blocks of the moment
matrices at the point are invertible. -/
theorem isUnit_map_momentMinors {S : Type*} [CommRing S] (f : FramedCoordinateRing ℂ Q d →+* S) :
    IsUnit (f (momentMinors Q d)) ↔
      ∀ v, HasCorners ((FramedCoordinateRing.momentMap ℂ Q d v).map f) := by
  rw [momentMinors, map_prod, IsUnit.prod_univ_iff]
  exact forall_congr' fun v => by rw [map_cornerMinors, isUnit_cornerMinors]

/-- The product of the corner minors is not zero: the moment matrices of some point are one. -/
theorem momentMinors_ne_zero : momentMinors Q d ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_factors_eq_one (Q := Q) (d := d)
  obtain ⟨x, -, hx⟩ := Disproofs.QuantumQuiver.exists_point_of_factors_eq_one M hM
  intro h
  have hu := (isUnit_map_momentMinors (x : FramedCoordinateRing ℂ Q d →+* ℂ)).2 fun v =>
    (hx v).symm ▸ hasCorners_one
  simp [h] at hu

end Minors

omit [DecidableEq Q.I₀] in
/-- The spanning family of exponents has the size of a matrix algebra. -/
theorem card_exponents (ℓ : ℕ) : Fintype.card (Q.Entry d → Fin ℓ) =
    Fintype.card (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) ^ 2 := by
  have h : Fintype.card (Q.Entry d) = (∑ e, d (Q.s e) * d (Q.t e)) * 2 := by
    simp [SourceTargetQuiver.Entry, Fintype.card_sigma, Fintype.sum_sum_type, mul_two,
      mul_comm (d (Q.t _))]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h, pow_mul]

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
    frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z)

/-- Over the points whose moment matrices have invertible corner blocks the algebra maps onto the
matrices of size `ℓ ^ (Σ_e d_s d_t)`. -/
def HasMatrixFibres : Prop :=
  letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
    (∀ v, HasCorners ((FramedCoordinateRing.momentMap ℂ Q d v).map x)) →
      HasMatrixPoint (DetLocalizedQuantumQuiverAlgebra q Q d)
        (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) (x : FramedCoordinateRing ℂ Q d →+* ℂ)

variable [Fintype Q.I₀] {hℓ hℓ1 hq hc} (H : HasMatrixFibres hℓ hℓ1 hq hc)

include H

/-- Then it maps onto these matrices where the product of the corner minors does not vanish. -/
theorem HasMatrixFibres.hasMatrixPoint (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : x (momentMinors Q d) ≠ 0) :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    HasMatrixPoint (DetLocalizedQuantumQuiverAlgebra q Q d)
      (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) (x : FramedCoordinateRing ℂ Q d →+* ℂ) :=
  H x ((isUnit_map_momentMinors (x : FramedCoordinateRing ℂ Q d →+* ℂ)).1 (IsUnit.mk0 _ hx))

/-- **The algebra is an Azumaya algebra over the big cell.** -/
theorem HasMatrixFibres.isAzumaya (S : Type*) [CommRing S] [Algebra (FramedCoordinateRing ℂ Q d) S]
    (hS : ∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map
      (algebraMap (FramedCoordinateRing ℂ Q d) S) ∈ bigCell S (d v)) :
    letI := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
    IsAzumaya S (S ⊗[FramedCoordinateRing ℂ Q d] DetLocalizedQuantumQuiverAlgebra q Q d) := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  obtain ⟨a, ha⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  have : Nonempty (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  exact isAzumaya_tensor_of_hasMatrixPoint (K := ℂ) ha (card_exponents ℓ) momentMinors_ne_zero
    one_ne_zero (fun c _ => one_dvd c) (g := 1) (fun x hx _ => H.hasMatrixPoint x hx) S
    ((isUnit_map_momentMinors _).2 fun v => hasCorners_of_mem_bigCell (hS v))

/-- **The centre of the algebra is the image of the Frobenius embedding.** -/
theorem HasMatrixFibres.range_eq_center : (frobeniusEmbedding Q d hℓ hℓ1 hq).range =
    Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  obtain ⟨a, ha⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  have : Nonempty (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  refine le_antisymm ?_ fun c hcen => ?_
  · rintro _ ⟨z, rfl⟩
    exact Subalgebra.mem_center_iff.2 fun a => (hc z a).symm
  · exact mem_range_algebraMap_of_hasMatrixPoint (K := ℂ) ha (card_exponents ℓ)
      momentMinors_ne_zero H.hasMatrixPoint (Subalgebra.mem_center_iff.1 hcen)

end FurtherTheory.QuiverAzumaya

end
