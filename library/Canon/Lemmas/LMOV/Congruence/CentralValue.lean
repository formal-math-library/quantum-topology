/-
The values of central elements on the shapes, in the ring.
-/
import Canon.Lemmas.Hecke.Seminormal.FullTwist
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.LMOV.Congruence.PowerSum

/-!
# The values of central elements on the shapes

A central element of the Hecke algebra over a ring `R` acts on the block of a diagram `ν` of a
field with admissible image of `t` by the image of an element of `R`: the standard trace of its
product with the quasi-idempotent of `ν`.  The full twist acts by a power of `s` given by the
content sum of `ν`.

## Main results

* `LMOV.Congruence.exists_centralValue`: the value of a central element.
* `LMOV.Congruence.blockTrace_bundleTwist_mul`: the value of the full twist.
-/

noncomputable section

namespace LMOV.Congruence

open Finset Braid HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable {R : Type*} [CommRing R] (s : Rˣ) {K : Type*} [Field K] (f : R →+* K)
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2))) {N m : ℕ}

/-- The image of a central element commutes with all elements. -/
theorem mapUnit_mul_comm {c : Hk s N} (hc : ∀ g, c * g = g * c)
    (x : HeckeAlgebraB K ((Units.map (f : R →* K) (s ^ 2) : K) - 1)
      (Units.map (f : R →* K) (s ^ 2)) N) :
    mapUnit f (s ^ 2) N c * x = x * mapUnit f (s ^ 2) N c := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => exact (Algebra.commutes r _).symm
  | gen i => rw [← mapUnit_T, ← map_mul, ← map_mul, hc]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- An element that commutes with all elements is diagonal in the seminormal representation. -/
theorem seminormalRep_apply_of_comm {t : Kˣ} (hK : Admissible t)
    {c : HeckeAlgebraB K ((t : K) - 1) t N} (hc : ∀ x, c * x = x * c) {U V : Std N} (h : U ≠ V) :
    seminormalRep hK N c U V = 0 := by
  have h1 := congrFun (congrFun (congrArg (seminormalRep hK N) (hc (matUnit hK V V))) U) V
  rw [map_mul, map_mul, seminormalRep_matUnit hK rfl, Matrix.mul_single_apply_same, mul_one,
    Matrix.single_mul_apply_of_ne (h := h)] at h1
  exact h1

/-- An element that commutes with all elements has one diagonal entry on every shape. -/
theorem seminormalRep_apply_self_of_comm {t : Kˣ} (hK : Admissible t)
    {c : HeckeAlgebraB K ((t : K) - 1) t N} (hc : ∀ x, c * x = x * c) {U V : Std N}
    (h : U.shape = V.shape) : seminormalRep hK N c U U = seminormalRep hK N c V V := by
  have h1 := congrFun (congrFun (congrArg (seminormalRep hK N) (hc (matUnit hK U V))) U) V
  rw [map_mul, map_mul, seminormalRep_matUnit hK h, Matrix.mul_single_apply_same, mul_one,
    Matrix.single_mul_apply_same, one_mul] at h1
  exact h1

variable [DecidableEq YoungDiagram]

/-- A central element multiplies the block trace of a shape by its diagonal entry there. -/
theorem blockTrace_central_mul {c : Hk s N} (hc : ∀ g, c * g = g * c) (g : Hk s N) {U : Std N}
    {ν : YoungDiagram} (hU : U.shape = ν) :
    Matrix.blockTrace (seminormalRep ht N (mapUnit f (s ^ 2) N (c * g))) Std.shape ν =
      seminormalRep ht N (mapUnit f (s ^ 2) N c) U U *
        Matrix.blockTrace (seminormalRep ht N (mapUnit f (s ^ 2) N g)) Std.shape ν := by
  rw [Matrix.blockTrace, Matrix.blockTrace, mul_sum]
  refine sum_congr rfl fun V hV => ?_
  rw [map_mul, map_mul, Matrix.mul_apply, Fintype.sum_eq_single V fun W hW => by
      rw [seminormalRep_apply_of_comm ht (mapUnit_mul_comm s f hc) hW.symm, zero_mul],
    seminormalRep_apply_self_of_comm ht (mapUnit_mul_comm s f hc)
      ((mem_filter.1 hV).2.trans hU.symm)]

variable [CharZero K]

/-- **The value of a central element.** On the block of every diagram a central element acts by
the image of an element of the ring. -/
theorem exists_centralValue {c : Hk s (m + 1)} (hc : ∀ g, c * g = g * c) :
    ∃ ω : YoungDiagram → R, ∀ ν : YoungDiagram, ν.card = m + 1 → ∀ g,
      Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) (c * g))) Std.shape ν =
        f (ω ν) *
          Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g))
            Std.shape ν := by
  suffices h : ∀ ν : YoungDiagram, ν.card = m + 1 → ∃ a : R, ∀ g,
      Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) (c * g))) Std.shape ν =
        f a * Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g))
          Std.shape ν by
    choose a ha using h
    exact ⟨fun ν => if h : ν.card = m + 1 then a ν h else 0, fun ν hν g => by
      simpa only [dif_pos hν] using ha ν hν g⟩
  intro ν hν
  obtain ⟨y, -, -, hy⟩ := exists_shapeElt s f ht hν
  obtain ⟨U, hU, -⟩ := exists_std_rowReading ν hν
  refine ⟨stdTrace s (m + 1) (c * y), fun g => ?_⟩
  rw [blockTrace_central_mul s f ht hc g hU, map_stdTrace_eq_sum s f ht,
    sum_eq_single_of_mem ν (mem_diagramsOfSize.2 hν) fun μ hμ hne => by
      obtain ⟨V, hV, -⟩ := exists_std_rowReading μ (mem_diagramsOfSize.1 hμ)
      rw [blockTrace_central_mul s f ht hc y hV, hy, if_neg hne, mul_zero, zero_mul],
    blockTrace_central_mul s f ht hc y hU, hy, if_pos rfl,
    mul_inv_cancel_right₀ (map_hookScalar_ne_zero s f ht ν)]

omit [DecidableEq YoungDiagram] [CharZero K] in
/-- The contents along a standard tableau add up to the content sum of the diagram. -/
theorem sum_content_eq (U : Std N) :
    ∑ j, U.content j = ∑ c ∈ U.shape.cells, ((c.2 : ℤ) - c.1) := by
  refine sum_bij (fun j _ => U.box j) (fun j _ => Std.mem_shape.2 ⟨j, rfl⟩)
    (fun i _ j _ h => U.isStdSeq.1 h) (fun c hc => ?_) fun j _ => rfl
  obtain ⟨j, hj⟩ := Std.mem_shape.1 hc
  exact ⟨j, mem_univ j, hj⟩

omit [DecidableEq YoungDiagram] [CharZero K] in
/-- A product of the first crossings is a power of `s⁻¹` times the product of the generators. -/
theorem mapUnit_crossHom_ascProd (k : ℕ) (hk : k ≤ N - 1) :
    mapUnit f (s ^ 2) N (crossHom s N (Garside.ascProd (BraidGroup.σNat N) k) : Hk s N) =
      f ((s⁻¹ ^ k : Rˣ) : R) • braidHom _ _ N (Garside.ascProd (BraidGroup.σNat N) k) := by
  induction k with
  | zero =>
    rw [show Garside.ascProd (BraidGroup.σNat N) 0 = 1 from rfl]
    simp only [map_one, Units.val_one, pow_zero]
    exact (one_smul K _).symm.trans (congrArg _ (map_one (braidHom _ _ N)).symm)
  | succ k ih =>
    rw [Garside.ascProd_succ, map_mul, Units.val_mul, map_mul, ih (by omega), map_mul,
      braidHom_σNat (show k < N - 1 by omega)]
    have h : (crossHom s N (BraidGroup.σNat N k) : Hk s N) =
        ((s⁻¹ : Rˣ) : R) • T _ _ (⟨k, by omega⟩ : Fin (N - 1)) := by
      rw [BraidGroup.σNat_of_lt (show k < N - 1 by omega), crossHom, BraidGroup.lift_σ]
      rfl
    rw [h, mapUnit_smul, mapUnit_T, genN_of_lt _ _ (show k < N - 1 by omega), smul_mul_smul_comm,
      ← map_mul, ← Units.val_mul, ← pow_succ]

omit [CharZero K] in
/-- **The value of the full twist.** On the block of `ν` it is `s` to the power twice the content
sum of `ν`. -/
theorem blockTrace_bundleTwist_mul (g : Hk s (m + 1)) (ν : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1)
        ((bundleTwist s (m + 1) : Hk s (m + 1)) * g))) Std.shape ν =
      f ((s ^ (2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1)) : Rˣ) : R) *
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g)) Std.shape ν := by
  have h1 : mapUnit f (s ^ 2) (m + 1) (bundleTwist s (m + 1) : Hk s (m + 1)) =
      f ((s⁻¹ ^ (m * (m + 1)) : Rˣ) : R) • braidHom _ _ (m + 1)
        (Garside.halfTwist (BraidGroup.σNat (m + 1)) m ^ 2) := by
    refine (map_pow (mapUnit f (s ^ 2) (m + 1)) _ _).trans ?_
    refine (congrArg (· ^ (m + 1)) (mapUnit_crossHom_ascProd s f (N := m + 1) m le_rfl)).trans ?_
    rw [smul_pow, ← map_pow f, ← map_pow (braidHom _ _ (m + 1)),
      (artinFamily_σNat (m + 1)).ascProd_pow_succ_eq (by omega), pow_mul]
    simp only [Units.val_pow_eq_pow_val]
  rw [Matrix.blockTrace, Matrix.blockTrace, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [map_mul, map_mul, h1, map_smul,
    seminormalRep_braidHom_halfTwist_sq ht (Nat.lt_succ_self m), ← Matrix.diagonal_smul,
    Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul, ← map_zp, ← map_mul]
  refine congrArg (f · * _) ?_
  rw [zp, ← Units.val_mul, Units.val_inj, sum_add_distrib]
  have hsum : (∑ j : Fin (m + 1), (j.val : ℤ)) * 2 = (m : ℤ) * (m + 1) := by
    have h := Finset.sum_range_id_mul_two (m + 1)
    rw [Finset.sum_range, Nat.add_sub_cancel] at h
    exact_mod_cast h.trans (mul_comm _ _)
  have hc : ∑ j : Fin (m + 1), U.content (Fin.castLE (Nat.lt_succ_self m) j) =
      ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1) := by
    rw [← (mem_filter.1 hU).2]
    exact sum_content_eq U
  rw [hc, ← zpow_natCast s 2, ← zpow_mul, inv_pow, ← zpow_natCast s (m * (m + 1)), ← zpow_neg,
    ← zpow_add]
  congr 1
  push_cast
  linear_combination hsum

omit [CharZero K] in
/-- The value of the inverse of the full twist. -/
theorem blockTrace_bundleTwist_inv_mul (g : Hk s (m + 1)) (ν : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1)
        (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) * g))) Std.shape ν =
      f (((s ^ (2 * ∑ c ∈ ν.cells, ((c.2 : ℤ) - c.1)))⁻¹ : Rˣ) : R) *
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) g)) Std.shape ν := by
  have h := blockTrace_bundleTwist_mul s f ht
    ((((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) * g) ν
  rw [Units.mul_inv_cancel_left] at h
  rw [h, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]

end LMOV.Congruence
