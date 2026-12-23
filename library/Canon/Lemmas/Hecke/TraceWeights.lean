import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.Lemmas.Hecke.TowerBaseChange

/-!
# The weights of the Ocneanu trace are generically nonzero

At the parameter `z = 0` the form `(x, y) ↦ tr (y * x)` of the Ocneanu trace is nondegenerate as
soon as `b` is a unit, because the conditional expectation then reads off the last coordinate over
the algebra one step below.  The trace commutes with homomorphisms of the ground rings.  Hence,
for an admissible parameter `t`, the weight `tr (E U U)` of a diagonal matrix unit is not zero as
soon as it can be specialised to `z = 0`; this is the case for a parameter `z` that is
transcendental over a field containing `t`.

## Main results

* `HeckeAlgebraB.Induced.eq_zero_of_forall_trGen_zero`: nondegeneracy at `z = 0`.
* `HeckeAlgebraB.Induced.trGen_mapRingHom`: the trace commutes with ring homomorphisms.
* `HeckeAlgebraB.ContentRep.trGen_matUnit_self_ne_zero`: the weights are not zero.
-/

namespace HeckeAlgebraB

namespace Induced

section Nondegenerate

variable {R : Type*} [CommRing R] {a b : R}

/-- An element that carries the slot `p` of every family to the last slot, multiplied by a power
of `b`. -/
theorem exists_rho_last (m : ℕ) : ∀ (d p : ℕ), p + d = m + 1 →
    ∃ u : HeckeAlgebraB R a b (m + 1 + 1), ∀ v : M0 (R := R) (a := a) (b := b) m,
      ((rho m u v : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) (m + 1) =
        b ^ d • (v : ℕ → HeckeAlgebraB R a b (m + 1)) p
  | 0, p, h => ⟨1, fun v => by
      rw [map_one, pow_zero, one_smul, show p = m + 1 by omega, Module.End.one_apply]⟩
  | d + 1, p, h => by
    obtain ⟨u, hu⟩ := exists_rho_last m d (p + 1) (by omega)
    exact ⟨u * gen (m + 1) p, fun v => by
      rw [map_mul, Module.End.mul_apply, hu, rho_gen (show p ≤ m by omega), Lraw_succ, smul_smul,
        ← pow_succ]⟩

/-- **Nondegeneracy at `z = 0`.**  When `b` is a unit, only zero pairs to zero with every element
under the Ocneanu trace with parameter `0`. -/
theorem eq_zero_of_forall_trGen_zero (hb : IsUnit b) : ∀ (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)),
    (∀ y : HeckeAlgebraB R a b (m + 1), trGen (0 : R) m (y * x) = 0) → x = 0
  | 0, x, h => by
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_one_strand x
    have h1 := h 1
    rw [one_mul] at h1
    have h2 : r = 0 := by
      simpa [trGen] using h1
    rw [h2, map_zero]
  | m + 1, x, h => by
    rw [← Phi_psi m x, Phi_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_range.1 hp
    obtain ⟨u, hu⟩ := exists_rho_last (R := R) (a := a) (b := b) m (m + 1 - p) p (by omega)
    rw [eq_zero_of_forall_trGen_zero hb m ((psi m x : ℕ → HeckeAlgebraB R a b (m + 1)) p)
      (fun y => ?_), map_zero, mul_zero]
    have h1 := h (up m y * u)
    rw [mul_assoc, trGen_succ, eps_up_mul, eps_apply, zero_smul, add_zero, psi_apply, map_mul (rho m),
      Module.End.mul_apply, ← psi_apply, hu, mul_smul_comm, map_smul, smul_eq_mul] at h1
    exact (hb.pow _).mul_right_eq_zero.1 h1

end Nondegenerate

section BaseChange

variable {P K : Type*} [CommRing P] [CommRing K] (φ : P →+* K) {a b : P}

/-- **The trace commutes with homomorphisms of the ground ring.** -/
theorem trGen_mapRingHom (z : P) : ∀ (m : ℕ) (x : HeckeAlgebraB P a b (m + 1)),
    trGen (φ z) m (mapRingHom φ a b (m + 1) x) = φ (trGen z m x)
  | 0, x => by
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_one_strand x
    rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, map_smul, map_smul, trGen_one,
      trGen_one]
    simp
  | m + 1, x => by
    induction x using induction_up with
    | hup y => rw [mapRingHom_up, trGen_up, trGen_up, trGen_mapRingHom z m y]
    | hmid y y' =>
      rw [map_mul (mapRingHom φ a b _), map_mul (mapRingHom φ a b _), mapRingHom_up, mapRingHom_up,
        mapRingHom_gen φ (Nat.lt_succ_self m), trGen_mid, trGen_mid, ← map_mul (mapRingHom φ a b _),
        trGen_mapRingHom z m, map_mul φ]
    | hadd u v hu hv => simp only [map_add, hu, hv]

/-- The trace is unchanged by the identification of Hecke algebras with equal parameters. -/
theorem trGen_congrParam {R : Type*} [CommRing R] {a a' b b' : R} (ha : a = a') (hb : b = b')
    (z : R) (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    trGen z m (congrParam (m + 1) ha hb x) = trGen z m x := by
  subst ha hb
  rfl

end BaseChange

end Induced

namespace ContentRep

open YoungDiagram Induced

variable {R R' : Type*} [CommRing R] [CommRing R'] {t : Rˣ}

/-- The trace commutes with the map of Hecke algebras with relation `(T - t) (T + 1) = 0`. -/
theorem trGen_mapUnit (f : R →+* R') (z : R) {m : ℕ}
    (x : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    trGen (f z) m (mapUnit f t (m + 1) x) = f (trGen z m x) :=
  (trGen_congrParam _ _ (f z) m _).trans (trGen_mapRingHom f z m x)

/-- The map induced by a ring homomorphism sends matrix units to matrix units. -/
theorem mapUnit_matUnit (f : R →+* R') (ht : Admissible t) {m : ℕ} (U V : Std m) :
    mapUnit f t m (matUnit ht U V) = matUnit (ht.map f) U V := by
  apply seminormalRep_injective (ht.map f) m
  rw [seminormalRep_mapUnit f ht]
  by_cases h : U.shape = V.shape
  · rw [seminormalRep_matUnit ht h, seminormalRep_matUnit (ht.map f) h, Matrix.map_single, map_one]
  · rw [matUnit_of_shape_ne ht h, matUnit_of_shape_ne (ht.map f) h, map_zero, map_zero,
      Matrix.map_zero _ (map_zero _)]

/-- A diagonal matrix unit cuts an element down to its diagonal seminormal entry. -/
theorem matUnit_self_mul_mul_matUnit_self (ht : Admissible t) {m : ℕ} (U : Std m)
    (y : HeckeAlgebraB R ((t : R) - 1) t m) :
    matUnit ht U U * y * matUnit ht U U = seminormalRep ht m y U U • matUnit ht U U := by
  classical
  apply seminormalRep_injective ht m
  rw [map_mul, map_mul, map_smul, seminormalRep_matUnit ht rfl, Matrix.single_mul_mul_single,
    Matrix.smul_single]
  simp

/-- The weights are not zero at `z = 0`. -/
theorem trGen_zero_matUnit_self_ne_zero [Nontrivial R] (ht : Admissible t) {m : ℕ}
    (U : Std (m + 1)) : trGen (0 : R) m (matUnit ht U U) ≠ 0 := by
  classical
  intro h
  have hzero : matUnit ht U U = 0 := by
    refine eq_zero_of_forall_trGen_zero t.isUnit m _ fun y => ?_
    have e := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := U) rfl rfl
    rw [if_pos rfl] at e
    rw [← e, ← mul_assoc, trGen_comm, ← mul_assoc, matUnit_self_mul_mul_matUnit_self, map_smul, h,
      smul_zero]
  have h1 := seminormalRep_matUnit ht (rfl : U.shape = U.shape)
  rw [hzero, map_zero] at h1
  simpa using congrFun (congrFun h1 U) U

/-- **The weights are generically not zero.**  If `z` can be specialised to `0` by a homomorphism
of the ground ring into a nontrivial ring, the weight of every diagonal matrix unit is not zero,
and it stays so under an injective homomorphism of the ground ring. -/
theorem trGen_matUnit_self_ne_zero {K : Type*} [CommRing K] [Nontrivial R'] (ε : R →+* R') {z : R}
    (hz : ε z = 0) {φ : R →+* K} (hφ : Function.Injective φ) (ht : Admissible t) {m : ℕ}
    (U : Std (m + 1)) : trGen (φ z) m (matUnit (ht.map φ) U U) ≠ 0 := by
  rw [← mapUnit_matUnit φ ht, trGen_mapUnit]
  intro h
  refine trGen_zero_matUnit_self_ne_zero (ht.map ε) U ?_
  have e := trGen_mapUnit ε z (matUnit ht U U)
  rw [mapUnit_matUnit ε ht, hz, hφ (h.trans (map_zero φ).symm), map_zero] at e
  exact e

end ContentRep

end HeckeAlgebraB
