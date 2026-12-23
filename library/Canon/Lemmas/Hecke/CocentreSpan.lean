import Canon.Lemmas.Hecke.Induced
import Canon.Lemmas.Hecke.Tower
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The cycle products span the cocentre of the Hecke algebra

Modulo the commutators, every element of the Hecke algebra of type `A` is a linear combination of
products of Coxeter elements of consecutive blocks of strands, one product for each composition
of the number of strands.  The quadratic relation enters only through the normal form of the
Hecke algebra over the previous one, so the parameters are arbitrary.

The statement is given for one linear map with the trace property, as it is used for the closures
of braids in the annulus: it is enough to know its values on the elements `incl h * cw m p`, a
smaller algebra times a cycle on the remaining strands.

## Main results

* `HeckeAlgebraB.Induced.traceMap_mem_of_cw`: a linear map with the trace property takes all its
  values in a submodule that contains its values on the elements `incl h * cw m p`.
* `HeckeAlgebraB.Induced.eq_algebraMap_of_zero_strands`: on no strands there are only scalars.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- An element of the algebra on the strands up to `p` commutes with a word in the generators
from `p + 1` on. -/
theorem incl_mul_cw_comm {m p : ℕ} (hp : p + 1 ≤ m + 1) (y : HeckeAlgebraB R a b (p + 1)) :
    incl a b hp y * cw m (p + 1) = cw m (p + 1) * incl a b hp y := by
  induction y using induction_gen with
  | h1 => simp
  | hadd x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | hsmul r x hx => rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]
  | hmul i hi x hx =>
    have e : incl a b hp (gen p i) = gen m i := by
      rw [gen_of_lt hi, gen_of_lt (show i < m by omega), incl_T]
      rfl
    rw [map_mul, e, mul_assoc, hx, ← mul_assoc, gen_mul_cw_of_lt (by omega), mul_assoc]

/-- A submodule that contains the values of a linear map with the trace property on the elements
`incl h * cw m p` contains its values on the elements `incl w * cw m p`, where `w` uses one strand
more than `h`. -/
theorem traceMap_mem_aux {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ}
    (f : HeckeAlgebraB R a b (m + 1) →ₗ[R] M) (hf : ∀ x y, f (x * y) = f (y * x))
    (W : Submodule R M)
    (hW : ∀ (p : ℕ) (hp : p ≤ m) (h : HeckeAlgebraB R a b p),
      f (incl a b (hp.trans (Nat.le_succ m)) h * cw m p) ∈ W) :
    ∀ (p : ℕ) (hp : p ≤ m) (w : HeckeAlgebraB R a b (p + 1)),
      f (incl a b (Nat.succ_le_succ hp) w * cw m p) ∈ W := by
  intro p
  induction p with
  | zero =>
    intro hp w
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_one_strand w
    rw [AlgHom.commutes, ← AlgHom.commutes (incl a b (hp.trans (Nat.le_succ m))) r]
    exact hW 0 hp _
  | succ p ih =>
    intro hp w
    induction w using induction_up with
    | hup x =>
      rw [show incl a b (Nat.succ_le_succ hp) (up p x) =
        incl a b (hp.trans (Nat.le_succ m)) x from incl_incl a b _ _ x]
      exact hW (p + 1) hp x
    | hmid x y =>
      have hp' : p + 1 ≤ m + 1 := by omega
      have e1 : incl a b (Nat.succ_le_succ hp) (up p x) = incl a b hp' x := incl_incl a b _ _ x
      have e2 : incl a b (Nat.succ_le_succ hp) (up p y) = incl a b hp' y := incl_incl a b _ _ y
      have e3 : incl a b (Nat.succ_le_succ hp) (gen (p + 1) p : HeckeAlgebraB R a b _) =
          gen m p := by
        rw [gen_of_lt (show p < p + 1 by omega), gen_of_lt (show p < m by omega), incl_T]
        rfl
      rw [map_mul (incl a b _), map_mul (incl a b _), e1, e2, e3, mul_assoc, incl_mul_cw_comm hp' y, ← mul_assoc,
        mul_assoc (incl a b hp' x), ← cw_of_lt (show p < m by omega), hf, ← mul_assoc, ← map_mul (incl a b _)]
      exact ih (by omega) (y * x)
    | hadd x y hx hy =>
      rw [map_add, add_mul, map_add]
      exact W.add_mem hx hy

/-- A linear map with the trace property takes all its values in a submodule that contains its
values on the elements `incl h * cw m p`: modulo commutators these elements exhaust the algebra. -/
theorem traceMap_mem_of_cw {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ}
    (f : HeckeAlgebraB R a b (m + 1) →ₗ[R] M) (hf : ∀ x y, f (x * y) = f (y * x))
    (W : Submodule R M)
    (hW : ∀ (p : ℕ) (hp : p ≤ m) (h : HeckeAlgebraB R a b p),
      f (incl a b (hp.trans (Nat.le_succ m)) h * cw m p) ∈ W)
    (u : HeckeAlgebraB R a b (m + 1)) : f u ∈ W := by
  have h := traceMap_mem_aux f hf W hW m le_rfl u
  rwa [cw_of_le le_rfl, mul_one, incl_refl_apply] at h

/-- The Hecke algebra on zero strands consists of scalars. -/
theorem eq_algebraMap_of_zero_strands (x : HeckeAlgebraB R a b 0) :
    ∃ r : R, x = algebraMap R _ r := by
  induction x using induction_left with
  | h1 => exact ⟨1, (map_one _).symm⟩
  | hadd x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (map_add _ r s).symm⟩
  | hsmul r x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨r * s, by rw [map_mul, Algebra.smul_def]⟩
  | hmul i x hx => exact i.elim0

end Induced

end HeckeAlgebraB
