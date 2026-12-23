import Canon.Lemmas.FockGoncharov.ModuliStack.ProjectiveLinear
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Automorphisms of matrix algebras are conjugations

Near every prime of a ring an automorphism of its algebra of matrices is conjugation by an
invertible matrix, which is unique up to a unit.  It keeps the upper triangular matrices exactly
when the matrix is upper triangular.

## Main results

* `FockGoncharov.MatrixAut.conj_surjective`: over a local ring every automorphism is a conjugation.
* `FockGoncharov.MatrixAut.exists_map_away_eq_conj`: over any ring this holds near every prime.
* `FockGoncharov.MatrixAut.conj_eq_conj_iff`: the matrix is unique as an element of `PGL_m`.
* `FockGoncharov.MatrixAut.conj_mem_borel_iff`: the upper triangular case.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov.MatrixAut

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem conj_apply (g : GL (Fin m) R) (x : Matrix (Fin m) (Fin m) R) :
    conj g x = g * x * (g⁻¹ : GL (Fin m) R) :=
  rfl

/-- An automorphism with `e(x) g = g x` is conjugation by `g`. -/
theorem eq_conj_of_mul_eq {e : MatrixAut m R} {g : GL (Fin m) R}
    (h : ∀ x, e x * (g : Matrix (Fin m) (Fin m) R) = g * x) : e = conj g :=
  AlgEquiv.ext fun x => by
    rw [conj_apply, ← h, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem map_conj (f : R →+* S) (g : GL (Fin m) R) :
    map f (conj g) = conj (GeneralLinearGroup.map f g) := by
  refine ext_map f fun x => ?_
  rw [map_apply_map, conj_apply, conj_apply, Matrix.map_mul, Matrix.map_mul]
  rfl

/-- Two invertible matrices give the same conjugation exactly when they agree in `PGL_m`. -/
theorem conj_eq_conj_iff {u v : GL (Fin m) R} :
    conj u = conj v ↔ ProjGenLinGroup.mk u = ProjGenLinGroup.mk v := by
  have h (u : GL (Fin m) R) : conj u = 1 ↔ ProjGenLinGroup.mk u = 1 := by
    rw [ProjGenLinGroup.mk_eq_one]
    refine ⟨fun h => Subgroup.mem_center_iff.2 fun g => Units.ext ?_, fun h => ?_⟩
    · have := congrArg (· * (u : Matrix (Fin m) (Fin m) R))
        (DFunLike.congr_fun h (g : Matrix (Fin m) (Fin m) R))
      simpa [conj_apply, mul_assoc] using this.symm
    · obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 h
      refine (eq_conj_of_mul_eq fun x => ?_).symm
      rw [AlgEquiv.one_apply, ← hc]
      exact (scalar_commute c (Commute.all c) x).eq.symm
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, h, map_mul, map_inv, inv_mul_eq_one]

/-- Conjugation by a matrix keeps the upper triangular matrices exactly when it is upper
triangular. -/
theorem conj_mem_borel_iff {u : GL (Fin m) R} :
    conj u ∈ borel m R ↔ (u : Matrix (Fin m) (Fin m) R).IsUpperTriangular := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key (n : ℕ) : ∀ i k : Fin m, (k : ℕ) = n → k < i →
        (u : Matrix (Fin m) (Fin m) R) i k = 0 := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i k hk hik
        have h1 : (u : Matrix (Fin m) (Fin m) R) i k *
            ((u : Matrix (Fin m) (Fin m) R) * (u⁻¹ : GL (Fin m) R)) k k = u i k := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq, mul_one]
        rw [← h1, mul_apply, Finset.mul_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rcases lt_or_ge l k with hl | hl
        · rw [ih l (hk ▸ hl) k l rfl hl, zero_mul, mul_zero]
        · have h2 : (single k l (1 : R)).IsUpperTriangular := fun a b hab => by
            rw [single_apply, if_neg]
            rintro ⟨rfl, rfl⟩
            exact absurd hl (not_le.2 hab)
          have h3 := (h _).2 h2 hik
          have h4 : conj u (single k l 1) i k =
              (u : Matrix (Fin m) (Fin m) R) i k * ((u⁻¹ : GL (Fin m) R) : Matrix _ _ R) l k := by
            rw [conj_apply, mul_apply, Finset.sum_eq_single l (fun b _ hb => by
              rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]) (by simp),
              mul_single_apply_same, mul_one]
          rw [mul_left_comm, ← h4, h3, mul_zero]
    exact fun i k hik => key _ i k rfl hik
  · have hinv : ((u⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).IsUpperTriangular := by
      let _ := u.invertible
      rw [coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular h
    refine fun x => ⟨fun hx => ?_, fun hx => (h.mul hx).mul hinv⟩
    have := (hinv.mul hx).mul h
    rwa [conj_apply, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at this

theorem mul_single_eq_sum (x : Matrix (Fin m) (Fin m) R) (k o : Fin m) :
    x * single k o 1 = ∑ l, x l k • single l o (1 : R) := by
  ext a b
  rw [Matrix.sum_apply, mul_apply]
  by_cases hb : o = b
  · subst hb
    simp [single_apply]
  · simp [single_apply_of_col_ne _ _ hb]

/-- The matrix formed by the columns `j` of the images of the matrix units of the column `o`. -/
def columns (e : MatrixAut m R) (o j : Fin m) : Matrix (Fin m) (Fin m) R :=
  .of fun a k => e (single k o 1) a j

/-- An automorphism is conjugation by its matrix of columns, where that is invertible. -/
theorem mul_columns (e : MatrixAut m R) (o j : Fin m) (x : Matrix (Fin m) (Fin m) R) :
    e x * columns e o j = columns e o j * x := by
  ext a k
  have h : (e x * columns e o j) a k = (e x * e (single k o 1)) a j := rfl
  rw [h, ← map_mul, mul_single_eq_sum, map_sum, Matrix.sum_apply, mul_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- An automorphism is a conjugation when an entry of the image of a diagonal matrix unit is
invertible. -/
theorem exists_eq_conj_of_isUnit {e : MatrixAut m R} {o i j : Fin m}
    (h : IsUnit (e (single o o 1) i j)) : ∃ u, e = conj u := by
  obtain ⟨c, hc⟩ := h
  let g : Matrix (Fin m) (Fin m) R := .of fun k b => ↑c⁻¹ * e (single o k 1) i b
  have h1 : g * columns e o j = 1 := by
    ext k l
    have : (g * columns e o j) k l = ↑c⁻¹ * (e (single o k 1) * e (single l o 1)) i j := by
      simp only [mul_apply, g, columns, of_apply, Finset.mul_sum, mul_assoc]
    rw [this, ← map_mul]
    by_cases hkl : k = l
    · rw [hkl, single_mul_single_same, mul_one, ← hc, Units.inv_mul, one_apply_eq]
    · rw [single_mul_single_of_ne _ _ _ _ hkl, map_zero, one_apply_ne hkl, Matrix.zero_apply,
        mul_zero]
  exact ⟨⟨columns e o j, g, mul_eq_one_comm.1 h1, h1⟩, eq_conj_of_mul_eq (mul_columns e o j)⟩

theorem exists_notMem (e : MatrixAut m R) (o : Fin m) {p : Ideal R} (hp : p.IsPrime) :
    ∃ i j, e (single o o 1) i j ∉ p := by
  by_contra! h
  refine hp.ne_top ((Ideal.eq_top_iff_one p).2 ?_)
  have h1 : e (∑ k, single k o 1 * single o o 1 * single o k 1) o o = (1 : R) := by
    simp only [single_mul_single_same, mul_one, sum_single_one, map_one, one_apply_eq]
  rw [← h1, map_sum, Matrix.sum_apply]
  refine p.sum_mem fun k _ => ?_
  rw [map_mul, map_mul, mul_apply]
  refine p.sum_mem fun i _ => p.mul_mem_right _ ?_
  rw [mul_apply]
  exact p.sum_mem fun j _ => p.mul_mem_left _ (h j i)

/-- Over a local ring every automorphism of the algebra of matrices is a conjugation. -/
theorem conj_surjective [IsLocalRing R] :
    Function.Surjective (conj : GL (Fin m) R → MatrixAut m R) := fun e => by
  rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨o⟩⟩
  · exact ⟨1, AlgEquiv.ext fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨i, j, h⟩ := exists_notMem e o (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    obtain ⟨u, hu⟩ := exists_eq_conj_of_isUnit (IsLocalRing.notMem_maximalIdeal.1 h)
    exact ⟨u, hu.symm⟩

/-- Near every prime an automorphism of the algebra of matrices is a conjugation. -/
theorem exists_map_away_eq_conj (e : MatrixAut m R) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ u : GL (Fin m) (Localization.Away f),
      map (algebraMap R (Localization.Away f)) e = conj u := by
  rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨o⟩⟩
  · exact ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, 1, AlgEquiv.ext fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨i, j, h⟩ := exists_notMem e o p.2
    refine ⟨_, h, exists_eq_conj_of_isUnit (o := o) (i := i) (j := j) ?_⟩
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e (single o o 1) i j))
      (e (single o o 1) i j)
    rwa [← map_apply (f := algebraMap R _) (M := e _), ← map_apply_map, map_single, map_one] at this

end FockGoncharov.MatrixAut
