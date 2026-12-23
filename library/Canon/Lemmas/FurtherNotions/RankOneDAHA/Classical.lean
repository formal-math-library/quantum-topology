/-
The rank-one spherical algebra is commutative at a square root of one.
-/
import Canon.Lemmas.FurtherNotions.RankOneDAHA.Spherical
import Canon.Lemmas.DAHA.RankOne.Embedding

/-!
# The spherical algebra at `q² = 1`

At `q² = 1` the variables `X` and `Y` commute, and so do all elements of the spherical subalgebra.

## Main results

* `FurtherNotions.RankOneDAHA.commute_of_mem_sphericalSubalgebra`
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

variable {R : Type*} [CommRing R] {q : Rˣ} (hq : q ^ 2 = 1)

include hq

/-- At `q² = 1` the quantum torus is commutative. -/
theorem torus_mul_comm (x y : QuantumTorus R q detForm) : x * y = y * x := by
  have e : LinearMap.mul R (QuantumTorus R q detForm) = (LinearMap.mul R _).flip :=
    QuantumTorus.linearMap_ext fun v => QuantumTorus.linearMap_ext fun w => by
      have hn : ∀ n : ℤ, q ^ n = q ^ (-n) := fun n => by
        have h1 : q ^ (2 * n) = 1 := by rw [zpow_mul, zpow_ofNat, hq, one_zpow]
        rw [← mul_one (q ^ (-n)), ← h1, ← zpow_add]
        congr 1
        ring
      have hd : detForm w v = -detForm v w := by
        show w.1 * v.2 - w.2 * v.1 = -(v.1 * w.2 - v.2 * w.1)
        ring
      show QuantumTorus.e q detForm v * QuantumTorus.e q detForm w =
        QuantumTorus.e q detForm w * QuantumTorus.e q detForm v
      rw [QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, hd, ← hn, add_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

omit hq in
/-- Between two copies of `(1 + s) / 2` an element of the crossed product is a symmetric element of
the quantum torus. -/
theorem exists_symmetrizer_mul_eq [Algebra ℚ R] (c : CrossedProduct R q) :
    ∃ z ∈ QuantumTorus.symmetricSubalgebra q detForm,
      symmetrizer q * c * symmetrizer q = ofTorus q z * symmetrizer q := by
  have hs : s q * symmetrizer q = symmetrizer q := by
    rw [symmetrizer, mul_smul_comm, mul_add, mul_one, s_mul_s, add_comm]
  have ht : ∀ x : QuantumTorus R q detForm, symmetrizer q * ofTorus q x * symmetrizer q =
      ofTorus q (algebraMap ℚ R (1 / 2) • (x + QuantumTorus.sigma q detForm x)) * symmetrizer q :=
    fun x => by
      nth_rewrite 1 [symmetrizer]
      rw [smul_mul_assoc, add_mul, one_mul, s_mul_ofTorus, smul_mul_assoc, add_mul,
        mul_assoc _ (s q), hs, ← add_mul, ← map_add, map_smul, smul_mul_assoc]
  have hm : ∀ x : QuantumTorus R q detForm,
      algebraMap ℚ R (1 / 2) • (x + QuantumTorus.sigma q detForm x) ∈
        QuantumTorus.symmetricSubalgebra q detForm := fun x => Subalgebra.smul_mem _
    (QuantumTorus.mem_symmetricSubalgebra.2 (by
      rw [map_add, show QuantumTorus.sigma q detForm (QuantumTorus.sigma q detForm x) = x from
        (QuantumTorus.sigma q detForm).apply_symm_apply x, add_comm])) _
  induction c using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b ha hb =>
    obtain ⟨x, hx, ex⟩ := ha
    obtain ⟨y, hy, ey⟩ := hb
    exact ⟨x + y, add_mem hx hy, by rw [mul_add, add_mul, ex, ey, map_add, add_mul]⟩
  | single g x =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with hg | hg
    · rw [show g = 1 from hg, ← ofTorus_apply]
      exact ⟨_, hm x, ht x⟩
    · have e : SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) x =
          ofTorus q x * s q := by
        rw [ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
      rw [show g = Multiplicative.ofAdd 1 from hg, e, mul_assoc, mul_assoc, hs, ← mul_assoc]
      exact ⟨_, hm x, ht x⟩

variable [IsDomain R] [Algebra ℚ R]

omit hq [Algebra ℚ R] in
/-- Every element of `D_q` has a symmetric denominator. -/
theorem exists_symmetric_denominator (a : DifferenceAlgebra R q) :
    ∃ p : R[T;T⁻¹], p ≠ 0 ∧ invert p = p ∧
      ∃ c, toDifferenceAlgebra q (evalX q p) * a = toDifferenceAlgebra q c := by
  induction a using OreLocalization.ind with | _ r u
  obtain ⟨f, hf, hu⟩ := (mem_polynomialsInX_iff q).1 u.2
  have h2 : invert (invert f) = f := invert.left_inv f
  refine ⟨invert f * f, mul_ne_zero (fun e => hf (invert.injective (e.trans (map_zero _).symm))) hf,
    by rw [map_mul, h2, mul_comm], evalX q (invert f) * r, ?_⟩
  rw [map_mul, hu, map_mul, mul_assoc, map_mul]
  exact congrArg _ OreLocalization.mul_cancel

/-- At `q² = 1` the algebra `e D_q e` with `e = (1 + s) / 2` is commutative. -/
theorem commute_symmetrizer_mul (a b : DifferenceAlgebra R q) :
    Commute (toDifferenceAlgebra q (symmetrizer q) * a * toDifferenceAlgebra q (symmetrizer q))
      (toDifferenceAlgebra q (symmetrizer q) * b * toDifferenceAlgebra q (symmetrizer q)) := by
  set ε := toDifferenceAlgebra q (symmetrizer q) with hε
  have hsym : ∀ p : R[T;T⁻¹], invert p = p → Commute (evalX q p) (symmetrizer q) := fun p hp => by
    have h1 := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl p
    rw [hp] at h1
    exact ((Commute.one_right _).add_right h1).smul_right _
  have key : ∀ a : DifferenceAlgebra R q, ∃ p : R[T;T⁻¹], p ≠ 0 ∧ invert p = p ∧
      ∃ z ∈ QuantumTorus.symmetricSubalgebra q detForm,
        toDifferenceAlgebra q (evalX q p) * (ε * a * ε) =
          toDifferenceAlgebra q (ofTorus q z * symmetrizer q) := fun a => by
    obtain ⟨p, hp, hi, c, hc⟩ := exists_symmetric_denominator a
    obtain ⟨z, hm, hz⟩ := exists_symmetrizer_mul_eq c
    refine ⟨p, hp, hi, z, hm, ?_⟩
    rw [← hz, map_mul, map_mul, ← hc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ((hsym p hi).map (toDifferenceAlgebra q)).eq]
  obtain ⟨p, hp, hi, z, hm, hz⟩ := key a
  obtain ⟨p', hp', hi', z', hm', hz'⟩ := key b
  have hc : ∀ p : R[T;T⁻¹], invert p = p → ∀ z, Commute (toDifferenceAlgebra q (evalX q p))
      (toDifferenceAlgebra q (ofTorus q z * symmetrizer q)) := fun p hi z => by
    refine Commute.map (Commute.mul_right ?_ (hsym p hi)) (toDifferenceAlgebra q)
    rw [evalX_eq]
    exact Commute.map (torus_mul_comm hq _ _) (ofTorus q)
  have ht : ∀ z ∈ QuantumTorus.symmetricSubalgebra q detForm,
      Commute (ofTorus q z) (symmetrizer q) := fun z hz => by
    refine ((Commute.one_right _).add_right ?_).smul_right _
    show ofTorus q z * s q = s q * ofTorus q z
    rw [s_mul_ofTorus, QuantumTorus.mem_symmetricSubalgebra.1 hz]
  have hzz : Commute (toDifferenceAlgebra q (ofTorus q z * symmetrizer q))
      (toDifferenceAlgebra q (ofTorus q z' * symmetrizer q)) :=
    Commute.map (((Commute.map (torus_mul_comm hq z z') (ofTorus q)).mul_right (ht z hm)).mul_left
      ((ht z' hm').symm.mul_right (Commute.refl _))) (toDifferenceAlgebra q)
  obtain ⟨hu, -⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q p hp
  obtain ⟨hu', -⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q p' hp'
  have h1 := hc p hi z'
  have h2 := hc p' hi' z
  rw [← hz] at hzz h2
  rw [← hz'] at hzz h1
  have h3 : Commute (toDifferenceAlgebra q (evalX q p)) (toDifferenceAlgebra q (evalX q p')) :=
    ((Commute.all p p').map (evalX q)).map (toDifferenceAlgebra q)
  generalize toDifferenceAlgebra q (evalX q p) = P at *
  generalize toDifferenceAlgebra q (evalX q p') = P' at *
  generalize ε * a * ε = A at *
  generalize ε * b * ε = B at *
  have e : P' * (P * (A * B)) = P' * (P * (B * A)) := calc
    P' * (P * (A * B)) = P' * (P * A) * B := by simp only [mul_assoc]
    _ = P * A * (P' * B) := by rw [h2.eq, mul_assoc]
    _ = P' * B * P * A := by rw [hzz.eq, mul_assoc (P' * B)]
    _ = P * P' * (B * A) := by rw [← h1.eq]; simp only [mul_assoc]
    _ = _ := by rw [h3.eq, mul_assoc]
  have e' := congrArg (fun x => overPolynomial q p hp * (overPolynomial q p' hp' * x)) e
  simp only [← mul_assoc, hu', one_mul, hu] at e'
  exact e'

variable {t₁ t₂ t₃ t₄ : Rˣ} (h : IsUnit ((t₃ : R) + ↑t₃⁻¹))

/-- At `q² = 1` the spherical subalgebra is commutative, for all parameters. -/
theorem commute_of_mem_sphericalSubalgebra {x y : DifferenceAlgebra R q}
    (hx : x ∈ sphericalSubalgebra q t₁ t₂ t₃ t₄ h) (hy : y ∈ sphericalSubalgebra q t₁ t₂ t₃ t₄ h) :
    Commute x y := by
  set ε := toDifferenceAlgebra q (symmetrizer q) with hε
  have hε' : ε = algebraMap ℚ R (1 / 2) • (1 + toDifferenceAlgebra q (s q)) := by
    rw [hε, symmetrizer, map_smul, map_add, map_one]
  have hεe : ε * sphericalIdempotent q t₃ t₄ h = sphericalIdempotent q t₃ t₄ h := by
    rw [hε', smul_mul_assoc, add_mul, one_mul, s_mul_sphericalIdempotent, smul_add, ← add_smul,
      ← map_add]
    norm_num
  have heε : sphericalIdempotent q t₃ t₄ h * ε = ε := by
    rw [hε', mul_smul_comm, sphericalIdempotent_mul_one_add_s]
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  have hee := sphericalIdempotent_mul_self q t₃ t₄ h
  generalize sphericalIdempotent q t₃ t₄ h = e at *
  have hx : ∀ a, ε * (e * a * e) = e * a * e := fun a => by rw [← mul_assoc, ← mul_assoc, hεe]
  have hy : ∀ a b, e * a * e * ε * (e * b * e * ε) * e = e * a * e * (e * b * e) := fun a b => by
    rw [mul_assoc _ ε, ← mul_assoc ε, hx, mul_assoc, mul_assoc _ ε, hεe, mul_assoc (e * b) e e, hee]
  have hc := (commute_symmetrizer_mul hq (e * a * e) (e * b * e)).eq
  rw [← hε, hx, hx] at hc
  exact (hy a b).symm.trans ((congrArg (· * e) hc).trans (hy b a))

end FurtherNotions.RankOneDAHA

end
