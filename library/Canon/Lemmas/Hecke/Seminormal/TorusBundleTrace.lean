/-
The block traces of the powers of the cabled torus braid on bundles of one shape.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.TorusBundle
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumInvariant.TorusKnot.FiniteOrderTrace
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block traces of the cabled torus braid

The `(k + 1)`-st power of the cable `X` of the product of the generators on `k + 1` strands is the
scalar `t ^ e` on the rows of one shape of the product `E` of the copies of a diagonal matrix
unit.  So the block trace of `X ^ n E` at this shape is `u ^ (n e)` times an integer, for every
`(k + 1)`-st root `u` of `t`: the eigenvalues of `X` differ from `u ^ e` by roots of unity, and the
universal ring has no roots of unity to show.  The integer does not depend on the ring, so it can
be read at `t = 1`.

* `HeckeAlgebraB.ContentRep.exists_blockTrace_blockProd_zpow_mul_bundleProd`: this statement.
-/

open Polynomial

/-- If a unit `M` commutes with an idempotent `P` and `M ^ m P = u ^ m P` over `ℚ(X)`, then the
trace of `M ^ n P` is `u ^ n` times an integer. -/
theorem RatFunc.exists_intCast_trace_zpow_mul_of_isIdempotentElem {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : (Matrix ι ι (RatFunc ℚ))ˣ) {P : Matrix ι ι (RatFunc ℚ)}
    (hP : IsIdempotentElem P) (hMP : Commute (M : Matrix ι ι (RatFunc ℚ)) P) {m : ℕ} (hm : 0 < m)
    (u : (RatFunc ℚ)ˣ)
    (h : (M : Matrix ι ι (RatFunc ℚ)) ^ m * P = ((u ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • P)
    (n : ℤ) :
    ∃ r : ℤ, (((M ^ n : (Matrix ι ι (RatFunc ℚ))ˣ) : Matrix ι ι (RatFunc ℚ)) * P).trace =
      ((u ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) * r := by
  let F : Multiplicative ℤ →* Matrix ι ι (RatFunc ℚ) :=
    { toFun := fun j => ((M ^ Multiplicative.toAdd j : (Matrix ι ι (RatFunc ℚ))ˣ) : Matrix ι ι _) * P
        + ((u ^ Multiplicative.toAdd j : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (1 - P)
      map_one' := by simp
      map_mul' := fun i j => by
        have hc : Commute ((M ^ Multiplicative.toAdd j : (Matrix ι ι (RatFunc ℚ))ˣ) :
            Matrix ι ι (RatFunc ℚ)) P := (hMP.symm.units_zpow_right _).symm
        simp only [toAdd_mul, zpow_add, Units.val_mul]
        set A := ((M ^ Multiplicative.toAdd i : (Matrix ι ι (RatFunc ℚ))ˣ) : Matrix ι ι (RatFunc ℚ))
        set B := ((M ^ Multiplicative.toAdd j : (Matrix ι ι (RatFunc ℚ))ˣ) : Matrix ι ι (RatFunc ℚ))
        have e1 : A * P * (B * P) = A * B * P := by
          rw [mul_assoc A, ← mul_assoc P, ← hc.eq, mul_assoc B, hP.eq, ← mul_assoc]
        have e2 : A * P * (1 - P) = 0 := by rw [mul_assoc, hP.mul_one_sub_self, mul_zero]
        have e3 : (1 - P) * (B * P) = 0 := by
          rw [hc.eq, ← mul_assoc, hP.one_sub_mul_self, zero_mul]
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, e1, e2,
          e3, hP.one_sub.eq, smul_zero, smul_zero, add_zero, zero_add] }
  let g : (Module.End (RatFunc ℚ) (ι → RatFunc ℚ))ˣ :=
    Units.map (Matrix.toLinAlgEquiv' : Matrix ι ι (RatFunc ℚ) ≃ₐ[RatFunc ℚ] _).toMonoidHom
      (F.toHomUnits (Multiplicative.ofAdd 1))
  have hpow : ∀ j : ℤ, ((g ^ j : (Module.End (RatFunc ℚ) (ι → RatFunc ℚ))ˣ) :
      Module.End (RatFunc ℚ) (ι → RatFunc ℚ)) =
      Matrix.toLinAlgEquiv' (F (Multiplicative.ofAdd j)) := fun j => by
    rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    rfl
  have hg : (g : Module.End (RatFunc ℚ) (ι → RatFunc ℚ)) ^ m =
      ((u ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hpow]
    simp only [F, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_natCast,
      Units.val_pow_eq_pow_val]
    rw [h, ← Units.val_pow_eq_pow_val, ← smul_add, add_sub_cancel, map_smul, map_one]
  obtain ⟨r, hr⟩ := exists_intCast_trace_zpow_of_pow_eq_smul g hm u hg n
  refine ⟨r - ((Fintype.card ι : ℤ) - P.rank), ?_⟩
  rw [hpow] at hr
  have htl : ∀ A : Matrix ι ι (RatFunc ℚ),
      LinearMap.trace (RatFunc ℚ) (ι → RatFunc ℚ) (Matrix.toLinAlgEquiv' A) = A.trace :=
    fun A => Matrix.trace_toLin'_eq A
  rw [htl] at hr
  simp only [F, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_one, Matrix.trace_eq_rank_of_isIdempotentElem hP,
    smul_eq_mul] at hr
  push_cast [Units.val_zpow_eq_zpow_val] at hr ⊢
  linear_combination hr

namespace HeckeAlgebraB

namespace ContentRep

open Braid YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- Specialisation commutes with the homomorphism from the braid group. -/
theorem UAdm.specialize_braidHom (ht : Admissible t) {N : ℕ} (β : BraidGroup N) :
    UAdm.specialize ht N (braidHom ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm) N β) =
      braidHom ((t : R) - 1) (t : R) N β := by
  have h : (Units.map (UAdm.specialize ht N).toMonoidHom).comp
      (braidUnitHom ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm) N) =
      braidUnitHom ((t : R) - 1) (t : R) N :=
    BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, Units.coe_map]
      show UAdm.specialize ht N (braidHom _ _ N (BraidGroup.σ i)) =
        braidHom _ _ N (BraidGroup.σ i)
      rw [braidHom_σ, braidHom_σ, UAdm.specialize_T])
  exact congrArg (fun f : BraidGroup N →* (HeckeAlgebraB R ((t : R) - 1) t N)ˣ =>
    ((f β : (HeckeAlgebraB R ((t : R) - 1) t N)ˣ) : HeckeAlgebraB R ((t : R) - 1) t N)) h

/-- Specialisation commutes with the products over bundles. -/
theorem UAdm.specialize_bundleProd (ht : Admissible t) {N l : ℕ}
    (e : HeckeAlgebraB UAdm ((UAdm.tau : UAdm) - 1) UAdm.tau l) (p : ℕ) : ∀ k : ℕ,
    UAdm.specialize ht N (bundleProd _ _ N e p k) =
      bundleProd _ _ N (UAdm.specialize ht l e) p k
  | 0 => map_one _
  | k + 1 => by
    rw [bundleProd_succ, bundleProd_succ, map_mul, specialize_bundleProd ht e p k, slot, slot]
    split_ifs with h
    · rw [UAdm.specialize_incl, UAdm.specialize_shift]
    · rw [map_one]

/-- The polynomial of `ℤ[X]` evaluated at `X ^ m` in `ℚ(X)`. -/
theorem eval₂_X_pow_eq_algebraMap (m : ℕ) (p : ℤ[X]) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) ((RatFunc.X : RatFunc ℚ) ^ m) p =
      algebraMap ℚ[X] (RatFunc ℚ) (expand ℚ m (p.map (Int.castRingHom ℚ))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, Polynomial.map_C, expand_C]
    exact (map_intCast ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C) a).symm
  | add p q hp hq => rw [eval₂_add, hp, hq, Polynomial.map_add, map_add, map_add]
  | monomial j a _ =>
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow, expand_X, map_pow,
      RatFunc.algebraMap_X, expand_C]
    congr 1
    exact (map_intCast ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C) a).symm

/-- An element of the universal ring whose value at `t = X ^ m` in `ℚ(X)` is `X ^ d r` is, at
every admissible `t` with an `m`-th root `u`, equal to `u ^ d r`. -/
theorem UAdm.lift_eq_of_lift_X_pow {m : ℕ} (hm : 0 < m) {a : UAdm} {d r : ℤ}
    (hX : Admissible (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m))
    (h : UAdm.lift hX a = (RatFunc.X : RatFunc ℚ) ^ d * r) (ht : Admissible t) {u : Rˣ}
    (hu : u ^ m = t) : UAdm.lift ht a = zp u d * r := by
  have hinj : Function.Injective (UAdm.lift hX) := by
    rw [UAdm.lift, IsLocalization.lift_injective_iff]
    intro p q
    rw [(IsLocalization.injective UAdm UAdm.submonoid_le_nonZeroDivisors).eq_iff]
    refine ⟨fun hpq => by rw [hpq], fun hpq => ?_⟩
    simp only [coe_eval₂RingHom, Units.val_pow_eq_pow_val, Units.val_mk0,
      eval₂_X_pow_eq_algebraMap] at hpq
    exact map_injective _ Int.cast_injective
      (expand_injective hm (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hpq))
  by_cases hr : r = 0
  · subst hr
    rw [Int.cast_zero, mul_zero] at h ⊢
    rw [hinj (h.trans (map_zero (UAdm.lift hX)).symm), map_zero]
  obtain ⟨j, rfl⟩ : (m : ℤ) ∣ d := by
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj UAdm.submonoid a
    have h1 := congrArg (UAdm.lift hX) hpq
    rw [map_mul, UAdm.lift_algebraMap, UAdm.lift_algebraMap, h] at h1
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, eval₂_X_pow_eq_algebraMap] at h1
    have hq : (q : ℤ[X]) ≠ 0 :=
      nonZeroDivisors.ne_zero (UAdm.submonoid_le_nonZeroDivisors q.2)
    have hr' : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    have hr'' : (r : RatFunc ℚ) ≠ 0 := Int.cast_ne_zero.2 hr
    have hq' : algebraMap ℚ[X] (RatFunc ℚ) (expand ℚ m ((q : ℤ[X]).map (Int.castRingHom ℚ))) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2
        ((expand_ne_zero hm).2 ((Polynomial.map_ne_zero_iff Int.cast_injective).2 hq))
    have hc : ((r : RatFunc ℚ)).intDegree = 0 := by
      rw [← map_intCast (RatFunc.C : ℚ →+* RatFunc ℚ), RatFunc.intDegree_C]
    have hd : ((RatFunc.X : RatFunc ℚ) ^ d).intDegree = d := by
      rw [QuantumGroup.intDegree_X_zpow]
    have h2 := congrArg RatFunc.intDegree h1
    rw [RatFunc.intDegree_mul (mul_ne_zero hr' hr'') hq', RatFunc.intDegree_mul hr' hr'', hc, hd,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_expand,
      natDegree_expand] at h2
    refine ⟨((p.map (Int.castRingHom ℚ)).natDegree : ℤ) -
      ((q : ℤ[X]).map (Int.castRingHom ℚ)).natDegree, ?_⟩
    push_cast at h2
    linear_combination h2
  have ha : a = zp UAdm.tau j * r := by
    apply hinj
    rw [h, map_mul, map_intCast, zp, ← MonoidHom.coe_coe, ← Units.coe_map, map_zpow,
      UAdm.map_lift_tau, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      ← zpow_natCast, ← zpow_mul]
  rw [ha, map_mul, map_intCast, zp, zp, zpow_mul, zpow_natCast, hu, ← MonoidHom.coe_coe,
    ← Units.coe_map, map_zpow, UAdm.map_lift_tau]

/-- **Block traces of the cabled torus braid on bundles of one shape.**  With `X` the cable of the
product of the generators on `k + 1` strands, `E` the product of the copies of a diagonal matrix
unit of shape `λ` and `e = (N choose 2) + c_ν - (k + 1) ((b + 1 choose 2) + c_λ)`, the block trace
of `X ^ n E` at the shape `ν` is `u ^ (n e)` times one integer for all admissible `t` and all
`(k + 1)`-st roots `u` of `t`. -/
theorem exists_blockTrace_blockProd_zpow_mul_bundleProd [DecidableEq YoungDiagram] {b k N : ℕ}
    (hN : N = (k + 1) * (b + 1)) (S : Std (b + 1)) (ν : YoungDiagram) (n : ℤ) :
    ∃ r : ℤ, ∀ {R : Type} [CommRing R] {t : Rˣ} (ht : Admissible t) {u : Rˣ}, u ^ (k + 1) = t →
      Matrix.blockTrace (seminormalRep ht N
          (braidHom ((t : R) - 1) (t : R) N
              (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
            bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1))) Std.shape ν =
        zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
          ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum S.shape))) * r := by
  set u₀ : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with hu₀
  have hX : Admissible (u₀ ^ (k + 1)) := admissible_of_pow_ne_one _ fun j hj h => by
    rw [Units.val_pow_eq_pow_val, hu₀, Units.val_mk0, ← pow_mul] at h
    have h1 := congrArg RatFunc.intDegree h
    rw [← zpow_natCast, QuantumGroup.intDegree_X_zpow, RatFunc.intDegree_one] at h1
    exact (Nat.mul_pos (Nat.succ_pos k) hj).ne' (by exact_mod_cast h1)
  set X := ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) with hXdef
  set e : ℤ := (N.choose 2 : ℤ) + contentSum ν -
    ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum S.shape)
  let B : BraidGroup N →* Matrix {U : Std N // U.shape = ν} {U : Std N // U.shape = ν} (RatFunc ℚ) :=
    { toFun := fun β =>
        (seminormalRep hX N (braidHom _ _ N β)).toSquareBlock Std.shape ν
      map_one' := by
        rw [map_one, map_one]
        exact Matrix.submatrix_one _ Subtype.val_injective
      map_mul' := fun β γ => by
        rw [map_mul, map_mul]
        exact Matrix.toSquareBlock_mul _
          (fun U V h => seminormalRep_apply_of_shape_ne hX _ U V h) ν }
  set E := bundleProd ((((u₀ ^ (k + 1) : (RatFunc ℚ)ˣ)) : RatFunc ℚ) - 1)
    (((u₀ ^ (k + 1) : (RatFunc ℚ)ˣ)) : RatFunc ℚ) N (matUnit hX S S) 0 (k + 1) with hE
  set P := (seminormalRep hX N E).toSquareBlock Std.shape ν with hPdef
  have hbd : ∀ x U V, U.shape ≠ V.shape → seminormalRep hX N x U V = 0 :=
    fun x U V h => seminormalRep_apply_of_shape_ne hX x U V h
  have hblock : ∀ (β : BraidGroup N),
      ((seminormalRep hX N (braidHom _ _ N β * E)).toSquareBlock Std.shape ν) = B β * P :=
    fun β => by
      rw [map_mul]
      exact Matrix.toSquareBlock_mul _ (hbd _) ν
  have hP : IsIdempotentElem P := Matrix.isIdempotentElem_toSquareBlock
    ((isIdempotentElem_bundleProd _ _ N 0 (isIdempotentElem_matUnit_self hX S) (k + 1)).map
      (seminormalRep hX N)) (hbd E) ν
  have hcomm : Commute (B X) P := by
    show B X * P = P * B X
    rw [← hblock, (commute_braidHom_blockProd_bundleProd _ _ k hN.ge (matUnit hX S S)).eq,
      map_mul]
    exact Matrix.toSquareBlock_mul _ (hbd E) ν
  have hpow : (B X) ^ (k + 1) * P =
      (((u₀ ^ e) ^ (k + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • P := by
    rw [← map_pow, ← hblock, map_pow]
    ext U V
    show seminormalRep hX N _ U.1 V.1 = _ * seminormalRep hX N E U.1 V.1
    rw [hXdef, seminormalRep_blockProd_pow_mul_bundleProd_apply hX hN S, U.2, zp]
    congr 2
    show (u₀ ^ (k + 1)) ^ e = (u₀ ^ e) ^ (k + 1)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  obtain ⟨r, hr⟩ := RatFunc.exists_intCast_trace_zpow_mul_of_isIdempotentElem
    (B.toHomUnits X) hP hcomm (Nat.succ_pos k) (u₀ ^ e) hpow n
  rw [← map_zpow, MonoidHom.coe_toHomUnits, ← hblock, Matrix.trace_toSquareBlock,
    ← zpow_mul] at hr
  refine ⟨r, fun {R} _ {t} ht {u} hu => ?_⟩
  set a : UAdm := Matrix.blockTrace (seminormalRep UAdm.admissible_tau N
    (braidHom ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm) N (X ^ n) *
      bundleProd ((UAdm.tau : UAdm) - 1) (UAdm.tau : UAdm) N
        (matUnit UAdm.admissible_tau S S) 0 (k + 1))) Std.shape ν with ha
  have hspec : ∀ {K : Type} [CommRing K] {s : Kˣ} (hs : Admissible s),
      UAdm.lift hs a = Matrix.blockTrace (seminormalRep hs N
        (braidHom ((s : K) - 1) (s : K) N (X ^ n) *
          bundleProd ((s : K) - 1) (s : K) N (matUnit hs S S) 0 (k + 1))) Std.shape ν := by
    intro K _ s hs
    rw [ha, ← Matrix.blockTrace_map, ← UAdm.seminormalRep_specialize hs, map_mul (UAdm.specialize hs N),
      UAdm.specialize_braidHom, UAdm.specialize_bundleProd, UAdm.specialize_matUnit]
  rw [← hspec ht]
  refine UAdm.lift_eq_of_lift_X_pow (Nat.succ_pos k) hX ?_ ht hu
  rw [hspec hX, ← hE, hr, Units.val_zpow_eq_zpow_val, hu₀, Units.val_mk0, mul_comm e n]

end ContentRep

end HeckeAlgebraB
