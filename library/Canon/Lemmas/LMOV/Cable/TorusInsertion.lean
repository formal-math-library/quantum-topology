/-
The cabled torus braid with a power sum on one bundle, as a sum over the shapes.
-/
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.CableGen
import Canon.Lemmas.Braid.DualGarside
import Canon.Lemmas.Hecke.Seminormal.TorusCable
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysmSym
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.LMOV.Cable.Basic
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Power sums inserted in torus braids

Let `N = (k + 1) g` and let `X` be the cable of the product of the generators on `k + 1` bundles
of `g` strands.  For `n` prime to `k + 1`, a trace of `X ^ n` times `FT ^ n P` on one bundle, `P`
with the block traces `c χ_λ (g)`, is the sum over the shapes `ν` with `N` cells of its values at
the primitive idempotents times `c χ_ν (N)` and monomials in `s`: the power sum `p_g` turns into
`p_N`, the Schur function of `ν` with the twist `s ^ (2 n c_ν / (k + 1))`, `c_ν` the sum of the
contents.

The integers of `HeckeAlgebraB.ContentRep.exists_torusPlethysm` are the coefficients of the
plethysm with `p_(k + 1)`; where one is not zero, `k + 1` divides `(N choose 2) + c_ν`, so no root
of the parameter is needed.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Cable

open Finset MvPolynomial SymmetricFunction YoungDiagram
open HeckeAlgebraB HeckeAlgebraB.ContentRep
open Congruence Braid

section Plethysm

/-- The endomorphism that multiplies the index of every power sum by `m`. -/
def cycleDilation (m : ℕ) : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  aeval fun j => X (m * (j + 1) - 1)

/-- The coefficient of the Schur function of `ν` in the plethysm of that of `lam` with `p_m`. -/
def dilationCoeff (m : ℕ) (lam ν : YoungDiagram) : ℚ :=
  powerSumBasis.repr (cycleDilation m (powerSumExpansion lam)) ν

/-- The value of a character at a cycle is the coefficient of the Schur function in the power
sum. -/
theorem cycleCharacter_eq_repr {n : ℕ} (hn : 0 < n) (ν : YoungDiagram) :
    cycleCharacter n ν = powerSumBasis.repr (X (n - 1)) ν := by
  rw [cycleCharacter_eq_symmetricCharacter hn, ← expansionCoeff_eq_symmetricCharacter,
    expansionCoeff]
  rfl

/-- The power sum of a degree is the sum of the Schur functions with the values of the characters
at the cycle. -/
theorem sum_cycleCharacter_smul_powerSumExpansion {n : ℕ} (hn : 0 < n) :
    ∑ lam ∈ diagramsOfSize n, cycleCharacter n lam • powerSumExpansion lam = X (n - 1) := by
  have h := powerSumBasis.linearCombination_repr (X (n - 1) : MvPolynomial ℕ ℚ)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := diagramsOfSize n)
    (fun A hA => mem_diagramsOfSize.2 ?_) (fun A c => c • powerSumBasis A)
    (fun _ _ => zero_smul _ _)] at h
  · simpa only [cycleCharacter_eq_repr hn, powerSumBasis_apply] using h
  · rw [powerSumBasis_repr_ne_zero (Finsupp.mem_support_iff.1 hA), Finsupp.weight_single, one_smul,
      partWeight, Nat.sub_add_cancel hn]

/-- The plethysm with `p_m` sends the power sum `p_g` to `p_(m g)`. -/
theorem sum_cycleCharacter_mul_dilationCoeff {g m : ℕ} (hg : 0 < g) (hm : 0 < m)
    (ν : YoungDiagram) :
    ∑ lam ∈ diagramsOfSize g, cycleCharacter g lam * dilationCoeff m lam ν =
      cycleCharacter (m * g) ν := by
  have h := congrArg (fun x => powerSumBasis.repr (cycleDilation m x) ν)
    (sum_cycleCharacter_smul_powerSumExpansion hg)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h
  rw [cycleCharacter_eq_repr (Nat.mul_pos hm hg)]
  refine h.trans ?_
  rw [cycleDilation, aeval_X, Nat.sub_add_cancel hg]

/-- The Jacobi–Trudi determinant in complete functions given by power sums. -/
theorem jtDet_completeOfPowerSum {S : Type*} [CommRing S] [Algebra ℚ S] (p : ℕ → S)
    (ν : YoungDiagram) :
    JacobiTrudi.jtDet (completeOfPowerSum p) (ν.rowSeq (ν.colLen 0)) =
      specializePowerSum p (schur ℚ ν) :=
  (JacobiTrudi.map_schur (specializePowerSum p).toRingHom (completeOfPowerSum.eq_1 _)
    (fun m => by simp [specializePowerSum]) ν le_rfl).symm

/-- The Jacobi–Trudi determinant in complete functions given by the power sums of multiples. -/
theorem jtDet_completeOfPowerSum_dilation (m : ℕ) (ν : YoungDiagram) :
    JacobiTrudi.jtDet
        (completeOfPowerSum fun j => (X (m * j - 1) : MvPolynomial ℕ ℚ)) (ν.rowSeq (ν.colLen 0)) =
      cycleDilation m (powerSumExpansion ν) := by
  rw [jtDet_completeOfPowerSum, powerSumExpansion, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, specializePowerSum, specializePowerSum, aeval_X, aeval_X,
    map_completeOfPowerSum]
  refine completeOfPowerSum_congr (fun j hj => ?_) _
  rw [cycleDilation, aeval_X, Nat.sub_add_cancel hj]

/-- Twice the number of pairs among `M` points. -/
theorem two_mul_choose_two (M : ℕ) : 2 * (M.choose 2 : ℤ) = (M : ℤ) * ((M : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h1 : M.choose 2 * 2 = M * (M - 1) := by
      rw [← Finset.sum_range_id_mul_two, Finset.sum_range_id, Nat.choose_two_right]
    zify [show 1 ≤ M from hM] at h1
    linear_combination h1

variable [DecidableEq YoungDiagram]

/-- The integers of the cabled torus braid are the coefficients of the plethysm with
`p_(k + 1)`. -/
theorem exists_root_blockTrace_eq {N k b : ℕ} (hN : N = (k + 1) * (b + 1)) (U : Std (b + 1))
    (n : ℤ) (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ r : YoungDiagram → ℤ,
      (∀ (ν : YoungDiagram) {R : Type} [CommRing R] {t : Rˣ} (ht : Admissible t) {u : Rˣ},
        u ^ (k + 1) = t → Matrix.blockTrace (seminormalRep ht N
            (braidHom ((t : R) - 1) (t : R) N
                (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
              bundleProd ((t : R) - 1) (t : R) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
          zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
            ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν) ∧
      ∀ ν : YoungDiagram, ν.card = N → (r ν : ℚ) = dilationCoeff (k + 1) U.shape ν := by
  obtain ⟨r, h1, h2⟩ := exists_torusPlethysm hN U n hn
  refine ⟨r, h1, fun ν hν => ?_⟩
  have hrow : ∀ p : ℕ → MvPolynomial ℕ ℚ,
      rowValue (cycleTraceFamily (K := ℚ) p) admissible_one = completeOfPowerSum p := fun p => by
    refine rowValue_cycleTraceFamily_eq_of_newton p _ (completeOfPowerSum.eq_1 _) fun j => ?_
    rw [completeOfPowerSum, ← map_natCast (algebraMap ℚ (MvPolynomial ℕ ℚ)), ← Algebra.smul_def,
      smul_smul, Nat.cast_succ, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero j), one_smul,
      Fin.sum_univ_eq_sum_range fun i => p (i + 1) * completeOfPowerSum p (j - i)]
  have h := h2 fun j => (X (j - 1) : MvPolynomial ℕ ℚ)
  rw [hrow, hrow, jtDet_completeOfPowerSum_dilation] at h
  simp only [jtDet_completeOfPowerSum] at h
  rw [dilationCoeff, ← h, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ν]
  · rw [show specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (schur ℚ ν) =
      powerSumBasis ν from (powerSumBasis_apply ν).symm, ← zsmul_eq_mul, map_zsmul,
      Module.Basis.repr_self]
    simp
  · intro μ _ hμ
    rw [show specializePowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (schur ℚ μ) =
      powerSumBasis μ from (powerSumBasis_apply μ).symm, ← zsmul_eq_mul, map_zsmul,
      Module.Basis.repr_self]
    simp [hμ]
  · exact fun hmem => absurd (image_shape_eq_diagramsOfSize N ▸ mem_diagramsOfSize.2 hν) hmem

omit [DecidableEq YoungDiagram] in
/-- Where the plethysm with `p_(k + 1)` is not zero, `k + 1` divides the exponent of the full
twist. -/
theorem dvd_of_dilationCoeff_ne_zero {k g : ℕ} (hg : 0 < g) {lam ν : YoungDiagram}
    (hlam : lam.card = g) (hν : ν.card = (k + 1) * g) (h : dilationCoeff (k + 1) lam ν ≠ 0) :
    ((k + 1 : ℕ) : ℤ) ∣ (((k + 1) * g).choose 2 : ℤ) + contentSum ν := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b, g = b + 1 := ⟨g - 1, by omega⟩
  obtain ⟨U, rfl, -⟩ := exists_std_rowReading lam hlam
  obtain ⟨r, h1, h2⟩ := exists_root_blockTrace_eq rfl U 1 isCoprime_one_right
  have hζ := Complex.isPrimitiveRoot_exp (k + 1) k.succ_ne_zero
  set ζ := (hζ.isUnit k.succ_ne_zero).unit with hζdef
  have hpow : ζ ^ (k + 1) = 1 := Units.ext (by simpa [hζdef] using hζ.pow_eq_one)
  have e0 := h1 ν (admissible_one (k := ℂ)) (u := 1) (one_pow _)
  rw [h1 ν (admissible_one (k := ℂ)) hpow, one_mul, zp, zp, one_zpow, Units.val_one,
    Units.val_zpow_eq_zpow_val] at e0
  have hr : (r ν : ℂ) ≠ 0 := fun hr => h (by
    rw [← h2 ν hν, Int.cast_eq_zero.1 hr, Int.cast_zero])
  have hd := (hζ.zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ hr e0)
  exact (dvd_sub_left (Dvd.intro _ rfl)).1 hd

omit [DecidableEq YoungDiagram] in
/-- Where the character at the cycle of all `N` cells is not zero, `k + 1` divides the exponent
of the full twist. -/
theorem dvd_of_cycleCharacter_ne_zero {k g : ℕ} (hg : 0 < g) {ν : YoungDiagram}
    (hν : ν.card = (k + 1) * g) (h : cycleCharacter ((k + 1) * g) ν ≠ 0) :
    ((k + 1 : ℕ) : ℤ) ∣ (((k + 1) * g).choose 2 : ℤ) + contentSum ν := by
  rw [← sum_cycleCharacter_mul_dilationCoeff hg k.succ_pos ν] at h
  obtain ⟨lam, hlam, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact dvd_of_dilationCoeff_ne_zero hg (mem_diagramsOfSize.1 hlam) hν (right_ne_zero_of_mul hne)

end Plethysm

section BaseChange

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (t : Rˣ)

/-- Base change commutes with the homomorphism from the braid group. -/
theorem mapUnit_braidHom {N : ℕ} (β : BraidGroup N) :
    mapUnit f t N (braidHom ((t : R) - 1) (t : R) N β) =
      braidHom ((Units.map (f : R →* R') t : R') - 1) (Units.map (f : R →* R') t : R') N β := by
  have h : (Units.map (mapUnit f t N).toMonoidHom).comp
      (braidUnitHom ((t : R) - 1) (t : R) N) =
      braidUnitHom ((Units.map (f : R →* R') t : R') - 1) (Units.map (f : R →* R') t : R') N :=
    BraidGroup.hom_ext fun i => Units.ext (by
      show mapUnit f t N (braidHom _ _ N (BraidGroup.σ i)) = braidHom _ _ N (BraidGroup.σ i)
      rw [braidHom_σ, braidHom_σ, mapUnit_T])
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- Base change commutes with the slots. -/
theorem mapUnit_slot {N l p : ℕ} (h : p + l ≤ N) (x : HeckeAlgebraB R ((t : R) - 1) t l) :
    mapUnit f t N (slot _ _ N p x) = slot _ _ N p (mapUnit f t l x) := by
  rw [slot_of_le _ _ h, slot_of_le _ _ h]
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => simp only [AlgHom.commutes, mapUnit_algebraMap]
  | gen i =>
    rw [mapUnit_T, ← slot_of_le _ _ h, ← slot_of_le _ _ h, slot_T _ _ h, slot_T _ _ h, mapUnit_T]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Base change commutes with the products over bundles. -/
theorem mapUnit_bundleProd {N l : ℕ} (e : HeckeAlgebraB R ((t : R) - 1) t l) (p : ℕ) : ∀ k : ℕ,
    p + k * l ≤ N →
      mapUnit f t N (bundleProd _ _ N e p k) = bundleProd _ _ N (mapUnit f t l e) p k
  | 0, _ => map_one _
  | k + 1, h => by
    rw [Nat.succ_mul] at h
    rw [bundleProd_succ, bundleProd_succ, map_mul, mapUnit_bundleProd e p k (by omega),
      mapUnit_slot f t (by omega)]

end BaseChange

section Powers

variable {R : Type*} [CommRing R]

/-- An eigenvector of a unit is an eigenvector of its integral powers. -/
theorem zpow_mul_eq_smul {A : Type*} [Ring A] [Algebra R A] (u : Aˣ) (c : Rˣ) {e : A}
    (h : (u : A) * e = (c : R) • e) (z : ℤ) :
    ((u ^ z : Aˣ) : A) * e = ((c ^ z : Rˣ) : R) • e := by
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, mul_assoc, h, mul_smul_comm, ih,
      smul_smul, mul_comm]
  | pred i ih =>
    have h' : ((u⁻¹ : Aˣ) : A) * e = ((c⁻¹ : Rˣ) : R) • e := by
      have h1 := congrArg (fun x => ((c⁻¹ : Rˣ) : R) • (((u⁻¹ : Aˣ) : A) * x)) h
      simpa [mul_smul_comm, smul_smul, ← mul_assoc] using h1.symm
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, mul_assoc, h', mul_smul_comm, ih,
      smul_smul, mul_comm]

end Powers

section Torus

variable [DecidableEq YoungDiagram] {K : Type} [Field K] [CharZero K] {t : Kˣ}

omit [CharZero K] in
/-- **The cabled torus braid without a root of the parameter.** The block trace of a power of the
cabled torus braid on copies of a primitive idempotent is a power of `t` times a coefficient of
the plethysm with `p_(k + 1)`. -/
theorem blockTrace_blockProd_zpow_mul_bundleProd (ht : Admissible t) {N k b : ℕ}
    (hN : N = (k + 1) * (b + 1)) (U : Std (b + 1)) {n : ℤ} (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n)
    {ν : YoungDiagram} (hν : ν.card = N) :
    Matrix.blockTrace (seminormalRep ht N
        (braidHom ((t : K) - 1) (t : K) N
            (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
          bundleProd ((t : K) - 1) (t : K) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
      zp t (n * (((N.choose 2 : ℤ) + contentSum ν) / ((k + 1 : ℕ) : ℤ) -
          (((b + 1).choose 2 : ℤ) + contentSum U.shape))) *
        (dilationCoeff (k + 1) U.shape ν : K) := by
  obtain ⟨r, h1, h2⟩ := exists_root_blockTrace_eq hN U n hn
  set e : ℤ := (N.choose 2 : ℤ) + contentSum ν
  set w : ℤ := ((b + 1).choose 2 : ℤ) + contentSum U.shape
  rw [← h2 ν hν, Rat.cast_intCast]
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq (f (t : K)) k.succ_pos
  have hne : u₀ ≠ 0 := fun h => by
    rw [h, zero_pow k.succ_ne_zero] at hu₀
    exact t.ne_zero (f.injective (hu₀.symm.trans (map_zero f).symm))
  have hu : Units.mk0 u₀ hne ^ (k + 1) = Units.map (f : K →* L) t := Units.ext (by simpa using hu₀)
  apply f.injective
  rw [← Matrix.blockTrace_map, ← seminormalRep_mapUnit f ht, map_mul, mapUnit_braidHom,
    mapUnit_bundleProd f t _ 0 (k + 1) (by omega), ContentRep.mapUnit_matUnit f ht,
    h1 ν (ht.map f) hu, map_mul, map_intCast, map_zp]
  rcases eq_or_ne (r ν) 0 with hr | hr
  · rw [hr, Int.cast_zero, mul_zero, mul_zero]
  have hdvd : ((k + 1 : ℕ) : ℤ) ∣ e := by
    subst hN
    exact dvd_of_dilationCoeff_ne_zero b.succ_pos U.card_shape hν
      (by rw [← h2 ν hν]; exact_mod_cast hr)
  obtain ⟨q, hq⟩ := hdvd
  congr 1
  rw [hq, Int.mul_ediv_cancel_left _ (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0), ← hu, zp, zp,
    ← zpow_natCast, ← zpow_mul]
  congr 2
  have hq' : (N.choose 2 : ℤ) + contentSum ν = ((k + 1 : ℕ) : ℤ) * q := hq
  linear_combination n * hq'

/-- **A power sum in a cabled torus braid.** In the parameter `t`: if `P` has the block traces
`c χ_λ (g)`, then the cable of a power of the torus braid with the full twists and `P` on one
bundle has the block traces `c χ_ν (N)` times powers of `t`. -/
theorem blockTrace_torusCable (ht : Admissible t) {N k b : ℕ} (hN : N = (k + 1) * (b + 1))
    {n : ℤ} (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n)
    (P : HeckeAlgebraB K ((t : K) - 1) t (b + 1)) (c : K)
    (hP : ∀ lam : YoungDiagram, lam.card = b + 1 →
      Matrix.blockTrace (seminormalRep ht (b + 1) P) Std.shape lam =
        c * (cycleCharacter (b + 1) lam : K))
    {ν : YoungDiagram} (hν : ν.card = N) :
    Matrix.blockTrace (seminormalRep ht N
        (braidHom ((t : K) - 1) (t : K) N
            (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
          slot ((t : K) - 1) (t : K) N 0
            (braidHom ((t : K) - 1) (t : K) (b + 1)
              ((Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2) ^ n) * P))) Std.shape ν =
      c * (cycleCharacter N ν : K) *
        zp t (n * (((N.choose 2 : ℤ) + contentSum ν) / ((k + 1 : ℕ) : ℤ))) := by
  set a : K := (t : K) - 1
  set X := ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1)
  set D := Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2
  set F := braidHom a (t : K) (b + 1) (D ^ n)
  set e : ℤ := ((N.choose 2 : ℤ) + contentSum ν) / ((k + 1 : ℕ) : ℤ) with he
  have h0 : 0 + (b + 1) ≤ N := by
    rw [hN, Nat.succ_mul]
    omega
  have hFU : F = (((braidUnitHom a (t : K) (b + 1) D) ^ n : (HeckeAlgebraB K a t (b + 1))ˣ) :
      HeckeAlgebraB K a t (b + 1)) := by
    rw [← map_zpow]
    rfl
  let ψ : HeckeAlgebraB K a t (b + 1) →ₗ[K] K :=
    (blockTraceMap ht N ν).comp ((LinearMap.mulLeft K (braidHom a (t : K) N (X ^ n))).comp
      (((incl a (t : K) h0).comp (shift a (t : K) 0)).toLinearMap.comp
        (LinearMap.mulLeft K F)))
  have hψ : ∀ y, ψ y = Matrix.blockTrace
      (seminormalRep ht N (braidHom a (t : K) N (X ^ n) * slot a (t : K) N 0 (F * y)))
      Std.shape ν := fun y => by
    rw [slot_of_le _ _ h0]
    rfl
  have hcomm : ∀ y, Commute F y := fun y => by
    rw [hFU]
    exact (Commute.units_zpow_left (commute_braidHom_halfTwist_sq ht b y :) n)
  obtain ⟨d, hd⟩ := exists_mul_intCast_eq_one hn
  have hτ : ∀ x y, blockTraceMap ht N ν (x * y) = blockTraceMap ht N ν (y * x) :=
    fun x y => blockTrace_seminormalRep_mul_comm ht x y ν
  have htr : ∀ y z, ψ (y * z) = ψ (z * y) := fun y z => by
    rw [hψ, hψ, ← mul_assoc F y]
    refine (apply_mul_slot_mul_comm_of_shift (by omega) (blockTraceMap ht N ν) hτ _ hd
      (braidHom_zpow_mul_slot_of_shift X (braidHom_blockProd_mul_slot_val hN) n) (F * y) z).trans ?_
    rw [← mul_assoc, ← (hcomm z).eq, mul_assoc]
    rfl
  have hval : ∀ U : Std (b + 1), ψ (matUnit ht U U) =
      zp t (n * e) * (dilationCoeff (k + 1) U.shape ν : K) := fun U => by
    have hFe : F * matUnit ht U U =
        zp t (n * (((b + 1).choose 2 : ℤ) + contentSum U.shape)) • matUnit ht U U := by
      rw [hFU, zpow_mul_eq_smul _ (t ^ (((b + 1).choose 2 : ℤ) + contentSum U.shape))
        (braidHom_halfTwist_sq_mul_matUnit ht U :) n, ← zpow_mul, mul_comm]
      rfl
    rw [hψ, hFe, slot_of_le _ _ h0, map_smul, map_smul, mul_smul_comm, ← slot_of_le _ _ h0]
    show blockTraceMap ht N ν _ = _
    rw [map_smul, ← apply_braidHom_zpow_mul_bundleProd_eq hN (blockTraceMap ht N ν) hτ
      (isIdempotentElem_matUnit_self ht U) n hn, smul_eq_mul]
    refine (congrArg (_ * ·) (blockTrace_blockProd_zpow_mul_bundleProd ht hN U hn hν)).trans ?_
    rw [← he, ← mul_assoc, ← zp_add]
    congr 2
    ring
  rw [← hψ, trace_eq_sum_blockTrace ht ψ htr]
  rw [show cycleCharacter N ν = cycleCharacter ((k + 1) * (b + 1)) ν by rw [hN],
    ← sum_cycleCharacter_mul_dilationCoeff b.succ_pos k.succ_pos ν, Rat.cast_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  obtain ⟨U, rfl, hU⟩ := exists_shapeIdem_eq ht (mem_diagramsOfSize.1 hlam)
  rw [hP _ (mem_diagramsOfSize.1 hlam), hU, hval, Rat.cast_mul, smul_eq_mul]
  ring

end Torus

section Crossings

/-- The exponent sum of the crossing of two bundles. -/
theorem toAdd_exponentSum_blockProd {N g : ℕ} : ∀ m : ℕ, m + g ≤ N →
    Multiplicative.toAdd (BraidGroup.exponentSum N
      (ArtinFamily.blockProd (BraidGroup.σNat N) m g)) = (m * g : ℕ)
  | 0, _ => by simp
  | m + 1, h => by
    rw [ArtinFamily.blockProd_succ_left, map_mul, toAdd_mul, toAdd_exponentSum_blockProd m
      (by omega), DualGarside.toAdd_exponentSum_descProd (by omega), Nat.succ_mul, Nat.cast_add]

/-- The exponent sum of the product of the first generators. -/
theorem toAdd_exponentSum_ascProd {N : ℕ} : ∀ j : ℕ, j ≤ N - 1 →
    Multiplicative.toAdd (BraidGroup.exponentSum N
      (Garside.ascProd (BraidGroup.σNat N) j)) = j
  | 0, _ => by simp [Garside.ascProd_zero]
  | j + 1, h => by
    rw [Garside.ascProd_succ, map_mul, toAdd_mul, toAdd_exponentSum_ascProd j (by omega),
      DualGarside.exponentSum_σNat (by omega), toAdd_ofAdd, Nat.cast_succ]

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- A braid in the crossings is a power of `s` times the braid in the generators. -/
theorem crossHom_eq_smul (N : ℕ) (β : BraidGroup N) :
    (crossHom s N β : Hk s N) = zp s (-Multiplicative.toAdd (BraidGroup.exponentSum N β)) •
      braidHom (((s ^ 2 : Rˣ) : R) - 1) ((s ^ 2 : Rˣ) : R) N β := by
  let h : BraidGroup N →* (Hk s N)ˣ :=
    MonoidHom.mk'
      (fun β => Units.map (algebraMap R (Hk s N) : R →* Hk s N)
          (s ^ (-Multiplicative.toAdd (BraidGroup.exponentSum N β))) *
        braidUnitHom _ _ N β)
      fun α β => Units.ext (by
        simp only [Units.val_mul, map_mul, toAdd_mul, neg_add, zpow_add, Units.coe_map,
          MonoidHom.coe_coe]
        exact (Algebra.commute_algebraMap_left _ _).mul_mul_mul_comm _ _)
  have heq : crossHom s N = h := BraidGroup.hom_ext fun i => Units.ext (by
    rw [crossHom, BraidGroup.lift_σ]
    show ((s⁻¹ : Rˣ) : R) • T _ _ i = algebraMap R (Hk s N) _ * braidHom _ _ N (BraidGroup.σ i)
    rw [BraidGroup.exponentSum_σ, toAdd_ofAdd, zpow_neg_one, braidHom_σ, ← Algebra.smul_def])
  rw [heq, Algebra.smul_def]
  rfl

/-- The powers of the full twist of a bundle. -/
theorem bundleTwist_zpow (g : ℕ) (n : ℤ) :
    bundleTwist s g ^ n =
      crossHom s g ((Garside.ascProd (BraidGroup.σNat g) (g - 1) ^ g) ^ n) := by
  rw [bundleTwist, map_zpow, map_pow]

variable [DecidableEq YoungDiagram] {K : Type} [Field K] [CharZero K] (f : R →+* K)

/-- **A power sum in a cabled torus braid, in the crossings.** If the block traces of `P` are
`c χ_λ (g)`, the `n`-th power of the cable of the torus braid with `FT ^ n P` on one bundle has
the block traces `c χ_ν (N) s ^ (2 n c_ν / (k + 1))`, `c_ν` the sum of the contents. -/
theorem blockTrace_torusInsertion (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))
    {N k g : ℕ} (hg : 0 < g) (hN : N = (k + 1) * g) {n : ℤ}
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) (P : Hk s g) (c : K)
    (hP : ∀ lam : YoungDiagram, lam.card = g →
      Matrix.blockTrace (seminormalRep ht g (mapUnit f (s ^ 2) g P)) Std.shape lam =
        c * (cycleCharacter g lam : K))
    {ν : YoungDiagram} (hν : ν.card = N) :
    Matrix.blockTrace (seminormalRep ht N (mapUnit f (s ^ 2) N
        ((crossHom s N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * g) g ^ n) : Hk s N) *
          slot _ _ N 0 (((bundleTwist s g ^ n : (Hk s g)ˣ) : Hk s g) * P)))) Std.shape ν =
      c * (cycleCharacter N ν : K) *
        f (zp s (n * (2 * contentSum ν / ((k + 1 : ℕ) : ℤ)))) := by
  obtain ⟨b, rfl⟩ : ∃ b, g = b + 1 := ⟨g - 1, by omega⟩
  have hle : k * (b + 1) + (b + 1) = N := by rw [hN, Nat.succ_mul]
  have h0 : 0 + (b + 1) ≤ N := by omega
  have hasc : Garside.ascProd (BraidGroup.σNat (b + 1)) (b + 1 - 1) ^ (b + 1) =
      Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2 := by
    rw [Nat.add_sub_cancel]
    exact (artinFamily_σNat (b + 1)).ascProd_pow_succ_eq (by omega)
  have hX : Multiplicative.toAdd (BraidGroup.exponentSum N
      (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n)) =
      n * (((k * (b + 1) * (b + 1) : ℕ)) : ℤ) := by
    rw [map_zpow, toAdd_zpow, toAdd_exponentSum_blockProd _ (by omega), zsmul_eq_mul]
    rfl
  have hT : Multiplicative.toAdd (BraidGroup.exponentSum (b + 1)
      ((Garside.ascProd (BraidGroup.σNat (b + 1)) (b + 1 - 1) ^ (b + 1)) ^ n)) =
      n * (((b + 1) * b : ℕ) : ℤ) := by
    rw [map_zpow, map_pow, toAdd_zpow, toAdd_pow, toAdd_exponentSum_ascProd _ le_rfl,
      nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    simp
  rw [crossHom_eq_smul, bundleTwist_zpow, crossHom_eq_smul, hX, hT, hasc]
  simp only [slot_of_le _ _ h0, map_smul, mul_smul_comm, smul_mul_assoc, smul_smul, ← zp_add]
  rw [← slot_of_le _ _ h0, mapUnit_smul, map_mul, mapUnit_braidHom, mapUnit_slot f _ h0, map_mul,
    mapUnit_braidHom]
  show blockTraceMap ht N ν _ = _
  rw [map_smul, smul_eq_mul]
  refine (congrArg (_ * ·) (blockTrace_torusCable ht hN hn _ c hP hν)).trans ?_
  rcases eq_or_ne (cycleCharacter N ν) 0 with h | h
  · simp [h]
  have hdvd : ((k + 1 : ℕ) : ℤ) ∣ (N.choose 2 : ℤ) + contentSum ν := by
    subst hN
    exact dvd_of_cycleCharacter_ne_zero b.succ_pos hν h
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hc2 : 2 * (N.choose 2 : ℤ) =
      ((k + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) * ((N : ℤ) - 1) := by
    rw [two_mul_choose_two, hN]
    push_cast
    ring
  have h2 : 2 * contentSum ν =
      ((k + 1 : ℕ) : ℤ) * (2 * q - ((b + 1 : ℕ) : ℤ) * ((N : ℤ) - 1)) := by
    linear_combination 2 * hq - hc2
  rw [hq, Int.mul_ediv_cancel_left _ hq0, h2, Int.mul_ediv_cancel_left _ hq0, ← map_zp,
    mul_left_comm, ← map_mul]
  congr 2
  rw [show zp (s ^ 2) (n * q) = zp s (2 * (n * q)) by
    rw [zp, zp, zpow_mul s, zpow_ofNat], ← zp_add]
  congr 1
  rw [← hle]
  push_cast
  ring

/-- **A trace of a power sum in a cabled torus braid.** The value is the sum over the shapes of
the values at the primitive idempotents times `c χ_ν (N) s ^ (2 n c_ν / (k + 1))`. -/
theorem trace_torusInsertion (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))
    {N k g : ℕ} (hg : 0 < g) (hN : N = (k + 1) * g) {n : ℤ}
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) (P : Hk s g) (c : K)
    (hP : ∀ lam : YoungDiagram, lam.card = g →
      Matrix.blockTrace (seminormalRep ht g (mapUnit f (s ^ 2) g P)) Std.shape lam =
        c * (cycleCharacter g lam : K))
    {S : Type*} [AddCommGroup S] [Module K S]
    (φ : HeckeAlgebraB K ((Units.map (f : R →* K) (s ^ 2) : K) - 1)
      (Units.map (f : R →* K) (s ^ 2) : K) N →ₗ[K] S)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    φ (mapUnit f (s ^ 2) N
        ((crossHom s N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * g) g ^ n) : Hk s N) *
          slot _ _ N 0 (((bundleTwist s g ^ n : (Hk s g)ˣ) : Hk s g) * P))) =
      ∑ ν ∈ diagramsOfSize N, (c * (cycleCharacter N ν : K) *
        f (zp s (n * (2 * contentSum ν / ((k + 1 : ℕ) : ℤ))))) • φ (shapeIdem ht N ν) := by
  rw [trace_eq_sum_blockTrace ht φ hφ]
  exact Finset.sum_congr rfl fun ν hν => by
    rw [blockTrace_torusInsertion s f ht hg hN hn P c hP (mem_diagramsOfSize.1 hν)]

end Crossings

section Words

/-- Words on bundles of one size keep the sizes. -/
theorem sizesAfter_const {α : Type*} (w : List (ℕ × Bool)) (x : α) :
    sizesAfter w (fun _ => x) = fun _ => x := by
  rw [sizesAfter_eq]
  rfl

/-- The word of the product of the generators on `k + 1` bundles of one size is the crossing of
the first `k` bundles with the last one. -/
theorem wordBraid_range (N g : ℕ) : ∀ k : ℕ,
    wordBraid N ((List.range k).map fun i => (i, true)) (fun _ => g) =
      ArtinFamily.blockProd (BraidGroup.σNat N) (k * g) g
  | 0 => by simp [wordBraid]
  | k + 1 => by
    rw [List.range_succ, List.map_append, wordBraid_append, sizesAfter_const, wordBraid_range N g k,
      Nat.succ_mul, ArtinFamily.blockProd_add_left, List.map_singleton, wordBraid, wordBraid,
      mul_one]
    simp [letterBraid, offset]

/-- The repeated word of the product of the generators. -/
theorem wordBraid_replicate_range (N g k : ℕ) : ∀ r : ℕ,
    wordBraid N (List.replicate r ((List.range k).map fun i => (i, true))).flatten (fun _ => g) =
      ArtinFamily.blockProd (BraidGroup.σNat N) (k * g) g ^ (r : ℤ)
  | 0 => by simp [wordBraid]
  | r + 1 => by
    rw [List.replicate_succ, List.flatten_cons, wordBraid_append, sizesAfter_const,
      wordBraid_range, wordBraid_replicate_range N g k r, zpow_natCast, zpow_natCast, ← pow_succ']

end Words

section TorusWord

/-- Base change along the identity does not move the elements. -/
theorem mapUnit_id_apply {R : Type*} [CommRing R] (t : Rˣ) (N : ℕ)
    (x : HeckeAlgebraB R ((t : R) - 1) t N) : mapUnit (RingHom.id R) t N x = x := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => exact mapUnit_algebraMap _ t N r
  | gen i => exact mapUnit_T _ t i
  | add x y hx hy =>
    rw [map_add]
    exact congrArg₂ (· + ·) hx hy
  | mul x y hx hy =>
    rw [map_mul]
    exact congrArg₂ (· * ·) hx hy

variable [DecidableEq YoungDiagram] {K : Type} [Field K] [CharZero K] (s : Kˣ)

/-- The torus word with the full twists and a decoration on the first bundle has, under every
trace, the value of a combination of the primitive idempotents with monomials in `s` as
coefficients. -/
theorem trace_torusWord (ht : Admissible (s ^ 2)) {N k g : ℕ} (hg : 0 < g)
    (hN : N = (k + 1) * g) {r : ℕ} (hr : (k + 1).Coprime r) (P : Hk s g) (c : K)
    (hP : ∀ lam : YoungDiagram, lam.card = g →
      Matrix.blockTrace (seminormalRep ht g P) Std.shape lam = c * (cycleCharacter g lam : K))
    {S : Type*} [AddCommGroup S] [Module K S] (φ : Hk s N →ₗ[K] S)
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) :
    φ (slot _ _ N 0 ((bundleTwist s g : Hk s g) ^ r * P) *
        (crossHom s N (wordBraid N
          (List.replicate r ((List.range k).map fun i => (i, true))).flatten fun _ => g) :
            Hk s N)) =
      φ (∑ ν ∈ diagramsOfSize N, (c * (cycleCharacter N ν : K) *
        zp s ((r : ℤ) * (2 * contentSum ν / ((k + 1 : ℕ) : ℤ)))) • shapeIdem ht N ν) := by
  have h := trace_torusInsertion s (RingHom.id K) ht hg hN
    (Nat.isCoprime_iff_coprime.2 hr : IsCoprime ((k + 1 : ℕ) : ℤ) (r : ℤ))
    P c (fun lam hl => by rw [mapUnit_id_apply]; exact hP lam hl) φ hφ
  rw [mapUnit_id_apply] at h
  rw [hφ, wordBraid_replicate_range, ← Units.val_pow_eq_pow_val, ← zpow_natCast (bundleTwist s g)]
  simp only [map_sum, map_smul]
  exact h

end TorusWord

end LMOV.Cable

end
