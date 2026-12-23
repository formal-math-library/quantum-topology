/-
The trace of a braid with the symmetriser on its first strands.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute
import Canon.Lemmas.QuiverSeries.SkeinModel.RowIdempotent
import Canon.Lemmas.Soergel.Symmetrizer.WordAction

/-!
# The trace of a braid with a symmetriser

The framed HOMFLY trace at `x = 1` of a braid times the symmetriser of `r` strands on its first
strands satisfies the skein relation, takes the factors `v⁻¹` and `v` at stabilisations in the
middle of a product and on `r` strands is a power of `s` times the trace of the symmetriser.

## Main definitions

* `FurtherTheory.KRSSEuler.symTrace`: this trace.

## Main results

* `FurtherTheory.KRSSEuler.symTrace_skein`, `FurtherTheory.KRSSEuler.symTrace_markov_pos`,
  `FurtherTheory.KRSSEuler.symTrace_markov_neg`, `FurtherTheory.KRSSEuler.symTrace_block`.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Braid Homfly Soergel QuiverSeries.SkeinModel

variable {F : Type*} [Field F] (v s : Fˣ) {r : ℕ}

/-- The symmetriser on the first strands. -/
def blockSym (r N : ℕ) (h : r ≤ N) : skeinAlg s N :=
  SkeinAlgebra.shiftAlg _ _ 0 ((zero_add r).le.trans h) (rowSym s r)

/-- The trace of a braid times the symmetriser on its first `r` strands; zero on fewer
strands. -/
def symTrace (r N : ℕ) (y : BraidGroup N) : F :=
  if h : r ≤ N then
    skeinTrace 1 v s N (SkeinAlgebra.ofBraid _ _ y * blockSym s r N h)
  else 0

variable {v s}

/-- The trace on at least `r` strands. -/
theorem symTrace_of_le {N : ℕ} (h : r ≤ N) (y : BraidGroup N) :
    symTrace v s r N y = skeinTrace 1 v s N (SkeinAlgebra.ofBraid _ _ y * blockSym s r N h) :=
  dif_pos h

/-- The skein relation in the algebra. -/
theorem ofBraid_inv_eq {N : ℕ} (i : Fin (N - 1)) :
    (SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i)⁻¹ : skeinAlg s N) =
      SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i) - ((s : F) - (s : F)⁻¹) • 1 := by
  have h := SkeinAlgebra.ofBraid_skein ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) i
  simp only [Units.val_one, inv_one, one_smul] at h ⊢
  rw [← h]
  abel

/-- **The skein relation.** -/
theorem symTrace_skein {N : ℕ} (h : r ≤ N) (x y : BraidGroup N) (i : Fin (N - 1)) :
    symTrace v s r N (x * BraidGroup.σ i * y) - symTrace v s r N (x * (BraidGroup.σ i)⁻¹ * y) =
      ((s : F) - (s : F)⁻¹) * symTrace v s r N (x * y) := by
  rw [symTrace_of_le h, symTrace_of_le h, symTrace_of_le h]
  simp only [map_mul, ofBraid_inv_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    map_sub, map_smul, smul_eq_mul, sub_sub_cancel]

/-- A braid with one more straight strand in the algebra. -/
theorem ofBraid_inclSucc {N : ℕ} (x : BraidGroup N) :
    (SkeinAlgebra.ofBraid _ _ (BraidGroup.inclSucc N x) : skeinAlg s (N + 1)) =
      SkeinAlgebra.incl _ _ (Nat.le_succ N) (SkeinAlgebra.ofBraid _ _ x) := by
  rw [SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid]
  rfl

/-- The symmetriser with one more straight strand. -/
theorem blockSym_succ {N : ℕ} (h : r ≤ N) :
    blockSym s r (N + 1) (h.trans (Nat.le_succ N)) =
      SkeinAlgebra.incl _ _ (Nat.le_succ N) (blockSym s r N h) := by
  have e : SkeinAlgebra.shiftAlg ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) 0
      ((zero_add r).le.trans (h.trans (Nat.le_succ N))) =
      (SkeinAlgebra.incl _ _ (Nat.le_succ N)).comp
        (SkeinAlgebra.shiftAlg _ _ 0 ((zero_add r).le.trans h)) :=
    SkeinAlgebra.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, SkeinAlgebra.shiftAlg_ofBraid, SkeinAlgebra.shiftAlg_ofBraid,
        BraidGroup.shiftHom_σ, BraidGroup.shiftHom_σ, SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid,
        MonoidHom.comp_apply, BraidGroup.lift_σ]
      rfl
  exact DFunLike.congr_fun e (rowSym s r)

variable (hz : (s : F) - (s : F)⁻¹ ≠ 0) (hv : (v : F) ^ 2 ≠ 1)

include hz hv in
/-- A positive stabilisation in the middle of a product. -/
theorem skeinTrace_incl_mul_σ_mul_incl (m : ℕ) (a b : skeinAlg s (m + 1)) :
    skeinTrace 1 v s (m + 2) (SkeinAlgebra.incl _ _ (Nat.le_succ (m + 1)) a *
        SkeinAlgebra.ofBraid _ _ (BraidGroup.σ (n := m + 2) (Fin.last m)) *
        SkeinAlgebra.incl _ _ (Nat.le_succ (m + 1)) b) =
      (v : F)⁻¹ * skeinTrace 1 v s (m + 1) (a * b) := by
  rw [skeinTrace_apply, skeinTrace_apply, map_mul (skeinToHecke 1 s (m + 2)),
    map_mul (skeinToHecke 1 s (m + 2)), map_mul (skeinToHecke 1 s (m + 1)), skeinToHecke_incl,
    skeinToHecke_incl, skeinToHecke_ofBraid, skeinBraidHom_σ, mul_smul_comm, smul_mul_assoc,
    map_smul, smul_eq_mul, HeckeAlgebraB.Induced.family_mid, circleValue, heckeParam,
    pow_succ, one_mul, Units.val_inv_eq_inv_val]
  have h0 : (v : F) ≠ 0 := v.ne_zero
  have hs : (s : F) ≠ 0 := s.ne_zero
  have h1 : 1 - (v : F) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have key : ∀ z : F, z ≠ 0 →
      ((v : F)⁻¹ - v) / z * ((s : F)⁻¹ * ((s : F) * z / (1 - (v : F) ^ 2))) = (v : F)⁻¹ := by
    intro z hz'
    field_simp
  have key' := key _ hz
  set C := ((v : F)⁻¹ - v) / ((s : F) - (s : F)⁻¹) with hC
  set H := (s : F) * ((s : F) - (s : F)⁻¹) / (1 - (v : F) ^ 2) with hH
  linear_combination C ^ (m + 1) * HeckeAlgebraB.Induced.family H (m + 1)
    (skeinToHecke 1 s (m + 1) a * skeinToHecke 1 s (m + 1) b) * key'

omit hz hv in
/-- A straight strand added. -/
theorem skeinTrace_incl (m : ℕ) (a : skeinAlg s m) :
    skeinTrace 1 v s (m + 1) (SkeinAlgebra.incl _ _ (Nat.le_succ m) a) =
      circleValue v s * skeinTrace 1 v s m a := by
  rw [skeinTrace_apply, skeinTrace_apply, skeinToHecke_incl, HeckeAlgebraB.Induced.family_incl,
    pow_succ]
  ring

include hz hv in
/-- **A positive stabilisation.** -/
theorem symTrace_markov_pos {m : ℕ} (h : r ≤ m + 1) (x y : BraidGroup (m + 1)) :
    symTrace v s r (m + 2) (BraidGroup.inclSucc (m + 1) x *
        BraidGroup.σ (n := m + 2) (Fin.last m) * BraidGroup.inclSucc (m + 1) y) =
      (v : F)⁻¹ * symTrace v s r (m + 1) (x * y) := by
  rw [symTrace_of_le (h.trans (Nat.le_succ _)), symTrace_of_le h,
    map_mul (SkeinAlgebra.ofBraid _ _),
    map_mul (SkeinAlgebra.ofBraid _ _), map_mul (SkeinAlgebra.ofBraid _ _) x y,
    ofBraid_inclSucc, ofBraid_inclSucc, blockSym_succ h, mul_assoc (_ * _),
    ← map_mul (SkeinAlgebra.incl _ _ (Nat.le_succ (m + 1))),
    skeinTrace_incl_mul_σ_mul_incl hz hv, mul_assoc]

include hz hv in
/-- **A negative stabilisation.** -/
theorem symTrace_markov_neg {m : ℕ} (h : r ≤ m + 1) (x y : BraidGroup (m + 1)) :
    symTrace v s r (m + 2) (BraidGroup.inclSucc (m + 1) x *
        (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ * BraidGroup.inclSucc (m + 1) y) =
      (v : F) * symTrace v s r (m + 1) (x * y) := by
  rw [symTrace_of_le (h.trans (Nat.le_succ _)), symTrace_of_le h,
    map_mul (SkeinAlgebra.ofBraid _ _),
    map_mul (SkeinAlgebra.ofBraid _ _), map_mul (SkeinAlgebra.ofBraid _ _) x y,
    ofBraid_inclSucc, ofBraid_inclSucc, blockSym_succ h, mul_assoc (_ * _),
    ← map_mul (SkeinAlgebra.incl _ _ (Nat.le_succ (m + 1))), ofBraid_inv_eq, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul (SkeinAlgebra.incl _ _ (Nat.le_succ (m + 1))),
    map_sub, map_smul, skeinTrace_incl_mul_σ_mul_incl hz hv, skeinTrace_incl,
    mul_assoc, smul_eq_mul, circleValue]
  have h0 : (v : F) ≠ 0 := v.ne_zero
  rw [← mul_assoc ((s : F) - (s : F)⁻¹), mul_div_cancel₀ _ hz]
  ring

/-- The symmetriser absorbs the braids of a word. -/
theorem rowSym_mul_ofBraid_mk (hp : ∀ n, 0 < n → ((s : F) ^ 2) ^ n ≠ 1)
    (w : List (Fin (r - 1) × Bool)) :
    rowSym s r * SkeinAlgebra.ofBraid _ _ (BraidGroup.mk r (FreeGroup.mk w)) =
      ((s : F) ^ wordExp w) • rowSym s r := by
  induction w with
  | nil =>
    rw [show BraidGroup.mk r (FreeGroup.mk []) = 1 from map_one _, map_one, mul_one, wordExp_nil,
      zpow_zero, one_smul]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h := QuiverSeries.RibbonSkein.absorbsRight_sym hp s.ne_zero (isBraidSeq_skeinUnit s r)
      (skeinUnit_sub s r) (s := 0) (n := r) (by omega) i.val (Nat.zero_le _)
      (by have := i.isLt; omega)
    rw [val_skeinUnit, BraidGroup.σNat_of_lt i.isLt] at h
    have hmk : BraidGroup.mk r (FreeGroup.mk ((i, b) :: w)) =
        (cond b (BraidGroup.σ i) (BraidGroup.σ i)⁻¹) * BraidGroup.mk r (FreeGroup.mk w) := by
      cases b <;> rfl
    rw [hmk, map_mul, ← mul_assoc, wordExp_cons, zpow_add₀ s.ne_zero]
    cases b
    · have h' : rowSym s r * SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i)⁻¹ =
          (s : F)⁻¹ • rowSym s r := by
        calc rowSym s r * SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i)⁻¹
            = (s : F)⁻¹ • ((s : F) • rowSym s r) * SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i)⁻¹ := by
              rw [inv_smul_smul₀ s.ne_zero]
          _ = _ := by
              rw [show (s : F) • rowSym s r = _ from h.symm, smul_mul_assoc, mul_assoc, ← map_mul,
                mul_inv_cancel, map_one, mul_one]
              rfl
      rw [cond_false, h', smul_mul_assoc, ih, smul_smul]
      simp
    · rw [cond_true]
      rw [show rowSym s r * SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i) = (s : F) • rowSym s r from h,
        smul_mul_assoc, ih, smul_smul]
      simp

/-- **The braids of the block.** -/
theorem symTrace_block (hp : ∀ n, 0 < n → ((s : F) ^ 2) ^ n ≠ 1)
    (w : List (Fin (r - 1) × Bool)) :
    symTrace v s r r (BraidGroup.mk r (FreeGroup.mk w)) =
      (s : F) ^ wordExp w * skeinTrace 1 v s r (rowSym s r) := by
  have e : blockSym s r r le_rfl = rowSym s r := by
    have e : SkeinAlgebra.shiftAlg ((1 : Fˣ) : F)⁻¹ ((s : F) - (s : F)⁻¹) 0
        ((zero_add r).le.trans le_rfl) = AlgHom.id F _ :=
      SkeinAlgebra.algHom_ext _ _ fun i => by
        rw [SkeinAlgebra.shiftAlg_ofBraid, BraidGroup.shiftHom_zero_self, AlgHom.id_apply]
    exact DFunLike.congr_fun e (rowSym s r)
  rw [symTrace_of_le le_rfl, e, skeinTrace_mul_comm, rowSym_mul_ofBraid_mk hp, map_smul,
    smul_eq_mul]

end FurtherTheory.KRSSEuler
