/-
Alternating forms on frames of Laurent series.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.RegularSeries
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Forms on frames

A frame is a family of vectors of Laurent series, one for each power `sʲ` and each coordinate,
which from some power on are the standard vectors. The forms on frames are alternating, and vanish
when a vector before a place after which the frame is standard lies in the span of what follows:
these are the semi-infinite forms, the dual of the space of free fermions.

## Main definitions

* `LaszloTheta.standardFrame`, `LaszloTheta.coordinate`: the vectors `sʲ` and the coordinates.
* `LaszloTheta.IsStandardFrom`: frames which are standard from a power on.
* `LaszloTheta.frameForms`: the forms on frames.

## Main results

* `LaszloTheta.frameForms_update`: a form on a frame with one vector replaced by power series.
-/

noncomputable section

open Function

namespace LaszloTheta

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- The vectors `sʲ e_c`, for `k = (j, c)`. -/
def standardFrame (k : ℕ × b) : b → LaurentSeries ℂ :=
  Pi.single k.2 (HahnSeries.single (k.1 : ℤ) 1)

omit [Fintype b] [DecidableEq b] in
/-- The coordinate along `sʲ e_c`, for `k = (j, c)`. -/
def coordinate (k : ℕ × b) : (b → LaurentSeries ℂ) →ₗ[ℂ] ℂ where
  toFun v := (v k.2).coeff k.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The places of the powers below `m`. -/
def window (b : Type*) [Fintype b] (m : ℕ) : Finset (ℕ × b) :=
  Finset.range m ×ˢ Finset.univ

omit [DecidableEq b] in
@[simp]
theorem mem_window {m : ℕ} {k : ℕ × b} : k ∈ window b m ↔ k.1 < m := by
  simp [window]

omit [DecidableEq b] in
/-- Sums over a window. -/
theorem sum_window {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ × b → M) :
    ∑ l ∈ window b m, f l = ∑ k : Fin m × b, f (k.1, k.2) := by
  rw [window, Finset.sum_product, Finset.sum_range, Fintype.sum_prod_type]

omit [Fintype b] in
/-- The coordinates of the standard vectors. -/
theorem coordinate_standardFrame (k l : ℕ × b) :
    coordinate k (standardFrame l) = if k = l then 1 else 0 := by
  simp only [coordinate, standardFrame, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rw [h2, HahnSeries.coeff_single_same]
  · exact HahnSeries.coeff_single_of_ne fun h => h2 (Prod.ext (by exact_mod_cast h) h1)
  · exact absurd (congrArg Prod.snd h2) h1
  · rfl

omit [Fintype b] in
/-- The standard vectors are power series. -/
theorem standardFrame_mem {k : ℕ × b} {n : ℤ} (hk : n ≤ k.1) :
    standardFrame k ∈ regularSeries b n := fun i m hm => by
  rw [standardFrame, Pi.single_apply]
  split_ifs
  · exact HahnSeries.coeff_single_of_ne (by omega)
  · rfl

/-- A vector of power series without its coordinates in a window. -/
theorem sub_sum_mem {v : b → LaurentSeries ℂ} (hv : v ∈ regularSeries b 0) (m : ℕ) :
    v - ∑ l ∈ window b m, coordinate l v • standardFrame l ∈ regularSeries b m := by
  intro i k hk
  rcases lt_or_ge k 0 with h | h
  · refine (regularSeries b 0).sub_mem hv (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (standardFrame_mem (by omega))) i k h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have key : coordinate (k, i) (v - ∑ l ∈ window b m, coordinate l v • standardFrame l) = 0 := by
      rw [map_sub, map_sum, Finset.sum_eq_single (k, i), map_smul, coordinate_standardFrame,
        if_pos rfl, smul_eq_mul, mul_one, sub_self]
      · intro l _ hl
        rw [map_smul, coordinate_standardFrame, if_neg hl.symm, smul_zero]
      · intro hl
        exact absurd (mem_window.2 (by exact_mod_cast hk)) hl
    exact key

/-- The frame consists of the standard vectors from the power `n` on. -/
def IsStandardFrom (n : ℕ) (u : ℕ × b → b → LaurentSeries ℂ) : Prop :=
  ∀ k, n ≤ k.1 → u k = standardFrame k

omit [Fintype b] in
theorem IsStandardFrom.mono {m n : ℕ} {u : ℕ × b → b → LaurentSeries ℂ} (hu : IsStandardFrom n u)
    (h : n ≤ m) : IsStandardFrom m u :=
  fun k hk => hu k (h.trans hk)

omit [Fintype b] in
theorem IsStandardFrom.update {n : ℕ} {u : ℕ × b → b → LaurentSeries ℂ} (hu : IsStandardFrom n u)
    {k : ℕ × b} (hk : k.1 < n) (v : b → LaurentSeries ℂ) : IsStandardFrom n (update u k v) :=
  fun l hl => by rw [update_of_ne (by rintro rfl; omega), hu l hl]

omit [Fintype b] in
/-- If a family with one vector replaced is standard from some power on, so it is for all vectors
at that place. -/
theorem exists_isStandardFrom_update {u : ℕ × b → b → LaurentSeries ℂ} {k : ℕ × b}
    {v : b → LaurentSeries ℂ} (h : ∃ n, IsStandardFrom n (update u k v)) :
    ∃ n, k.1 < n ∧ ∀ w, IsStandardFrom n (update u k w) := by
  obtain ⟨n, hn⟩ := h
  have hk : k.1 < max n (k.1 + 1) := Nat.lt_of_succ_le (le_max_right _ _)
  refine ⟨_, hk, fun w => ?_⟩
  rw [← update_idem v w u]
  exact (hn.mono (le_max_left _ _)).update hk w

/-- The forms on frames: alternating in the vectors, zero on families which are not standard from
any power on, and zero when a vector before the power `n`, from which on the frame is standard, is
replaced by one which vanishes to the order `n`. -/
def frameForms (b : Type*) [Fintype b] [DecidableEq b] :
    Submodule ℂ ((b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ) where
  carrier := {α | (∀ u, (∀ n, ¬IsStandardFrom n u) → α u = 0) ∧
    ∀ n u k v, IsStandardFrom n u → k.1 < n → v ∈ regularSeries b n → α (update u k v) = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro α β ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun u hu => by rw [AlternatingMap.add_apply, h1 u hu, h1' u hu, add_zero],
      fun n u k v hu hk hv => by
        rw [AlternatingMap.add_apply, h2 n u k v hu hk hv, h2' n u k v hu hk hv, add_zero]⟩
  smul_mem' := by
    rintro c α ⟨h1, h2⟩
    exact ⟨fun u hu => by rw [AlternatingMap.smul_apply, h1 u hu, smul_zero],
      fun n u k v hu hk hv => by rw [AlternatingMap.smul_apply, h2 n u k v hu hk hv, smul_zero]⟩

/-- An alternating map of a frame with one vector replaced by power series, along standard vectors
which occur in the frame. -/
theorem map_update_eq (α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ) {u : ℕ × b → b → LaurentSeries ℂ}
    {v : b → LaurentSeries ℂ} {k : ℕ × b} {m : ℕ} (hk : k.1 < m)
    (hv : ∀ l, l.1 < m → l ≠ k → coordinate l v ≠ 0 → u l = standardFrame l) :
    α (update u k v) = coordinate k v * α (update u k (standardFrame k)) +
      α (update u k (v - ∑ l ∈ window b m, coordinate l v • standardFrame l)) := by
  let L := α.toMultilinearMap.toLinearMap u k
  change L v = coordinate k v * L (standardFrame k) + L (v - _)
  rw [map_sub, map_sum, Finset.sum_eq_single k, map_smul, smul_eq_mul, add_sub_cancel]
  · intro l hl hlk
    rw [map_smul]
    rcases eq_or_ne (coordinate l v) 0 with h | h
    · rw [h, zero_smul]
    · refine (congrArg _ (α.map_eq_zero_of_eq _ ?_ hlk)).trans (smul_zero _)
      rw [update_of_ne hlk, update_self, hv l (mem_window.1 hl) hlk h]
  · intro h
    exact absurd (mem_window.2 hk) h

/-- **A form on a frame with one vector replaced by power series**, along standard vectors which
occur in the frame. -/
theorem frameForms_update {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ} (hα : α ∈ frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) {v : b → LaurentSeries ℂ}
    (hv0 : v ∈ regularSeries b 0) (k : ℕ × b)
    (hv : ∀ l, coordinate l v ≠ 0 → u l = standardFrame l) :
    α (update u k v) = coordinate k v * α u := by
  have hk : k.1 < max n (k.1 + 1) := Nat.lt_of_succ_le (le_max_right _ _)
  rw [map_update_eq α hk fun l _ _ h => hv l h,
    hα.2 _ u k _ (hu.mono (le_max_left _ _)) hk (sub_sum_mem hv0 _), add_zero]
  rcases eq_or_ne (coordinate k v) 0 with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [← hv k h, update_eq_self]

/-- A form on a frame with one vector replaced by one in the span of the standard part. -/
theorem frameForms_update_of_mem {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {v : b → LaurentSeries ℂ} (hv : v ∈ regularSeries b n) (k : ℕ × b) :
    α (update u k v) = coordinate k v * α u :=
  frameForms_update hα hu (fun i m hm => hv i m (by omega)) k fun l hl => hu l <| by
    by_contra h
    exact hl (hv l.2 l.1 (by exact_mod_cast not_le.1 h))

end LaszloTheta

end
