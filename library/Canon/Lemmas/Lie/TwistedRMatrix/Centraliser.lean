import Canon.Lemmas.Lie.ClassicalRMatrix.MaximalSolvable
import Canon.Lemmas.Lie.Graded.Solvable
import Canon.Lemmas.Lie.TwistedRMatrix.Weights

/-!
# The centraliser of a torus in degree zero

The vectors of weight zero of a torus in degree zero of a periodic grading commute. Those orthogonal
to the torus form a graded subalgebra without a part of degree zero, which is solvable by Kreknin's
theorem; so the centraliser is solvable, and its brackets are orthogonal to it.

## Main definitions

* `LieAlgebra.gradedSubalgebra`: the sum of a family of subspaces multiplicative for the bracket.

## Main results

* `LieAlgebra.isSolvable_gradedSubalgebra`: it is solvable when the degree zero is missing.
* `LieAlgebra.IsLoopTorus.lie_eq_zero_of_mem_zero`: vectors of weight zero commute.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

section Graded

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Brackets of the sums of two families of subspaces. -/
theorem lie_mem_iSup {A B C : ℤ → Submodule R L}
    (hC : ∀ {m n : ℤ} {x y : L}, x ∈ A m → y ∈ B n → ⁅x, y⁆ ∈ C (m + n)) {x y : L}
    (hx : x ∈ ⨆ n, A n) (hy : y ∈ ⨆ n, B n) : ⁅x, y⁆ ∈ ⨆ n, C n := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem m u hu =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
    | mem n v hv => exact Submodule.mem_iSup_of_mem (m + n) (hC hu hv)

/-- The sum of a family of subspaces multiplicative for the bracket. -/
def gradedSubalgebra (D : ℤ → Submodule R L)
    (hD : ∀ {m n : ℤ} {x y : L}, x ∈ D m → y ∈ D n → ⁅x, y⁆ ∈ D (m + n)) : LieSubalgebra R L where
  toSubmodule := ⨆ n, D n
  lie_mem' := lie_mem_iSup hD

/-- The sum of a periodic family without a part of degree zero is solvable. -/
theorem isSolvable_gradedSubalgebra {N : ℕ} (hN : N ≠ 0) {D : ℤ → Submodule R L}
    (hD : ∀ {m n : ℤ} {x y : L}, x ∈ D m → y ∈ D n → ⁅x, y⁆ ∈ D (m + n))
    (hper : ∀ {m n : ℤ}, (N : ℤ) ∣ m - n → D m = D n) (h0 : D 0 = ⊥) :
    IsSolvable (gradedSubalgebra D hD) := by
  have : NeZero N := ⟨hN⟩
  refine isSolvable_of_zmod_graded (R := R) (n := N)
    (fun a ↦ (D (a.val : ℤ)).comap (gradedSubalgebra D hD).toSubmodule.subtype) ?_ ?_ ?_
  · rw [ZMod.val_zero, Nat.cast_zero, h0, Submodule.comap_bot, Submodule.ker_subtype]
  · intro a b x y hx hy
    have h1 : D ((a + b).val : ℤ) = D (a.val + b.val : ℤ) := hper (by
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simp)
    change ⁅(x : L), (y : L)⁆ ∈ D ((a + b).val : ℤ)
    rw [h1]
    exact hD hx hy
  · refine Submodule.map_injective_of_injective
      (gradedSubalgebra D hD).toSubmodule.injective_subtype ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (iSup_le fun t ↦ Submodule.map_subtype_le _ _) (iSup_le fun n x hx ↦ ?_)
    refine Submodule.mem_iSup_of_mem (n : ZMod N) ⟨⟨x, Submodule.mem_iSup_of_mem n hx⟩, ?_, rfl⟩
    change x ∈ D (((n : ZMod N).val : ℕ) : ℤ)
    rwa [hper (n := n)]
    rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
    simp

end Graded

namespace IsLoopTorus

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {h : LieSubalgebra K L} {N : ℕ} {V : ℤ → Submodule K L}
  {m n : ℤ} {x y : L}

variable (hV : IsLoopTorus N V h)
include hV

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L] in
theorem lie_mem_zero (hx : x ∈ loopWeight V h 0 m) (hy : y ∈ loopWeight V h 0 n) :
    ⁅x, y⁆ ∈ loopWeight V h 0 (m + n) := by
  simpa using hV.lie_mem_loopWeight hx hy

omit [CharZero K] in
/-- The vectors of weight zero span a solvable subalgebra. -/
theorem isSolvable_zero : IsSolvable
    (gradedSubalgebra (fun n ↦ loopWeight V h 0 n) fun hx hy ↦ hV.lie_mem_zero hx hy) := by
  -- the part orthogonal to the torus
  let D : ℤ → Submodule K L := fun n ↦ loopWeight V h 0 n ⊓ ⨅ k : h, (killingForm K L (k : L)).ker
  have hD : ∀ {n x}, x ∈ D n ↔ x ∈ loopWeight V h 0 n ∧ ∀ k ∈ h, killingForm K L k x = 0 := by
    simp [D, Submodule.mem_iInf]
  have hDlie : ∀ {m n : ℤ} {x y : L}, x ∈ loopWeight V h 0 m → y ∈ loopWeight V h 0 n →
      ⁅x, y⁆ ∈ D (m + n) := fun {m n x y} hx hy ↦ hD.2 ⟨hV.lie_mem_zero hx hy, fun k hk ↦ by
    rw [← LieModule.traceForm_apply_lie_apply, (mem_loopWeight.1 hx).2 k hk]
    simp⟩
  have hI : IsSolvable (gradedSubalgebra D fun hx hy ↦ hDlie (hD.1 hx).1 (hD.1 hy).1) := by
    refine isSolvable_gradedSubalgebra hV.grading.ne_zero _ (fun hd ↦ ?_) ?_
    · simp only [D, hV.loopWeight_eq_of_dvd hd]
    · refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
      obtain ⟨h1, h2⟩ := hD.1 hx
      exact hV.eq_zero_of_forall_killingForm (hV.mem_loopWeight_zero.1 h1) fun y hy ↦ by
        rw [LieModule.traceForm_comm]; exact h2 y hy
  have hh : IsSolvable h := by
    have : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hV.lie_eq_zero x x.2 y y.2)⟩
    infer_instance
  refine isSolvable_of_ideal_sup_eq
    (I := gradedSubalgebra D fun hx hy ↦ hDlie (hD.1 hx).1 (hD.1 hy).1)
    (M := h) (fun x hx y hy ↦ ?_) (fun x hx ↦ ?_) (iSup_le fun n x hx ↦ ?_)
  · exact lie_mem_iSup (fun hx hy ↦ hDlie hx (hD.1 hy).1) hx hy
  · exact Submodule.mem_iSup_of_mem 0 (hV.mem_loopWeight_zero.2 hx)
  · by_cases hd : (N : ℤ) ∣ n
    · refine Submodule.mem_sup_right (hV.mem_loopWeight_zero.1 ?_)
      rwa [← hV.loopWeight_eq_of_dvd (m := n) (by simpa using hd)]
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem n (hD.2 ⟨hx, fun k hk ↦ ?_⟩))
      exact hV.grading.form_eq_zero (by simpa using hd) (hV.le_zero k hk) hx.1

omit [CharZero K] in
/-- A vector of weight zero orthogonal to all of them is zero. -/
theorem eq_zero_of_mem_zero (hx : x ∈ loopWeight V h 0 n)
    (h0 : ∀ y ∈ loopWeight V h 0 (-n), killingForm K L x y = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨w, hw, hxw⟩ := hV.exists_killingForm_ne_zero (zero_mem h) hx hx0
  exact hxw (h0 w (by simpa using hw))

/-- A vector of weight zero that acts nilpotently is zero. -/
theorem eq_zero_of_isNilpotent (hx : x ∈ loopWeight V h 0 n)
    (hn : _root_.IsNilpotent (ad K L x)) : x = 0 := by
  refine hV.eq_zero_of_mem_zero hx fun y hy ↦ ?_
  have := hV.isSolvable_zero
  have h1 := (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (M := L)
    (L := gradedSubalgebra (fun n ↦ loopWeight V h 0 n) fun hx hy ↦ hV.lie_mem_zero hx hy)
    ⟨x, Submodule.mem_iSup_of_mem n hx⟩ ⟨y, Submodule.mem_iSup_of_mem (-n) hy⟩).2 hn
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h1).eq_zero

/-- Vectors of weight zero commute. -/
theorem lie_eq_zero_of_mem_zero (hx : x ∈ loopWeight V h 0 m) (hy : y ∈ loopWeight V h 0 n) :
    ⁅x, y⁆ = 0 := by
  have := hV.isSolvable_zero
  exact hV.eq_zero_of_isNilpotent (hV.lie_mem_zero hx hy)
    (LieModule.isNilpotent_toEnd_lie_and_mul (K := K) (M := L)
      (L := gradedSubalgebra (fun n ↦ loopWeight V h 0 n) fun hx hy ↦ hV.lie_mem_zero hx hy)
      ⟨x, Submodule.mem_iSup_of_mem m hx⟩ ⟨y, Submodule.mem_iSup_of_mem n hy⟩).1

end IsLoopTorus

end LieAlgebra
