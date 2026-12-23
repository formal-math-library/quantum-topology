import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopPairs
import Canon.Lemmas.Lie.TwistedRMatrix.Centraliser

/-!
# Weight lines of a family of operators

A family of operators with the equations of a trigonometric r-matrix has a torus in degree zero that
preserves its eigenspaces. Each line of nonzero weight then lies in `one` or in the eigenspace of
`0`: otherwise the weight, as an element of the torus, would be isotropic. The vectors of weight
zero lie in `one` in positive degrees.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.exists_isLoopTorus`: the torus.
* `LieAlgebra.IsLoopTorus.mem_one_or_zero`: the dichotomy of a line.
* `LieAlgebra.IsLoopTorus.mem_one_of_pos`: the centraliser in positive degrees.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.BelavinDrinfeld

namespace LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {h : LieSubalgebra K L} {N : ℕ} {V : ℤ → Submodule K L}
  {F : ℤ → Module.End K L} {m n : ℤ} {s t e f u v x : L}

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L] in
/-- There are arbitrarily high degrees in each class. -/
theorem IsPeriodicGrading.exists_lt_of_dvd {B : LinearMap.BilinForm K L}
    (hV : IsPeriodicGrading B N V) (D m : ℤ) : ∃ d, D < d ∧ (N : ℤ) ∣ d - m := by
  have hN : (0 : ℤ) < N := by have := hV.ne_zero; omega
  refine ⟨m + N * (|D| + |m| + 1), ?_, by simp⟩
  have h1 : (1 : ℤ) * (|D| + |m| + 1) ≤ N * (|D| + |m| + 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have := neg_abs_le m
  have := le_abs_self D
  omega

/-- The torus of a family. -/
theorem BelavinDrinfeld.IsLoopCayley.exists_isLoopTorus
    (hF : IsLoopCayley (killingForm K L) N V F) : ∃ h, IsLoopTorus N V h ∧ IsFramedBy h V F := by
  obtain ⟨h, hab, hle, hss, hcen, hst⟩ := hF.exists_frame
  exact ⟨h, ⟨hF.grading, fun x hx ↦ hle hx, fun x hx y hy ↦
      congrArg Subtype.val (trivial_lie_zero h h ⟨x, hx⟩ ⟨y, hy⟩), hss, hcen⟩,
    ⟨hle, fun k hk n ↦ (hst k hk n).1, fun k hk n ↦ (hst k hk n).2.1,
      fun k hk n ↦ (hst k hk n).2.2.1, fun k hk n ↦ (hst k hk n).2.2.2⟩⟩

omit [CharZero K] [IsKilling K L] [IsAlgClosed K] in
/-- An element of `upper` of negative degree acts nilpotently. -/
theorem BelavinDrinfeld.IsLoopCayley.isNilpotent_ad_of_mem_upper {B : LinearMap.BilinForm K L}
    (hF : IsLoopCayley B N V F) (hn : n < 0) (hu : u ∈ loopUpper V F n) :
    _root_.IsNilpotent (ad K L u) := by
  obtain ⟨D, hD⟩ := hF.upper_eq_zero_of_lt
  obtain ⟨D', hD'⟩ := hF.eventually_mem
  refine (Module.End.isNilpotent_iff_of_finite).2 fun y ↦ ?_
  have hy : y ∈ ⨆ m, V m := by rw [hF.grading.iSup_eq_top]; trivial
  induction hy using Submodule.iSup_induction' with
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨i + j, ?_⟩
    rw [map_add, pow_map_zero_of_le (Nat.le_add_right i j) hi,
      pow_map_zero_of_le (Nat.le_add_left j i) hj, add_zero]
  | mem m y hy =>
    obtain ⟨d, hd, hdm⟩ := hF.grading.exists_lt_of_dvd D' m
    have hyd : y ∈ loopUpper V F d :=
      IsLoopCayley.one_le_upper d ((hD' d y (by rwa [hF.grading.eq_of_dvd hdm])).1 hd)
    have hk : ∀ k : ℕ, (ad K L u ^ k) y ∈ loopUpper V F (d + n * k) := by
      intro k
      induction k with
      | zero => simpa using hyd
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ad_apply]
        push_cast
        rw [show d + n * ((k : ℤ) + 1) = n + (d + n * k) by ring]
        exact hF.lie_mem_upper hu ih
    refine ⟨D + d.natAbs + 1, hD _ _ ?_ (hk _)⟩
    have h1 : n * ((D + d.natAbs + 1 : ℕ) : ℤ) ≤ -1 * ((D + d.natAbs + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega

namespace IsLoopTorus

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L] in
/-- The torus of the reversed grading. -/
theorem reverse (hV : IsLoopTorus N V h) : IsLoopTorus N (fun n ↦ V (-n)) h where
  grading := hV.grading.reverse
  le_zero := by simpa using hV.le_zero
  lie_eq_zero := hV.lie_eq_zero
  semisimple := hV.semisimple
  mem_of_lie_eq_zero := by simpa using hV.mem_of_lie_eq_zero

variable (hV : IsLoopTorus N V h)
include hV

/-- A stable subspace that is not orthogonal to a line contains the opposite one. -/
theorem loopWeight_le_of_killingForm_ne_zero {W : Submodule K L} (hW : ∀ k ∈ h, ∀ x ∈ W, ⁅k, x⁆ ∈ W)
    (hWV : W ≤ V (-n)) (hx : x ∈ W) (ht : t ∈ h) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t n)
    (hne : killingForm K L x e ≠ 0) : loopWeight V h (-t) (-n) ≤ W := by
  obtain ⟨s, u, ⟨huW, hu⟩, hne'⟩ : ∃ s : h, ∃ u ∈ W ⊓ loopWeight V h s (-n),
      killingForm K L u e ≠ 0 := by
    by_contra! h0
    refine hne ?_
    have hx' := hV.mem_iSup_inf_loopWeight hW hWV hx
    clear hne hx
    induction hx' using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | mem s u hu => exact h0 s u hu
  have hs : (s : L) = -t := by
    by_contra hst
    exact hne' (hV.killingForm_eq_zero_of_add_ne_zero s.2 ht hu he
      fun h0 ↦ hst (eq_neg_of_add_eq_zero_left h0))
  rw [hs] at hu
  intro y hy
  obtain ⟨c, rfl⟩ := hV.exists_eq_smul (neg_mem ht) (neg_ne_zero.2 ht0) hu
    (fun h0 ↦ hne' (by rw [h0, map_zero, LinearMap.zero_apply])) hy
  exact W.smul_mem c huW

variable (hH : IsFramedBy h V F) (hF : IsLoopCayley (killingForm K L) N V F)
include hH hF

/-- A line of `upper` lies in `one`. -/
theorem mem_one_of_mem_upper (ht : t ∈ h) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t n)
    (heu : e ∈ loopUpper V F n) : e ∈ loopOne V F n := by
  have hnd := IsKilling.killingForm_nondegenerate K L
  by_contra hno
  have he0 : e ≠ 0 := fun h0 ↦ hno (h0 ▸ zero_mem _)
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ loopUpper V F (-n), killingForm K L e u ≠ 0 := by
    by_contra! h0
    exact hno (hF.mem_one_of_orthogonal hnd he.1 h0)
  have hneg := hV.loopWeight_le_of_killingForm_ne_zero (hH.lie_upper · · (-n))
    (IsLoopCayley.upper_le _) hu ht ht0 he (by rwa [LieModule.traceForm_comm])
  obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero ht he he0
  have hf' := hneg hf
  rw [IsLoopCayley.upper_eq_one_sup_middle] at heu hf'
  obtain ⟨o, ho, m, hm, hom⟩ := Submodule.mem_sup.mp heu
  obtain ⟨o', ho', m', hm', hom'⟩ := Submodule.mem_sup.mp hf'
  obtain ⟨M, hM, hle⟩ := hF.exists_isSolvable_middle
  have ho1 : ⁅o, o'⁆ + ⁅o, m'⁆ + ⁅m, o'⁆ ∈ loopOne V F 0 := by
    have h1 := hF.lie_mem_one (IsLoopCayley.one_le_upper n ho) ho'
    have h2 := hF.lie_mem_one (IsLoopCayley.middle_le_upper (-n) hm') ho
    have h3 := hF.lie_mem_one (IsLoopCayley.middle_le_upper n hm) ho'
    rw [add_neg_cancel] at h1 h3
    rw [neg_add_cancel, ← lie_skew, neg_mem_iff] at h2
    exact add_mem (add_mem h1 h2) h3
  set c := ⁅o, o'⁆ + ⁅o, m'⁆ + ⁅m, o'⁆
  have hd : ⁅m, m'⁆ ∈ loopUpper V F 0 := by
    simpa using hF.lie_mem_upper (IsLoopCayley.middle_le_upper n hm)
      (IsLoopCayley.middle_le_upper (-n) hm')
  have ht' : killingForm K L e f • t = c + ⁅m, m'⁆ := by
    rw [← hV.lie_eq_smul ht he hf, ← hom, ← hom']
    simp only [add_lie, lie_add, c]
    abel
  have hzero : killingForm K L (killingForm K L e f • t) (killingForm K L e f • t) = 0 := by
    have h1 : killingForm K L c c = 0 :=
      hF.form_one_upper ho1 (by simpa using IsLoopCayley.one_le_upper 0 ho1)
    have h2 : killingForm K L c ⁅m, m'⁆ = 0 := hF.form_one_upper ho1 (by simpa using hd)
    have h3 : killingForm K L ⁅m, m'⁆ ⁅m, m'⁆ = 0 := by
      let a : M := ⟨m, hle n hm⟩
      let b : M := ⟨m', hle (-n) hm'⟩
      have hn := (isNilpotent_toEnd_lie_and_mul (K := K) (L := M) (M := L) a b).1
      have := (isNilpotent_toEnd_lie_and_mul (K := K) (L := M) (M := L) ⁅a, b⁆ ⁅a, b⁆).2 hn
      exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
    rw [ht']
    simp only [map_add, LinearMap.add_apply, h1, h2, h3, add_zero, zero_add]
    rw [LieModule.traceForm_comm]
    exact h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hef, false_or] at hzero
  exact hV.killingForm_self_ne_zero (isLoopWeight_of_mem ht he he0) ht0 hzero

/-- A line of nonzero weight lies in `one` or in the eigenspace of `0`. -/
theorem mem_one_or_zero (ht : t ∈ h) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t n) :
    e ∈ loopOne V F n ∨ e ∈ loopEigen V F 0 n := by
  have hnd := IsKilling.killingForm_nondegenerate K L
  by_cases h1 : ∀ u ∈ loopUpper V F (-n), killingForm K L e u = 0
  · exact Or.inl (hF.mem_one_of_orthogonal hnd he.1 h1)
  right
  push Not at h1
  obtain ⟨u, hu, hne⟩ := h1
  have he0 : e ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero, LinearMap.zero_apply])
  have hneg := hV.loopWeight_le_of_killingForm_ne_zero (hH.lie_upper · · (-n))
    (IsLoopCayley.upper_le _) hu ht ht0 he (by rwa [LieModule.traceForm_comm])
  by_contra hno
  obtain ⟨v, hv, hne'⟩ : ∃ v ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) (- -n),
      killingForm K L e v ≠ 0 := by
    by_contra! h0
    have := hF.dual.mem_one_of_orthogonal (n := -n) hnd (by rw [neg_neg]; exact he.1) h0
    rw [loopOne, IsLoopCayley.eigen_dual, neg_neg, sub_self] at this
    exact hno this
  rw [neg_neg] at hv
  have hneg' := hV.loopWeight_le_of_killingForm_ne_zero (hH.lie_upper_dual · · n)
    (IsLoopCayley.upper_le _) hv ht ht0 he (by rwa [LieModule.traceForm_comm])
  obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero ht he he0
  have h2 := hV.mem_one_of_mem_upper hH hF (neg_mem ht) (neg_ne_zero.2 ht0) hf (hneg hf)
  have h3 := hV.reverse.mem_one_of_mem_upper hH.dual hF.dual (n := n) (neg_mem ht)
    (neg_ne_zero.2 ht0) hf (hneg' hf)
  rw [loopOne, IsLoopCayley.eigen_dual, sub_self] at h3
  exact hef (by rw [IsLoopCayley.one_inf_zero (-n) h2 h3, map_zero])

/-- Vectors of weight zero and positive degree lie in `one`. -/
theorem mem_one_of_pos (hn : 0 < n) (hx : x ∈ loopWeight V h 0 n) : x ∈ loopOne V F n := by
  refine hF.mem_one_of_orthogonal (IsKilling.killingForm_nondegenerate K L) hx.1 fun u hu ↦ ?_
  have hu' := hV.mem_iSup_inf_loopWeight (hH.lie_upper · · (-n)) (IsLoopCayley.upper_le _) hu
  clear hu
  induction hu' using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mem s v hv =>
    by_cases hs : (s : L) = 0
    · rw [hs] at hv
      rw [hV.eq_zero_of_isNilpotent hv.2 (hF.isNilpotent_ad_of_mem_upper (by omega) hv.1), map_zero]
    · exact hV.killingForm_eq_zero_of_add_ne_zero (zero_mem h) s.2 hx hv.2 (by rwa [zero_add])

end IsLoopTorus

end LieAlgebra
