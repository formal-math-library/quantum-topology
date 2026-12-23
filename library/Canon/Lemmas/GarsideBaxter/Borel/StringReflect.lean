/-
Reflection symmetry of weight strings with locally nilpotent operators.
-/
import Canon.Lemmas.QuantumAffine.WeightStrings
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight strings of locally nilpotent operators

A weight string need not live in a finite-dimensional space: if the vectors along the line through
a weight are killed by powers of both operators and the two weight spaces exchanged by the
reflection are finite-dimensional, these have the same dimension.

## Main statements

* `GarsideBaxter.WeightString.finrank_reflect_of_isNilpotentOn`.
-/

open Module QuantumGroup QuantumAffine

namespace GarsideBaxter

namespace WeightString

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup P] {v : Kˣ}
  {W : P → Submodule K V} {α : P} {ev : P →+ ℤ} {E F : End K V}
  (S : QuantumAffine.WeightString v W α ev E F)
include S

/-- A vector killed by the first operator and by a power of the second has as pairing the length
of its string. -/
theorem exists_ev_eq_of_raise_eq_zero (hv : ¬ IsOfFinOrder v) {μ : P} {x : V} (hx : x ∈ W μ)
    (hx0 : x ≠ 0) (hE : E x = 0) (hF : ∃ n, (F ^ n) x = 0) :
    ∃ n : ℕ, ev μ = n ∧ (F ^ n) x ≠ 0 := by
  obtain ⟨p, hp, hp1⟩ := exists_pow_succ_eq_zero (G := F) hx0 hF
  refine ⟨p, ?_, hp⟩
  have h := S.symm.raise_pow_lower (sub_inv_ne_zero_of_not_isOfFinOrder hv) p hx
  rw [hE, map_zero, hp1, map_zero, sub_zero, eq_comm, smul_eq_zero] at h
  rcases mul_eq_zero.1 (h.resolve_right hp) with h | h
  · exact absurd h (qInt_ne_zero hv (by omega))
  · by_contra hne
    exact qInt_ne_zero hv (by simp; omega) h

/-- A power of the second operator is injective on a weight space of nonnegative pairing. -/
theorem eq_zero_of_lower_pow_eq_zero (hv : ¬ IsOfFinOrder v) :
    ∀ (p : ℕ) {μ : P} {x : V} {n : ℕ}, x ∈ W μ →
      (∀ (k : ℕ), ∀ y ∈ W (μ + k • α), ∃ m, (F ^ m) y = 0) →
      (E ^ p) x = 0 → ev μ = n → (F ^ n) x = 0 → x = 0 := by
  intro p
  induction p with
  | zero => exact fun _ _ h _ _ => h
  | succ p ih =>
    intro μ x n hx hnil hp hn hF
    by_contra hx0
    by_cases hE : E x = 0
    · obtain ⟨m, hm, hm1⟩ :=
        exists_ev_eq_of_raise_eq_zero S hv hx hx0 hE ⟨n, hF⟩
      obtain rfl : m = n := by omega
      exact hm1 hF
    refine hE (ih (n := n + 2) (S.raise_mem μ x hx)
      (fun k y hy => hnil (k + 1) y (by rwa [succ_nsmul', ← add_assoc])) ?_ ?_ ?_)
    · rw [← End.mul_apply, ← pow_succ, hp]
    · rw [map_add, S.ev_root, hn]; push_cast; ring
    · have h1 : (F ^ (n + 1)) x = 0 := by rw [pow_succ', End.mul_apply, hF, map_zero]
      have h2 : (F ^ (n + 1 + 1)) x = 0 := by rw [pow_succ', End.mul_apply, h1, map_zero]
      have h := S.symm.raise_pow_lower (sub_inv_ne_zero_of_not_isOfFinOrder hv) (n + 1) hx
      rwa [h1, smul_zero, h2, map_zero, sub_zero] at h

/-- The dimension does not grow along the reflection of a weight of nonnegative pairing. -/
theorem finrank_reflect_le_of_isNilpotentOn (hv : ¬ IsOfFinOrder v) {μ : P} (hμ : 0 ≤ ev μ)
    [Module.Finite K (W (μ - ev μ • α))]
    (hE : ∀ x ∈ W μ, ∃ m, (E ^ m) x = 0)
    (hF : ∀ (k : ℕ), ∀ y ∈ W (μ + k • α), ∃ m, (F ^ m) y = 0) :
    finrank K (W μ) ≤ finrank K (W (μ - ev μ • α)) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hμ
  have hmem : ∀ x : W μ, (F ^ n) (x : V) ∈ W (μ - ev μ • α) := fun x => by
    simpa [hn, ← sub_eq_add_neg] using S.symm.raise_pow_mem n x.2
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((F ^ n).comp (W μ).subtype).codRestrict _ hmem) ((injective_iff_map_eq_zero _).2 ?_)
  intro x hx
  obtain ⟨p, hp⟩ := hE x x.2
  exact Subtype.ext (eq_zero_of_lower_pow_eq_zero S hv p x.2 hF hp hn (congrArg Subtype.val hx :))

/-- **Reflection symmetry.** If both operators are locally nilpotent along the line through a
weight, the weight spaces at the weight and at its reflection have the same dimension. -/
theorem finrank_reflect_of_isNilpotentOn (hv : ¬ IsOfFinOrder v) (μ : P)
    (hfin : ∀ n : ℤ, Module.Finite K (W (μ + n • α)))
    (hnil : ∀ (n : ℤ), ∀ y ∈ W (μ + n • α), (∃ m, (E ^ m) y = 0) ∧ ∃ m, (F ^ m) y = 0) :
    finrank K (W (μ - ev μ • α)) = finrank K (W μ) := by
  set μ' := μ - ev μ • α with hμ'
  have hμ'n : ∀ n : ℤ, μ' + n • α = μ + (n - ev μ) • α := fun n => by
    rw [hμ', sub_smul]; abel
  have hev : ev μ' = -ev μ := by rw [hμ', map_sub, map_zsmul, S.ev_root, smul_eq_mul]; ring
  have hback : μ' - ev μ' • α = μ := by rw [hev, hμ', neg_smul]; abel
  have hfin' : ∀ (n : ℤ) (ν : P), ν = μ + n • α → Module.Finite K (W ν) :=
    fun n _ h => h ▸ hfin n
  have : Module.Finite K (W μ) := hfin' 0 μ (by rw [zero_smul, add_zero])
  have : Module.Finite K (W μ') := hfin' _ μ' (by rw [hμ', sub_eq_add_neg, ← neg_smul])
  have hsymm : ∀ ν : P, ν - (-ev) ν • -α = ν - ev ν • α := fun ν => by
    rw [AddMonoidHom.neg_apply, smul_neg, neg_smul, neg_neg]
  have hdown : ∀ (ν : P) (k : ℕ), ν + k • -α = ν + (-(k : ℤ)) • α := fun ν k => by
    rw [smul_neg, neg_smul, natCast_zsmul]
  rcases le_total 0 (ev μ) with h | h
  · refine le_antisymm ?_ (finrank_reflect_le_of_isNilpotentOn S hv h
      (fun x hx => (hnil 0 x (by simpa only [zero_zsmul, add_zero] using hx)).1) fun k y hy => ?_)
    · have e : μ' - (-ev) μ' • -α = μ := by rw [hsymm, hback]
      have : Module.Finite K (W (μ' - (-ev) μ' • -α)) := by rw [e]; infer_instance
      have hle := finrank_reflect_le_of_isNilpotentOn S.symm hv (μ := μ')
        (by rw [AddMonoidHom.neg_apply, hev]; omega)
        (fun x hx => (hnil (-ev μ) x (by rwa [neg_smul, ← sub_eq_add_neg])).2)
        fun k y hy => (hnil (-(k : ℤ) - ev μ) y (by rwa [← hμ'n, ← hdown])).1
      rwa [e] at hle
    · exact (hnil k y (by rwa [natCast_zsmul])).2
  · have : Module.Finite K (W (μ' - ev μ' • α)) := by rw [hback]; infer_instance
    refine le_antisymm ?_ ?_
    · have hle := finrank_reflect_le_of_isNilpotentOn S hv (μ := μ') (by omega)
        (fun x hx => (hnil (-ev μ) x (by rwa [neg_smul, ← sub_eq_add_neg])).1)
        fun k y hy => (hnil ((k : ℤ) - ev μ) y (by rwa [← hμ'n, natCast_zsmul])).2
      rwa [hback] at hle
    · have : Module.Finite K (W (μ - (-ev) μ • -α)) := by rw [hsymm]; infer_instance
      have hle := finrank_reflect_le_of_isNilpotentOn S.symm hv (μ := μ)
        (by rw [AddMonoidHom.neg_apply]; omega)
        (fun x hx => (hnil 0 x (by simpa only [zero_zsmul, add_zero] using hx)).2)
        fun k y hy => (hnil (-(k : ℤ)) y (by rwa [← hdown])).1
      rwa [hsymm] at hle

end WeightString

end GarsideBaxter
