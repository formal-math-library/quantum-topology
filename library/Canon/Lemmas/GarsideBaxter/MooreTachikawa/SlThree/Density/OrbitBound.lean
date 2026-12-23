/-
Parameters of a traceless 3 × 3 matrix over a field extension.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AlgebraicRank
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CyclicFrame
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Parameters of a traceless matrix

Let `ν` be a traceless `3 × 3` matrix over an extension `L` of an infinite field `k`.  If no
vector over `k` is cyclic for `ν` then `ν` differs from a scalar by a matrix of rank at most one,
so five parameters give it.  If `v` is cyclic, then `ν` is rational in `ν v`, `ν² v`, `tr ν²` and
`det ν`: six parameters beyond these two invariants, and seven in all when the discriminant
`(tr ν²)³/2 - 27 (det ν)²` vanishes.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_five_params_of_forall`: no cyclic vector.
* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_six_params_of_cyclic`: a cyclic vector.
* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_six_params`: every traceless matrix.
* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_seven_params`: zero discriminant.
-/

open Matrix Set AlgebraicIndependent

namespace GarsideBaxter.MooreTachikawa.SlThree.Density

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A scalar plus rank one with trace zero has trace `6 c²` of its square. -/
theorem trace_sq_of_eq_add_vecMulVec {M : Matrix (Fin 3) (Fin 3) R} {c : R} {p q : Fin 3 → R}
    (hM : M = c • 1 + vecMulVec p q) (hpq : q ⬝ᵥ p = -(3 * c)) :
    (M * M).trace = 6 * c ^ 2 := by
  simp only [hM, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.smul_apply, one_apply, vecMulVec_apply, smul_eq_mul]
  simp [dotProduct, Fin.sum_univ_three] at hpq ⊢
  linear_combination (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 - c) * hpq

section Field

variable {L : Type*} [Field L] [CharZero L]

/-- A traceless matrix with first column `(0, 1, 0)` and no cyclic vector. -/
private theorem exists_eq_add_vecMulVec_of_column {M : Matrix (Fin 3) (Fin 3) L}
    (htr : M.trace = 0) (h₀ : M 0 0 = 0) (h₁ : M 1 0 = 1) (h₂ : M 2 0 = 0)
    (h : ∀ v, (cyclicFrame M v).det = 0) :
    ∃ (c : L) (p q : Fin 3 → L), M = c • 1 + vecMulVec p q := by
  have htr' : M 2 2 = -M 1 1 := by
    rw [trace_fin_three, h₀] at htr; linear_combination htr
  have hv := fun x y z ↦ h ![x, y, z]
  simp only [cyclicFrame, det_fin_three, transpose_apply, Matrix.of_apply, cons_val_zero,
    cons_val_one, Matrix.cons_val, mulVec, dotProduct, Fin.sum_univ_three, h₀, h₁, h₂, htr'] at hv
  have h21 : M 2 1 = 0 := by
    have := hv 1 0 0; ring_nf at this ⊢; exact this
  simp only [h21] at hv
  have hb : M 0 1 = 2 * M 1 1 ^ 2 := by
    refine mul_left_cancel₀ (two_ne_zero (α := L)) ?_
    linear_combination -(hv 1 0 1) - hv (-1) 0 1 + 2 * hv 0 0 1
  simp only [hb] at hv
  have hα : M 0 2 = M 1 1 * M 1 2 := by
    refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    linear_combination hv 0 0 1 - M 1 2 / 2 * (hv 1 0 1 - hv (-1) 0 1)
  refine ⟨-M 1 1, ![M 1 1, 1, 0], ![1, 2 * M 1 1, M 1 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [one_apply, h₀, h₁, h₂, h21, hb, hα, htr'] <;> ring

/-- **A traceless matrix without cyclic vector differs from a scalar by rank one at most.** -/
theorem exists_eq_add_vecMulVec {ν : Matrix (Fin 3) (Fin 3) L} (htr : ν.trace = 0)
    (h : ∀ v, (cyclicFrame ν v).det = 0) :
    ∃ (c : L) (p q : Fin 3 → L), ν = c • 1 + vecMulVec p q := by
  by_cases hd : ∀ i j, i ≠ j → ν i j = 0
  · have h01 := hd 0 1 (by decide)
    have h02 := hd 0 2 (by decide)
    have h10 := hd 1 0 (by decide)
    have h12 := hd 1 2 (by decide)
    have h20 := hd 2 0 (by decide)
    have h21 := hd 2 1 (by decide)
    have hv := h ![1, 1, 1]
    simp [cyclicFrame, det_fin_three, mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h10, h12,
      h20, h21, -mulVec_mulVec] at hv
    have : (ν 1 1 - ν 0 0) * (ν 2 2 - ν 0 0) * (ν 2 2 - ν 1 1) = 0 := by linear_combination hv
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with (e | e) | e
    · refine ⟨ν 0 0, ![0, 0, ν 2 2 - ν 0 0], ![0, 0, 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [one_apply, *]
    · refine ⟨ν 0 0, ![0, ν 1 1 - ν 0 0, 0], ![0, 1, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [one_apply, *]
    · refine ⟨ν 1 1, ![ν 0 0 - ν 1 1, 0, 0], ![1, 0, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [one_apply, *]
  push Not at hd
  obtain ⟨i, j, hij, hνij⟩ := hd
  let P : Matrix (Fin 3) (Fin 3) L :=
    (Matrix.of ![Pi.single j 1, fun r ↦ ν r j, Pi.single (-(i + j)) 1])ᵀ
  have hP : IsUnit P.det := by
    refine isUnit_iff_ne_zero.2 ?_
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simpa +decide [P, det_fin_three, Pi.single_apply] using hνij
  have hcol : ∀ r, (P⁻¹ * ν * P) r 0 = (1 : Matrix (Fin 3) (Fin 3) L) r 1 := fun r ↦ by
    rw [← nonsing_inv_mul P hP, Matrix.mul_assoc]
    simp only [mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp [P, Pi.single_apply]
  obtain ⟨c, p, q, hM⟩ := exists_eq_add_vecMulVec_of_column (M := P⁻¹ * ν * P)
    (by rw [trace_mul_cycle, mul_nonsing_inv P hP, Matrix.one_mul, htr])
    (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl) fun v ↦ by
      refine (mul_eq_zero.1 ?_).resolve_left hP.ne_zero
      rw [← det_mul, mul_cyclicFrame (ν := ν), h]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.one_mul]
  refine ⟨c, P *ᵥ p, q ᵥ* P⁻¹, ?_⟩
  calc ν = P * (P⁻¹ * ν * P) * P⁻¹ := by
        simp only [← Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.one_mul]
        rw [Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.mul_one]
    _ = _ := by
        rw [hM, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv P hP]

end Field

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero L]

omit [Field L] [CharZero L] in
/-- A range over three indices has at most three elements. -/
private theorem encard_range_le (f : Fin 3 → L) : (range f).encard ≤ 3 := by
  rw [← image_univ]
  exact (encard_image_le f univ).trans (by simp)

/-- **No cyclic vector over `k`: five parameters.** -/
theorem exists_five_params_of_forall [Infinite k] {ν : Matrix (Fin 3) (Fin 3) L}
    (htr : ν.trace = 0)
    (h : ∀ v : Fin 3 → k, (cyclicFrame ν (algebraMap k L ∘ v)).det = 0) :
    ∃ s : Set L, s.encard ≤ 5 ∧ ∀ i j, ν i j ∈ algebraicSpan k s := by
  have hall : ∀ v : Fin 3 → L, (cyclicFrame ν v).det = 0 := by
    let F : MvPolynomial (Fin 3) L := (cyclicFrame (ν.map MvPolynomial.C) MvPolynomial.X).det
    have hF : ∀ v : Fin 3 → L, MvPolynomial.eval v F = (cyclicFrame ν v).det := fun v ↦ by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, cyclicFrame_map, Matrix.map_map]
      congr
      · ext a b; simp
      · ext a; simp
    have : F = 0 := MvPolynomial.funext_set (fun _ : Fin 3 ↦ range (algebraMap k L))
      (fun _ ↦ infinite_range_of_injective (algebraMap k L).injective) fun x hx ↦ by
        choose w hw using fun a ↦ hx a (mem_univ a)
        rw [map_zero, hF, ← funext hw]
        exact h w
    intro v
    rw [← hF, this, map_zero]
  obtain ⟨c, p, q, rfl⟩ := exists_eq_add_vecMulVec htr hall
  rcases eq_or_ne (vecMulVec p q) 0 with h0 | h0
  · have hc : c = 0 := by simpa [h0] using htr
    exact ⟨∅, by simp, fun a b ↦ by simp [h0, hc]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, p i * q j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (Matrix.ext fun a b ↦ hne a b)
  have hu : (range (fun a ↦ p a * q j) ∪ (fun b ↦ p i * q b) '' {b | b ≠ j}).encard ≤ 5 := by
    refine (encard_union_le _ _).trans
      (le_trans (add_le_add (encard_range_le _) (encard_image_le _ _)) ?_)
    rw [show ({b | b ≠ j} : Set (Fin 3)) = ↑(Finset.univ.erase j) by ext; simp,
      encard_coe_eq_coe_finsetCard]
    norm_num
  refine ⟨_, hu, ?_⟩
  set E := algebraicSpan k (range (fun a ↦ p a * q j) ∪ (fun b ↦ p i * q b) '' {b | b ≠ j})
  have hcol : ∀ a, p a * q j ∈ E := fun a ↦
    subset_algebraicSpan _ (Or.inl (mem_range_self a))
  have hrow : ∀ b, p i * q b ∈ E := fun b ↦ by
    rcases eq_or_ne b j with rfl | hb
    · exact hcol i
    · exact subset_algebraicSpan _ (Or.inr ⟨b, hb, rfl⟩)
  have hE : ∀ a b, p a * q b ∈ E := fun a b ↦ by
    have : p a * q b = (p a * q j) * (p i * q b) / (p i * q j) := by rw [eq_div_iff hij]; ring
    exact this ▸ div_mem (mul_mem (hcol a) (hrow b)) (hcol i)
  have hc : c = -(∑ a, p a * q a) / 3 := by
    simp [dotProduct, Fin.sum_univ_three] at htr ⊢
    linear_combination htr / 3
  have hcE : c ∈ E :=
      hc ▸ div_mem (neg_mem (sum_mem fun a _ ↦ hE a a)) (by exact_mod_cast natCast_mem E 3)
  intro a b
  rcases eq_or_ne a b with rfl | hab
  · simpa [vecMulVec_apply] using add_mem hcE (hE a a)
  · simpa [vecMulVec_apply, one_apply_ne hab] using hE a b

omit [Algebra k L] in
/-- The Cayley–Hamilton relation of a traceless matrix. -/
private theorem pow_three_eq {ν : Matrix (Fin 3) (Fin 3) L} (htr : ν.trace = 0) :
    ν * ν * ν = ((ν * ν).trace / 2) • ν + ν.det • 1 := by
  have h22 : ν 2 2 = -ν 0 0 - ν 1 1 := by
    rw [trace_fin_three] at htr; linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, trace_fin_three, det_fin_three, Fin.sum_univ_three, one_apply, h22] <;> ring

/-- **A cyclic vector over `k`: six parameters beyond the invariants.** -/
theorem exists_six_params_of_cyclic {ν : Matrix (Fin 3) (Fin 3) L} (htr : ν.trace = 0)
    {v : Fin 3 → k} (hv : (cyclicFrame ν (algebraMap k L ∘ v)).det ≠ 0) :
    ∃ s : Set L, s.encard ≤ 6 ∧
      ∀ i j, ν i j ∈ algebraicSpan k ({(ν * ν).trace, ν.det} ∪ s) := by
  set w : Fin 3 → L := algebraMap k L ∘ v
  refine ⟨range (ν *ᵥ w) ∪ range (ν *ᵥ (ν *ᵥ w)), (encard_union_le _ _).trans
    ((add_le_add (encard_range_le _) (encard_range_le _)).trans (by norm_num)), ?_⟩
  set E := algebraicSpan k
    ({(ν * ν).trace, ν.det} ∪ (range (ν *ᵥ w) ∪ range (ν *ᵥ (ν *ᵥ w))))
  have ht : (ν * ν).trace / 2 ∈ E :=
    div_mem (subset_algebraicSpan _ (Or.inl (mem_insert _ _))) (by exact_mod_cast natCast_mem E 2)
  have hd : ν.det ∈ E := subset_algebraicSpan _ (Or.inl (Or.inr rfl))
  set F := cyclicFrame ν w
  set C : Matrix (Fin 3) (Fin 3) L := !![0, 0, ν.det; 1, 0, (ν * ν).trace / 2; 0, 1, 0]
  have hF : ∀ a b, F a b ∈ E := fun a b ↦ by
    fin_cases b
    · simp [F, cyclicFrame, w]
    · have : (ν *ᵥ w) a ∈ E := subset_algebraicSpan _ (Or.inr (Or.inl (mem_range_self a)))
      simpa [F, cyclicFrame] using this
    · have : (ν *ᵥ (ν *ᵥ w)) a ∈ E :=
        subset_algebraicSpan _ (Or.inr (Or.inr (mem_range_self a)))
      simpa [F, cyclicFrame, -mulVec_mulVec] using this
  have hC : ∀ a b, C a b ∈ E := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [C, zero_mem, one_mem, ht, hd]
  have hFC : ν * F = F * C := by
    have h3 := congrArg (· *ᵥ w) (pow_three_eq htr)
    simp only [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h3
    ext a b
    have hmul : (ν * F) a b = (ν *ᵥ fun r ↦ F r b) a := rfl
    rw [hmul, mul_apply, Fin.sum_univ_three]
    fin_cases b
    · simp [F, C, cyclicFrame, -mulVec_mulVec]
    · simp [F, C, cyclicFrame, -mulVec_mulVec]
    · simpa [F, C, cyclicFrame, -mulVec_mulVec, add_comm, mul_comm] using congrFun h3 a
  let F' : Matrix (Fin 3) (Fin 3) E := Matrix.of fun a b ↦ ⟨F a b, hF a b⟩
  let C' : Matrix (Fin 3) (Fin 3) E := Matrix.of fun a b ↦ ⟨C a b, hC a b⟩
  have hF' : E.val.toRingHom.mapMatrix F' = F := rfl
  have hC' : E.val.toRingHom.mapMatrix C' = C := rfl
  have hsmul : F.det • ν = E.val.toRingHom.mapMatrix (F' * C' * F'.adjugate) := by
    rw [map_mul, map_mul, RingHom.map_adjugate, hF', hC', ← hFC, Matrix.mul_assoc,
      mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hdet : F.det ∈ E := by
    rw [← hF', ← RingHom.map_det]
    exact (F'.det).2
  intro a b
  have hab : ν a b = E.val.toRingHom.mapMatrix (F' * C' * F'.adjugate) a b / F.det := by
    rw [← hsmul, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hv]
  rw [hab]
  exact div_mem ((F' * C' * F'.adjugate) a b).2 hdet

/-- **Six parameters beyond the invariants**, for every traceless matrix. -/
theorem exists_six_params [Infinite k] {ν : Matrix (Fin 3) (Fin 3) L} (htr : ν.trace = 0) :
    ∃ s : Set L, s.encard ≤ 6 ∧
      ∀ i j, ν i j ∈ algebraicSpan k ({(ν * ν).trace, ν.det} ∪ s) := by
  by_cases h : ∀ v : Fin 3 → k, (cyclicFrame ν (algebraMap k L ∘ v)).det = 0
  · obtain ⟨s, hs, hν⟩ := exists_five_params_of_forall htr h
    exact ⟨s, hs.trans (by norm_num), fun i j ↦ algebraicSpan_mono subset_union_right (hν i j)⟩
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact exists_six_params_of_cyclic htr hv

/-- **Zero discriminant: seven parameters.** -/
theorem exists_seven_params [Infinite k] {ν : Matrix (Fin 3) (Fin 3) L} (htr : ν.trace = 0)
    (hdisc : (ν * ν).trace ^ 3 = 54 * ν.det ^ 2) :
    ∃ s : Set L, s.encard ≤ 7 ∧ ∀ i j, ν i j ∈ algebraicSpan k s := by
  obtain ⟨s, hs, hν⟩ := exists_six_params (k := k) htr
  refine ⟨insert ν.det s, (encard_insert_le _ _).trans
    ((add_le_add hs le_rfl).trans (by norm_num)), fun i j ↦ algebraicSpan_le ?_ (hν i j)⟩
  refine union_subset (insert_subset ?_ ?_) ((subset_insert _ _).trans (subset_algebraicSpan _))
  · refine mem_algebraicSpan_of_pow_mem three_ne_zero ?_
    rw [hdisc]
    exact mul_mem (by exact_mod_cast natCast_mem (algebraicSpan k (insert ν.det s)) 54)
      (pow_mem (subset_algebraicSpan _ (mem_insert _ _)) 2)
  · exact singleton_subset_iff.2 (subset_algebraicSpan _ (mem_insert _ _))

end GarsideBaxter.MooreTachikawa.SlThree.Density
