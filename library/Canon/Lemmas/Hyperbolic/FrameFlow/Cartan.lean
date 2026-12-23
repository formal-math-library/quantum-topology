import Canon.Lemmas.Hyperbolic.FrameFlow.Elements
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The Cartan decomposition of `SL(2, ℂ)`

Every element is `k₁ (flow t) k₂` with `k₁`, `k₂` in the compact subgroup `SU(2)` and `t ≥ 0`, and
`t` is determined by the sum of the squared moduli of the entries, which is `2 cosh t`. So every
element differs from a flow element by factors in one compact set.
-/

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace Hyperbolic.FrameFlow

/-- The unitary elements of `SL(2, ℂ)`, that is `SU(2)`. -/
def unitaryPart : Set G :=
  {g | (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1}

/-- The sum of the squared moduli of the entries. -/
def entrySq (g : G) : ℝ :=
  normSq (g.1 0 0) + normSq (g.1 0 1) + normSq (g.1 1 0) + normSq (g.1 1 1)

/-- The element of `SU(2)` with first column `(a, b)`. -/
def unitaryOf (a b : ℂ) (h : normSq a + normSq b = 1) : G :=
  ⟨!![a, -conj b; b, conj a], by
    rw [det_fin_two_of, mul_conj, neg_mul, ← normSq_eq_conj_mul_self, sub_neg_eq_add]
    exact_mod_cast h⟩

/-- The matrix of `unitaryOf`. -/
lemma coe_unitaryOf (a b : ℂ) (h : normSq a + normSq b = 1) :
    (unitaryOf a b h).1 = !![a, -conj b; b, conj a] := rfl

/-- An element with first column `(a, b)` constructed by `unitaryOf` is unitary. -/
lemma unitaryOf_mem (a b : ℂ) (h : normSq a + normSq b = 1) :
    unitaryOf a b h ∈ unitaryPart := by
  have h1 : conj a * a + conj b * b = 1 := by
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self]
    exact_mod_cast h
  show _ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_unitaryOf, mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h1 | ring

/-- `SU(2)` is closed under products. -/
lemma mul_mem_unitaryPart {g k : G} (hg : g ∈ unitaryPart) (hk : k ∈ unitaryPart) :
    g * k ∈ unitaryPart := by
  show _ = _
  rw [SpecialLinearGroup.coe_mul, conjTranspose_mul, mul_assoc,
    ← mul_assoc (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, hg, one_mul, hk]

/-- `SU(2)` is closed under inverses. -/
lemma inv_mem_unitaryPart {g : G} (hg : g ∈ unitaryPart) : g⁻¹ ∈ unitaryPart := by
  have h : (g⁻¹ : G).1 = (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
    (left_inv_eq_right_inv hg (by rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl)).symm
  show _ = _
  rw [h, conjTranspose_conjTranspose, mul_eq_one_comm]
  exact hg

/-- `SU(2)` is compact. -/
lemma isCompact_unitaryPart : IsCompact unitaryPart := by
  refine (SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isInducing.isCompact_iff.2 ?_
  have hbox : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, A i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ((SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro _ ⟨g, hg, rfl⟩ i j
  have hcol : conj (g.1 0 j) * g.1 0 j + conj (g.1 1 j) * g.1 1 j = 1 := by
    have := congrFun (congrFun hg j) j
    simpa [mul_apply, Fin.sum_univ_two] using this
  rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self] at hcol
  norm_cast at hcol
  rw [mem_closedBall_zero_iff, norm_def]
  refine Real.sqrt_le_one.2 ?_
  fin_cases i <;> simp <;> nlinarith [normSq_nonneg (g.1 0 j), normSq_nonneg (g.1 1 j)]

/-- Some element of `SU(2)` makes the two columns of a given matrix orthogonal. -/
lemma exists_orthogonal_columns (g : G) : ∃ u ∈ unitaryPart,
    conj ((g * u).1 0 0) * (g * u).1 0 1 + conj ((g * u).1 1 0) * (g * u).1 1 1 = 0 := by
  set p : ℂ := conj (g.1 0 0) * g.1 0 0 + conj (g.1 1 0) * g.1 1 0
  set q : ℂ := conj (g.1 0 0) * g.1 0 1 + conj (g.1 1 0) * g.1 1 1
  set r : ℂ := conj (g.1 0 1) * g.1 0 1 + conj (g.1 1 1) * g.1 1 1
  suffices ∃ a b : ℂ, normSq a + normSq b = 1 ∧
      conj q * a ^ 2 + (r - p) * a * b - q * b ^ 2 = 0 by
    obtain ⟨a, b, hab, heq⟩ := this
    refine ⟨_, unitaryOf_mem a b hab, ?_⟩
    have heq' := congrArg conj heq
    simp only [p, q, r, map_add, map_sub, map_mul, map_pow, Complex.conj_conj, map_zero] at heq'
    simp only [SpecialLinearGroup.coe_mul, coe_unitaryOf, mul_apply, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_add, map_mul]
    linear_combination heq'
  rcases eq_or_ne (conj q) 0 with hq | hq
  · exact ⟨1, 0, by simp, by simp [hq]⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((r - p) ^ 2 + 4 * conj q * q) two_pos
    set z : ℂ := (-(r - p) + s) / (2 * conj q) with hz
    have hz0 : conj q * z ^ 2 + (r - p) * z - q = 0 := by
      rw [hz]
      field_simp
      linear_combination hs
    set c : ℝ := (√(normSq z + 1))⁻¹ with hc
    refine ⟨c * z, c, ?_, ?_⟩
    · have hpos : 0 < normSq z + 1 := add_pos_of_nonneg_of_pos (normSq_nonneg _) one_pos
      rw [normSq_mul, normSq_ofReal]
      have hsq : c * c * (normSq z + 1) = 1 := by
        rw [hc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      linarith
    · linear_combination (c : ℂ) ^ 2 * hz0

/-- Orthogonal columns have squared lengths with product one. -/
lemma colSq_mul_colSq (B : G)
    (h : conj (B.1 0 0) * B.1 0 1 + conj (B.1 1 0) * B.1 1 1 = 0) :
    (normSq (B.1 0 0) + normSq (B.1 1 0)) * (normSq (B.1 0 1) + normSq (B.1 1 1)) = 1 := by
  have hdet := B.2
  rw [det_fin_two] at hdet
  have h' := congrArg conj h
  have hdet' := congrArg conj hdet
  simp only [map_add, map_sub, map_mul, map_one, map_zero, Complex.conj_conj] at h' hdet'
  rw [← ofReal_inj]
  push_cast
  simp only [normSq_eq_conj_mul_self]
  linear_combination
    (conj (B.1 0 0) * conj (B.1 1 1) - conj (B.1 0 1) * conj (B.1 1 0)) * hdet + hdet' +
      (B.1 0 0 * conj (B.1 0 1) + B.1 1 0 * conj (B.1 1 1)) * h

/-- Scaling orthogonal columns to length one gives a unitary element. -/
lemma mul_flow_neg_log_mem (B : G)
    (h : conj (B.1 0 0) * B.1 0 1 + conj (B.1 1 0) * B.1 1 1 = 0)
    (hS : 0 < normSq (B.1 0 0) + normSq (B.1 1 0)) :
    B * flow (-Real.log (normSq (B.1 0 0) + normSq (B.1 1 0))) ∈ unitaryPart := by
  set S := normSq (B.1 0 0) + normSq (B.1 1 0) with hSdef
  have hT := colSq_mul_colSq B h
  set c : ℝ := Real.exp (-Real.log S / 2) with hc
  have hcc : c * c = S⁻¹ := by
    rw [hc, ← Real.exp_add, add_halves, Real.exp_neg, Real.exp_log hS]
  have hc0 : c ≠ 0 := (Real.exp_pos _).ne'
  have hflow : (flow (-Real.log S)).1 = !![(c : ℂ), 0; 0, ((c⁻¹ : ℝ) : ℂ)] := by
    rw [coe_flow, hc, ← Real.exp_neg]
    push_cast
    ring_nf
  have hd0 : conj (B.1 0 0) * B.1 0 0 + conj (B.1 1 0) * B.1 1 0 = (S : ℂ) := by
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, hSdef]; push_cast; ring
  have hd1 : conj (B.1 0 1) * B.1 0 1 + conj (B.1 1 1) * B.1 1 1 = ((S⁻¹ : ℝ) : ℂ) := by
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, ← eq_inv_of_mul_eq_one_right hT]
    push_cast; ring
  have h' := congrArg conj h
  simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h'
  have e0 : (c : ℂ) * c * S = 1 := by
    exact_mod_cast show c * c * S = 1 by rw [hcc, inv_mul_cancel₀ hS.ne']
  have e1 : ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * ((S⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast show c⁻¹ * c⁻¹ * S⁻¹ = 1 by
      rw [← mul_inv, hcc, inv_inv, mul_inv_cancel₀ hS.ne']
  show _ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, hflow, conjTranspose_apply, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, mul_zero, add_zero, zero_add, star_mul', RCLike.star_def,
      conj_ofReal, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true]
  · linear_combination (c : ℂ) * c * hd0 + e0
  · linear_combination (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) * h
  · linear_combination (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) * h'
  · linear_combination ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * hd1 + e1

/-- The sum of the squared moduli of the entries is invariant under right translation by
`SU(2)`. -/
lemma entrySq_mul_unitary (g : G) {u : G} (hu : u ∈ unitaryPart) :
    entrySq (g * u) = entrySq g := by
  have h : (u : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    mul_eq_one_comm.1 hu
  have htr : ∀ x : G, (entrySq x : ℂ) =
      ((x : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace := fun x => by
    simp only [entrySq, trace_fin_two, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      RCLike.star_def, mul_conj]
    push_cast
    ring
  rw [← ofReal_inj, htr, htr, SpecialLinearGroup.coe_mul, conjTranspose_mul, mul_assoc,
    ← mul_assoc (u : Matrix (Fin 2) (Fin 2) ℂ), h, one_mul]

/-- **Cartan decomposition**: `g = k₁ (flow t) k₂` with `k₁`, `k₂` in `SU(2)`, `t ≥ 0` and
`entrySq g = 2 cosh t`. -/
theorem exists_unitary_flow_unitary (g : G) :
    ∃ k₁ ∈ unitaryPart, ∃ t : ℝ, 0 ≤ t ∧ ∃ k₂ ∈ unitaryPart,
      g = k₁ * flow t * k₂ ∧ entrySq g = 2 * Real.cosh t := by
  suffices key : ∀ u ∈ unitaryPart, ∀ B : G, B = g * u →
      conj (B.1 0 0) * B.1 0 1 + conj (B.1 1 0) * B.1 1 1 = 0 →
      1 ≤ normSq (B.1 0 0) + normSq (B.1 1 0) →
      ∃ k₁ ∈ unitaryPart, ∃ t : ℝ, 0 ≤ t ∧ ∃ k₂ ∈ unitaryPart,
        g = k₁ * flow t * k₂ ∧ entrySq g = 2 * Real.cosh t by
    obtain ⟨u, hu, h⟩ := exists_orthogonal_columns g
    rcases le_total 1 (normSq ((g * u).1 0 0) + normSq ((g * u).1 1 0)) with h1 | h1
    · exact key u hu _ rfl h h1
    · have hJ : unitaryOf 0 1 (by simp) ∈ unitaryPart := unitaryOf_mem _ _ _
      refine key _ (mul_mem_unitaryPart hu hJ) _ rfl ?_ ?_
      · rw [← mul_assoc]
        simp only [SpecialLinearGroup.coe_mul (g * u), coe_unitaryOf, mul_apply, Fin.sum_univ_two,
          of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_zero,
          map_one, mul_zero, zero_add, mul_one]
        have h' := congrArg conj h
        simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h'
        linear_combination -h'
      · rw [← mul_assoc]
        simp only [SpecialLinearGroup.coe_mul (g * u), coe_unitaryOf, mul_apply, Fin.sum_univ_two,
          of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_zero,
          map_one, mul_zero, zero_add, mul_one]
        have hprod := colSq_mul_colSq (g * u) h
        nlinarith [normSq_nonneg ((g * u).1 0 1), normSq_nonneg ((g * u).1 1 1)]
  intro u hu B hB horth h1
  set S : ℝ := normSq (B.1 0 0) + normSq (B.1 1 0) with hS
  have hS0 : 0 < S := one_pos.trans_le h1
  set k : G := B * flow (-Real.log S) with hk
  have hprod := colSq_mul_colSq B horth
  refine ⟨k, ?_, Real.log S, Real.log_nonneg h1, u⁻¹, inv_mem_unitaryPart hu, ?_, ?_⟩
  · exact mul_flow_neg_log_mem B horth hS0
  · rw [hk, mul_assoc B, ← flow_add, neg_add_cancel, flow_zero, mul_one, hB, mul_inv_cancel_right]
  · have hg : g = B * u⁻¹ := by rw [hB, mul_inv_cancel_right]
    rw [hg, entrySq_mul_unitary B (inv_mem_unitaryPart hu), Real.cosh_eq, Real.exp_log hS0,
      Real.exp_neg, Real.exp_log hS0, ← eq_inv_of_mul_eq_one_right hprod]
    simp only [entrySq, hS]
    ring

end Hyperbolic.FrameFlow
