/-
Stable maps whose branch points avoid a point, or are bounded.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPointLimit
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Stable maps with branch points in a region

The stable maps that are unramified over a given point are an open subset of the space of stable
maps.  On a compact set of maps that are unramified over `∞` the branch points are bounded.

## Main results

* `GromovWitten.FixedMaps.StableMap.Moduli.isOpen_setOf_notMem_branchPoints`
* `GromovWitten.FixedMaps.StableMap.Moduli.exists_infty_notMem_branchPoints`
* `GromovWitten.FixedMaps.StableMap.Moduli.exists_norm_le_of_isCompact`
-/

open Filter Function OnePoint Polynomial Set Topology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroFormAction

/-- A finite point belongs to the divisor when the polynomial is zero there. -/
theorem coe_mem_iff_eval {B : Multiset (OnePoint ℂ)} {z : ℂ} :
    (z : OnePoint ℂ) ∈ B ↔ (rootPolynomial B).eval z = 0 := by
  rw [rootPolynomial, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
    Multiset.mem_map]
  refine ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
  rintro ⟨b, hb, h⟩
  induction b using OnePoint.rec with
  | infty => simp at h
  | coe w => rwa [sub_eq_zero.1 (by simpa using h : z - w = 0)]

/-- The point `∞` belongs to the divisor when the polynomial has smaller degree. -/
theorem infty_mem_iff_coeff {B : Multiset (OnePoint ℂ)} :
    ∞ ∈ B ↔ (rootPolynomial B).coeff (Multiset.card B) = 0 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    have h := natDegree_rootPolynomial_le B
    induction b using OnePoint.rec with
    | infty =>
      simp only [Multiset.mem_cons, true_or, true_iff, rootPolynomial_cons, rootFactor_infty,
        one_mul, Multiset.card_cons]
      exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h)
    | coe w =>
      rw [Multiset.mem_cons, or_iff_right (OnePoint.infty_ne_coe w), ih, rootPolynomial_cons,
        rootFactor_coe, Multiset.card_cons, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), mul_zero, sub_zero]

namespace FormSpace

variable {r : ℕ}

/-- A property of polynomials that does not change with a factor is one of their zeros. -/
theorem mk_mem_image_iff {S : Set (NonzeroForm r)} {a : NonzeroForm r}
    (hS : ∀ s : ℂˣ, ∀ b ∈ S, ((1, s) : (Unit → ℂˣ) × ℂˣ) • b ∈ S) : mk a ∈ mk '' S ↔ a ∈ S := by
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨b, hb, h⟩
  obtain ⟨s, rfl⟩ := mk_eq_mk_iff.1 h.symm
  exact hS s b hb

end FormSpace

namespace FixedMaps.StableMap.Moduli

variable {g d r : ℕ}

/-- A condition on the branch points that is open in the coefficients of the polynomial. -/
theorem isOpen_of_coeffs (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {S : Set (NonzeroForm r)}
    (hSo : IsOpen S) (hS : ∀ s : ℂˣ, ∀ b ∈ S, ((1, s) : (Unit → ℂˣ) × ℂˣ) • b ∈ S)
    {T : Set (Moduli g 0 d)} (hT : ∀ m (h : Multiset.card m.branchPoints = r),
      m ∈ T ↔ FormSpace.coeffs ⟨m.branchPoints, h⟩ ∈ S) : IsOpen T := by
  have h := (FormSpace.isOpenQuotientMap_mk.isOpenMap S hSo).preimage (continuous_branchForm hd hr)
  convert h using 1
  ext m
  exact (hT m (by have := m.card_branchPoints hd; omega)).trans (FormSpace.mk_mem_image_iff hS).symm

/-- **The maps that are unramified over a point** are an open set. -/
theorem isOpen_setOf_notMem_branchPoints (hd : 0 < d) (q : OnePoint ℂ) :
    IsOpen {m : Moduli g 0 d | q ∉ m.branchPoints} := by
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  have hc (j : Fin (2 * g + 2 * d - 2 + 1)) : Continuous fun a : NonzeroForm _ => a.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  induction q using OnePoint.rec with
  | infty =>
    refine isOpen_of_coeffs hd hr (S := {a | a.1 (Fin.last _) ≠ 0})
      (isOpen_ne_fun (hc _) continuous_const) (fun s b hb => ?_) fun m hm => not_congr ?_
    · simpa [NonzeroForm.smul_val, Units.smul_def] using hb
    · rw [infty_mem_iff_coeff, hm]
      rfl
  | coe z =>
    refine isOpen_of_coeffs hd hr (S := {a | ∑ j, a.1 j * z ^ (j : ℕ) ≠ 0})
      (isOpen_ne_fun (continuous_finsetSum _ fun j _ => (hc j).mul_const _) continuous_const)
      (fun s b hb => ?_) fun m hm => not_congr ?_
    · simpa [NonzeroForm.smul_val, Units.smul_def, mul_assoc, ← Finset.mul_sum] using hb
    · rw [coe_mem_iff_eval, eval_eq_sum_range' (Nat.lt_succ_of_le
        ((natDegree_rootPolynomial_le _).trans_eq hm)), Finset.sum_range]
      rfl

/-- Every stable map is unramified over `∞` after a Möbius transformation. -/
theorem exists_infty_notMem_branchPoints (hd : 0 < d) (m : Moduli g 0 d) :
    ∃ A : GL (Fin 2) ℂ, ∞ ∉ (A • m).branchPoints := by
  obtain ⟨f, rfl⟩ : ∃ f : StableMap g 0 d, f.toModuli = m := Quotient.exists_rep m
  obtain ⟨q, C, hq, hC⟩ := exists_injective_isFibreCurve hd f
  obtain ⟨A, hA, -⟩ := exists_gl_smul_eq hq
  refine ⟨A, fun h => hC.notMem_branchPoints hq 0 ?_⟩
  rw [branchPoints_gl_smul, Multiset.mem_map] at h
  obtain ⟨b, hb, hAb⟩ := h
  exact smul_left_cancel A (hAb.trans hA.symm) ▸ hb

/-- **The branch points of a compact set of maps** are bounded, if `∞` is none of them. -/
theorem exists_norm_le_of_isCompact (hd : 0 < d) {K : Set (Moduli g 0 d)} (hK : IsCompact K)
    (h : ∀ m ∈ K, ∞ ∉ m.branchPoints) :
    ∃ R : ℝ, ∀ m ∈ K, ∀ b ∈ m.branchPoints, ∃ w : ℂ, b = w ∧ ‖w‖ ≤ R := by
  obtain ⟨r, hr⟩ : ∃ r, r + 2 = 2 * g + 2 * d := ⟨2 * g + 2 * d - 2, by omega⟩
  have hcard (m : Moduli g 0 d) : Multiset.card m.branchPoints = r := by
    have := m.card_branchPoints hd
    omega
  have hc (j : Fin (r + 1)) : Continuous fun a : NonzeroForm r => a.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  set P : Moduli g 0 d → ℂ[X] := fun m => rootPolynomial m.branchPoints
  have h1 (m) (hm : m ∈ K) : (P m).natDegree = r := by
    have h0 := infty_mem_iff_coeff.not.1 (h m hm)
    rw [hcard] at h0
    exact ((natDegree_rootPolynomial_le _).trans_eq (hcard m)).antisymm (le_natDegree_of_ne_zero h0)
  have h2 (m) (hm : m ∈ K) : (P m).coeff r = 1 := by
    conv_lhs => rw [← h1 m hm]
    exact monic_rootPolynomial _
  set U : ℕ → Set (Moduli g 0 d) := fun n =>
    {m | ∀ j : Fin (r + 1), ‖(P m).coeff j‖ < n * ‖(P m).coeff r‖}
  have hU (n) : IsOpen (U n) := by
    refine isOpen_of_coeffs hd hr (S := {a | ∀ j, ‖a.1 j‖ < n * ‖a.1 (Fin.last _)‖}) ?_
      (fun s b hb j => ?_) fun m hm => Iff.rfl
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (hc j).norm (continuous_const.mul (hc _).norm)
    · have := mul_lt_mul_of_pos_left (hb j) (norm_pos_iff.2 s.ne_zero)
      simpa [NonzeroForm.smul_val, Units.smul_def, mul_left_comm] using this
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hU (fun m hm => mem_iUnion.2 (by
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ j : Fin (r + 1), ‖(P m).coeff j‖)
      refine ⟨n, fun j => ?_⟩
      rw [h2 m hm, norm_one, mul_one]
      exact (Finset.single_le_sum (f := fun j : Fin (r + 1) => ‖(P m).coeff j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans_lt hn))
    (directed_of_isDirected_le fun n n' hnn m hm j => (hm j).trans_le (by gcongr))
  refine ⟨n + 1, fun m hm b hb => ?_⟩
  induction b using OnePoint.rec with
  | infty => exact absurd hb (h m hm)
  | coe w =>
    refine ⟨w, rfl, ?_⟩
    have h3 := IsRoot.norm_lt_cauchyBound (monic_rootPolynomial m.branchPoints).ne_zero
      (coe_mem_iff_eval.1 hb)
    have h4 : (P m).cauchyBound ≤ n + 1 := by
      rw [cauchyBound, (monic_rootPolynomial m.branchPoints).leadingCoeff, nnnorm_one, div_one]
      gcongr
      refine Finset.sup_le fun j hj => ?_
      have h5 := hn hm ⟨j, (Finset.mem_range.1 hj).trans (h1 m hm ▸ Nat.lt_succ_self _)⟩
      rw [h2 m hm, norm_one, mul_one] at h5
      exact_mod_cast h5.le
    exact_mod_cast (h3.trans_le h4).le

end FixedMaps.StableMap.Moduli

end GromovWitten
