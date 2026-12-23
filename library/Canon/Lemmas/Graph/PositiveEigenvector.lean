/-
Symmetric adjacency numbers with a positive eigenvector of eigenvalue below two.
-/
import Canon.Lemmas.Graph.SmallNorm.Main

/-!
# Graphs with a positive eigenvector of eigenvalue below two

Let `G` be symmetric adjacency numbers on a finite type, loops and multiple edges allowed, with
connected support, and let `v` be a positive vector with `G v = d v`.

* `PositiveEigenvector.normLE`: the adjacency numbers obey the `ℓ²` bound `d`.
* `PositiveEigenvector.adj_le_one`, `PositiveEigenvector.support_isTree`: for `d < 2` there are
  no multiple edges and no multiple loops, and the support is a tree.
* `PositiveEigenvector.finite_of_loopless`: for `d < 2` and no loop the graph is one of the
  models of `A_n`, `D_n`, `E₆`, `E₇`, `E₈`.
* `PositiveEigenvector.eigenvalue_eq`: the eigenvalue of a positive eigenvector is unique.
* `PositiveEigenvector.loopless_of_neg_eigenvector`,
  `PositiveEigenvector.neg_eigenvector_ne_zero`,
  `PositiveEigenvector.neg_eigenvector_unique`: a complex eigenvector of eigenvalue `-d` excludes
  loops, vanishes nowhere and is unique up to a scalar.
-/

namespace PositiveEigenvector

open SmallNormGraph

variable {I : Type*} [Fintype I] {G : I → I → ℕ} {v : I → ℝ} {d : ℝ}

/-- Pairing with the eigenvector `v`: the weighted sum of `G x` is `d` times that of `x`. -/
theorem sum_mul_adj (symm : ∀ i j, G i j = G j i)
    (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) (x : I → ℝ) :
    ∑ i, v i * ∑ j, (G i j : ℝ) * x j = d * ∑ i, v i * x i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← hGv j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [symm i j]; ring

/-- Two positive eigenvectors have the same eigenvalue. -/
theorem eigenvalue_eq [Nonempty I] (symm : ∀ i j, G i j = G j i) (hv : ∀ i, 0 < v i)
    (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) {w : I → ℝ} {d' : ℝ} (hw : ∀ i, 0 < w i)
    (hGw : ∀ i, ∑ j, (G i j : ℝ) * w j = d' * w i) : d' = d := by
  have h := sum_mul_adj symm hGv w
  simp_rw [hGw, mul_left_comm _ d', ← Finset.mul_sum] at h
  exact mul_right_cancel₀
    (Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) Finset.univ_nonempty).ne' h

/-- The eigenvalue of a positive eigenvector is not negative. -/
theorem eigenvalue_nonneg [Nonempty I] (hv : ∀ i, 0 < v i)
    (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) : 0 ≤ d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact nonneg_of_mul_nonneg_left
    ((hGv i).symm ▸ Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le) (hv i)

/-- **Schur's test.** With a positive eigenvector of eigenvalue `d` the adjacency numbers obey the
`ℓ²` bound `d`. -/
theorem normLE (symm : ∀ i j, G i j = G j i) (hv : ∀ i, 0 < v i)
    (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) (hd : 0 ≤ d) : NormLE G d := by
  intro s t x
  have hrow : ∀ i, (∑ j ∈ s, (G i j : ℝ) * x j) ^ 2 ≤
      d * v i * ∑ j ∈ s, (G i j : ℝ) * (x j ^ 2 / v j) := fun i => by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun j _ => mul_nonneg (Nat.cast_nonneg (G i j)) (hv j).le)
      (fun j _ => mul_nonneg (Nat.cast_nonneg (G i j)) (div_nonneg (sq_nonneg _) (hv j).le))
      (fun j _ => ?_)).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (hv j).le)))
    · exact le_of_eq (by field_simp [(hv j).ne'])
    · rw [← hGv i]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) (hv j).le
  calc ∑ i ∈ t, (∑ j ∈ s, (G i j : ℝ) * x j) ^ 2
      ≤ ∑ i ∈ t, d * v i * ∑ j ∈ s, (G i j : ℝ) * (x j ^ 2 / v j) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ ≤ ∑ i, d * v i * ∑ j ∈ s, (G i j : ℝ) * (x j ^ 2 / v j) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (mul_nonneg hd (hv i).le)
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (hv j).le))
    _ = ∑ j ∈ s, d * (x j ^ 2 / v j) * ∑ i, (G j i : ℝ) * v i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [symm i j]; ring
    _ = d ^ 2 * ∑ j ∈ s, x j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [hGv j]; field_simp [(hv j).ne']

/-- Below two there is at most one loop at a vertex. -/
theorem loop_le_one (hv : ∀ i, 0 < v i) (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i)
    (hd2 : d < 2) (i : I) : G i i ≤ 1 := by
  by_contra h
  have h1 : (G i i : ℝ) * v i ≤ d * v i := hGv i ▸ Finset.single_le_sum
    (f := fun j => (G i j : ℝ) * v j) (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le)
    (Finset.mem_univ i)
  have h2 : (2 : ℝ) ≤ G i i := by exact_mod_cast not_le.1 h
  nlinarith [hv i]

section

open Classical in
/-- The adjacency numbers with the loops deleted. -/
private noncomputable def offDiag (G : I → I → ℕ) (i j : I) : ℕ := if i = j then 0 else G i j

omit [Fintype I] in
/-- Deleting the loops does not change the support. -/
private theorem offDiag_support : support (offDiag G) = support G := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · simp [support, offDiag, h, Ne.symm h]

omit [Fintype I] in
/-- Deleting the loops keeps the symmetry. -/
private theorem offDiag_comm (symm : ∀ i j, G i j = G j i) (i j : I) :
    offDiag G i j = offDiag G j i := by
  by_cases h : i = j
  · rw [h]
  · simp [offDiag, h, Ne.symm h, symm]

/-- Deleting the loops keeps the `ℓ²` bound. -/
private theorem offDiag_normLE (symm : ∀ i j, G i j = G j i) (hv : ∀ i, 0 < v i)
    (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) (hd : 0 ≤ d) : NormLE (offDiag G) d := by
  intro s t x
  refine le_trans ?_ ((normLE symm hv hGv hd s t fun j => |x j|).trans_eq (by simp))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) 2
  rw [abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (abs_nonneg _)
  unfold offDiag
  split_ifs <;> omega

variable (symm : ∀ i j, G i j = G j i) (conn : (support G).Connected) (hv : ∀ i, 0 < v i)
  (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i) (hd2 : d < 2)
include symm conn hv hGv hd2

/-- Without loops the adjacency numbers are not one of the extended Dynkin diagrams. -/
private theorem not_extended_offDiag (h : Extended (offDiag G)) : False := by
  have := conn.nonempty
  exact h.not_normLE (eigenvalue_nonneg hv hGv) hd2
    (offDiag_normLE symm hv hGv (eigenvalue_nonneg hv hGv))

/-- Below two there are neither multiple edges nor multiple loops. -/
theorem adj_le_one (i j : I) : G i j ≤ 1 := by
  by_cases hij : i = j
  · exact hij ▸ loop_le_one hv hGv hd2 i
  by_contra h
  have := conn.nonempty
  refine not_extended_offDiag symm conn hv hGv hd2 (extended_of_two_le (A := offDiag G) (offDiag_comm symm)
    (fun i => if_pos rfl) ((offDiag_support (G := G)).symm ▸ conn)
    ((offDiag_normLE symm hv hGv (eigenvalue_nonneg hv hGv)).mono (eigenvalue_nonneg hv hGv) hd2.le)
    (v := i) (w := j) ?_)
  simp only [offDiag, if_neg hij]
  omega

/-- Below two the support of the graph is a tree. -/
theorem support_isTree : (support G).IsTree := by
  refine ⟨conn, ?_⟩
  rw [← offDiag_support]
  by_contra h
  have := conn.nonempty
  exact not_extended_offDiag symm conn hv hGv hd2 (extended_of_not_isAcyclic (A := offDiag G) (offDiag_comm symm)
    (fun i => if_pos rfl) ((offDiag_support (G := G)).symm ▸ conn)
    ((offDiag_normLE symm hv hGv (eigenvalue_nonneg hv hGv)).mono (eigenvalue_nonneg hv hGv) hd2.le)
    h)

/-- **Below two, without loops, the graph is a model of `A_n`, `D_n`, `E₆`, `E₇` or `E₈`.** -/
theorem finite_of_loopless (loopless : ∀ i, G i i = 0) : SmallNormGraph.Finite G := by
  have := conn.nonempty
  have hd := eigenvalue_nonneg hv hGv
  have hN := normLE symm hv hGv hd
  rcases finite_or_extended_or_infinite symm loopless conn (hN.mono hd hd2.le) with h | h | h
  · exact h
  · exact absurd hN (h.not_normLE hd hd2)
  · exact absurd hN (h.not_normLE hd hd2)

end

section Complex

variable (symm : ∀ i j, G i j = G j i) (conn : (support G).Connected) (hv : ∀ i, 0 < v i)
  (hGv : ∀ i, ∑ j, (G i j : ℝ) * v j = d * v i)
include symm hv hGv

/-- The absolute values of an eigenvector of eigenvalue `-d` form an eigenvector of eigenvalue
`d`: the equality case of Perron and Frobenius. -/
theorem sum_adj_norm {μ : I → ℂ} (hμ : ∀ i, ∑ j, (G i j : ℂ) * μ j = -(d : ℂ) * μ i) (i : I) :
    ∑ j, (G i j : ℝ) * ‖μ j‖ = d * ‖μ i‖ := by
  have : Nonempty I := ⟨i⟩
  have hle : ∀ i, d * ‖μ i‖ ≤ ∑ j, (G i j : ℝ) * ‖μ j‖ := fun i => by
    have h : ‖-(d : ℂ) * μ i‖ = d * ‖μ i‖ := by
      simp [abs_of_nonneg (eigenvalue_nonneg hv hGv)]
    rw [← h, ← hμ i]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by simp)
  have h1 : ∑ i, v i * (d * ‖μ i‖) = ∑ i, v i * ∑ j, (G i j : ℝ) * ‖μ j‖ := by
    rw [sum_mul_adj symm hGv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ =>
    mul_le_mul_of_nonneg_left (hle i) (hv i).le).1 h1 i (Finset.mem_univ i)
  exact (mul_left_cancel₀ (hv i).ne' h2).symm

include conn

/-- A non-zero eigenvector of eigenvalue `-d` vanishes nowhere. -/
theorem neg_eigenvector_ne_zero {μ : I → ℂ}
    (hμ : ∀ i, ∑ j, (G i j : ℂ) * μ j = -(d : ℂ) * μ i) (hne : μ ≠ 0) (i : I) : μ i ≠ 0 := by
  intro hi
  refine hne (funext fun j => ?_)
  obtain ⟨p⟩ := conn.preconnected i j
  clear hne
  induction p with
  | nil => exact hi
  | @cons a b c hab q ih =>
    refine ih (norm_eq_zero.1 ?_)
    have h := sum_adj_norm symm hv hGv hμ a
    rw [hi, norm_zero, mul_zero] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).1 h b (Finset.mem_univ b)
    refine (mul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 ?_)
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h'' | h''
    · exact h''
    · rwa [symm]

/-- **An eigenvector of eigenvalue `-d` excludes loops.** -/
theorem loopless_of_neg_eigenvector {μ : I → ℂ}
    (hμ : ∀ i, ∑ j, (G i j : ℂ) * μ j = -(d : ℂ) * μ i) (hne : μ ≠ 0) (i : I) : G i i = 0 := by
  have hi : 0 < ‖μ i‖ := norm_pos_iff.2 (neg_eigenvector_ne_zero symm conn hv hGv hμ hne i)
  have hle : ∀ j, -((G i j : ℝ) * (‖μ i‖ * ‖μ j‖)) ≤
      (starRingEnd ℂ (μ i) * ((G i j : ℂ) * μ j)).re := fun j => by
    have := neg_abs_le (starRingEnd ℂ (μ i) * ((G i j : ℂ) * μ j)).re
    have h2 := Complex.abs_re_le_norm (starRingEnd ℂ (μ i) * ((G i j : ℂ) * μ j))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast] at h2
    linarith [show ‖μ i‖ * ((G i j : ℝ) * ‖μ j‖) = (G i j : ℝ) * (‖μ i‖ * ‖μ j‖) by ring]
  have hsum : ∑ j, -((G i j : ℝ) * (‖μ i‖ * ‖μ j‖)) =
      ∑ j, (starRingEnd ℂ (μ i) * ((G i j : ℂ) * μ j)).re := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hμ i, mul_left_comm, Complex.conj_mul']
    have h := sum_adj_norm symm hv hGv hμ i
    have : ∑ j, -((G i j : ℝ) * (‖μ i‖ * ‖μ j‖)) = -(‖μ i‖ * ∑ j, (G i j : ℝ) * ‖μ j‖) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, h, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have h := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum i (Finset.mem_univ i)
  rw [mul_left_comm (starRingEnd ℂ (μ i)), Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have h' : (G i i : ℝ) * ‖μ i‖ ^ 2 = 0 := by nlinarith
  exact_mod_cast (mul_eq_zero.1 h').resolve_right (pow_ne_zero 2 hi.ne')

/-- **An eigenvector of eigenvalue `-d` is unique up to a scalar.** -/
theorem neg_eigenvector_unique {μ μ' : I → ℂ}
    (hμ : ∀ i, ∑ j, (G i j : ℂ) * μ j = -(d : ℂ) * μ i) (hne : μ ≠ 0)
    (hμ' : ∀ i, ∑ j, (G i j : ℂ) * μ' j = -(d : ℂ) * μ' i) : ∃ c : ℂ, μ' = c • μ := by
  obtain ⟨i⟩ := conn.nonempty
  refine ⟨μ' i / μ i, sub_eq_zero.1 ?_⟩
  by_contra h
  refine neg_eigenvector_ne_zero symm conn hv hGv (fun k => ?_) h i ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hμ' k]
    simp_rw [mul_left_comm _ (μ' i / μ i), ← Finset.mul_sum, hμ k]
  · simp [neg_eigenvector_ne_zero symm conn hv hGv hμ hne i]

end Complex

end PositiveEigenvector
