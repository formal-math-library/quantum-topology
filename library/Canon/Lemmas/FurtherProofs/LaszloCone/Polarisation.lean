/-
The positive part of a symmetric operator on a Hermitian space.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The positive part of a symmetric operator

## Main definition

* `LaszloCone.positivePart`: the vectors orthogonal to the eigenvectors whose eigenvalues are not
  positive.

## Main results

* `LaszloCone.inner_pos`: the operator is positive on its positive part.
* `LaszloCone.exists_add_conj`: when an antilinear involution changes the sign of an injective
  operator, the space is the sum of the positive part and its conjugate.
* `LaszloCone.finrank_le_of_positive`: the positive part is large enough.
-/

open Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LaszloCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E}

variable (T) in
/-- The vectors orthogonal to the eigenvectors whose eigenvalues are not positive. -/
def positivePart : Submodule ℂ E where
  carrier := {v | ∀ (μ : ℝ) (e : E), μ ≤ 0 → T e = (μ : ℂ) • e → ⟪e, v⟫_ℂ = 0}
  add_mem' hu hv μ e hμ he := by rw [inner_add_right, hu μ e hμ he, hv μ e hμ he, add_zero]
  zero_mem' _ _ _ _ := inner_zero_right _
  smul_mem' c v hv μ e hμ he := by rw [inner_smul_right, hv μ e hμ he, mul_zero]

/-- An eigenvector with a positive eigenvalue lies in the positive part. -/
theorem mem_positivePart_of_eigenvector (hT : T.IsSymmetric) {μ : ℝ} (hμ : 0 < μ) {e : E}
    (he : T e = (μ : ℂ) • e) : e ∈ positivePart T := fun ν f hν hf => by
  have h := hT f e
  rw [he, hf, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul,
    ← Complex.ofReal_sub] at h
  exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (by linarith))

/-- Operators whose adjoints commute with the given one preserve the positive part. -/
theorem map_mem_positivePart {L L' : E →ₗ[ℂ] E} (hL : ∀ x y, ⟪L' x, y⟫_ℂ = ⟪x, L y⟫_ℂ)
    (hLT : ∀ x, T (L' x) = L' (T x)) {v : E} (hv : v ∈ positivePart T) : L v ∈ positivePart T :=
  fun μ e hμ he => by
    rw [← hL]
    exact hv μ _ hμ (by rw [hLT, he, map_smul])

variable [FiniteDimensional ℂ E]

/-- The form of a symmetric operator in a basis of eigenvectors. -/
theorem re_inner_eq_sum (hT : T.IsSymmetric) (v : E) :
    (⟪T v, v⟫_ℂ).re = ∑ i, hT.eigenvalues rfl i * ‖⟪hT.eigenvectorBasis rfl i, v⟫_ℂ‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT, hT.apply_eigenvectorBasis, inner_smul_right, mul_assoc, ← inner_conj_symm v,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_mul _ _ ▸ Complex.ofReal_re _)

/-- **The operator is positive on its positive part.** -/
theorem inner_pos (hT : T.IsSymmetric) {v : E} (hv : v ∈ positivePart T) (h0 : v ≠ 0) :
    0 < (⟪T v, v⟫_ℂ).re := by
  have h1 : ∀ i, hT.eigenvalues rfl i ≤ 0 → ⟪hT.eigenvectorBasis rfl i, v⟫_ℂ = 0 := fun i hi =>
    hv _ _ hi (hT.apply_eigenvectorBasis rfl i)
  rw [re_inner_eq_sum hT]
  have h2 : ∀ i, 0 ≤ hT.eigenvalues rfl i * ‖⟪hT.eigenvectorBasis rfl i, v⟫_ℂ‖ ^ 2 := fun i => by
    rcases le_total (hT.eigenvalues rfl i) 0 with hi | hi
    · rw [h1 i hi, norm_zero]
      simp
    · positivity
  refine (Finset.sum_nonneg fun i _ => h2 i).lt_of_ne fun h => h0 ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 h.symm
  rw [← (hT.eigenvectorBasis rfl).sum_repr' v]
  refine Finset.sum_eq_zero fun i hi => smul_eq_zero_of_left ?_ _
  rcases le_or_gt (hT.eigenvalues rfl i) 0 with hi' | hi'
  · exact h1 i hi'
  · simpa [hi'.ne'] using h3 i hi

/-- On the vectors orthogonal to the positive part the operator is not positive. -/
theorem inner_nonpos (hT : T.IsSymmetric) {u : E} (hu : ∀ v ∈ positivePart T, ⟪v, u⟫_ℂ = 0) :
    (⟪T u, u⟫_ℂ).re ≤ 0 := by
  rw [re_inner_eq_sum hT]
  refine Finset.sum_nonpos fun i _ => ?_
  rcases le_or_gt (hT.eigenvalues rfl i) 0 with hi | hi
  · exact mul_nonpos_of_nonpos_of_nonneg hi (by positivity)
  · rw [hu _ (mem_positivePart_of_eigenvector hT hi (hT.apply_eigenvectorBasis rfl i)), norm_zero]
    simp

/-- **The positive part is large enough**: for a symmetric projection `L` that commutes with the
operator, its image in the range of `L` is at least as large as every positive subspace. -/
theorem finrank_le_of_positive (hT : T.IsSymmetric) {L : E →ₗ[ℂ] E} (hL : L.IsSymmetric)
    (hLT : ∀ x, T (L x) = L (T x)) {U : Submodule ℂ E} (hUL : ∀ u ∈ U, L u = u)
    (hU : ∀ u ∈ U, u ≠ 0 → 0 < (⟪T u, u⟫_ℂ).re) :
    finrank ℂ U ≤ finrank ℂ ((positivePart T).map L) := by
  let f : U →ₗ[ℂ] (positivePart T).map L :=
    (L.restrict (p := positivePart T) (q := (positivePart T).map L)
      fun v hv => Submodule.mem_map_of_mem hv) ∘ₗ
        (positivePart T).orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f)
    ((injective_iff_map_eq_zero f).2 fun u hu => ?_)
  by_contra h0
  have h1 : L ((positivePart T).orthogonalProjectionOnto u.1) = 0 := congrArg Subtype.val hu
  refine (hU u.1 u.2 fun h => h0 (Subtype.ext h)).not_ge (inner_nonpos hT fun v hv => ?_)
  have hLv := map_mem_positivePart (L := L) (L' := L) hL hLT hv
  have h2 := (positivePart T).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨L v, hLv⟩ u.1
  rw [← hUL u.1 u.2, ← hL, ← h2, Submodule.coe_inner, hL, h1, inner_zero_right]

section Conjugation

variable {c : E → E} (hc : ∀ x y, c (x + y) = c x + c y) (hcc : ∀ x, c (c x) = x)
  (hi : ∀ x y, ⟪c x, c y⟫_ℂ = ⟪y, x⟫_ℂ) (hs : ∀ (μ : ℂ) x, c (μ • x) = conj μ • c x)
  (hcT : ∀ x, T (c x) = -c (T x))

include hcc hi hs hcT in
/-- The positive part is orthogonal to its conjugate. -/
theorem inner_conj_eq_zero (hT : T.IsSymmetric) {u v : E} (hu : u ∈ positivePart T)
    (hv : v ∈ positivePart T) : ⟪c u, v⟫_ℂ = 0 := by
  rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : T (hT.eigenvectorBasis rfl i) =
      ((hT.eigenvalues rfl i : ℝ) : ℂ) • hT.eigenvectorBasis rfl i :=
    hT.apply_eigenvectorBasis rfl i
  rcases le_or_gt (hT.eigenvalues rfl i) 0 with h | h
  · rw [hv _ _ h he, mul_zero]
  · rw [← hcc (hT.eigenvectorBasis rfl i), hi, hu (-hT.eigenvalues rfl i) _ (by linarith), zero_mul]
    rw [hcT, he, hs, Complex.conj_ofReal, Complex.ofReal_neg, neg_smul]

include hc hcc hi hs hcT in
/-- **The space is the sum of the positive part and its conjugate**: a vector fixed by the
conjugation is the sum of a vector of the positive part and its conjugate. -/
theorem exists_add_conj (hT : T.IsSymmetric) (hinj : ∀ x, T x = 0 → x = 0) {w : E} (hw : c w = w) :
    ∃ v ∈ positivePart T, w = v + c v := by
  have hc0 : c 0 = 0 := by simpa using hs 0 0
  have h1 : ∃ v ∈ positivePart T, ∃ v' ∈ positivePart T, w = v + c v' := by
    rw [← (hT.eigenvectorBasis rfl).sum_repr' w]
    refine Finset.sum_induction _
      (fun w => ∃ v ∈ positivePart T, ∃ v' ∈ positivePart T, w = v + c v') ?_
      ⟨0, zero_mem _, 0, zero_mem _, by rw [hc0, add_zero]⟩ fun i _ => ?_
    · rintro _ _ ⟨v, hv, v', hv', rfl⟩ ⟨u, hu, u', hu', rfl⟩
      exact ⟨v + u, add_mem hv hu, v' + u', add_mem hv' hu', by rw [hc, add_add_add_comm]⟩
    · generalize ⟪hT.eigenvectorBasis rfl i, w⟫_ℂ = μ
      have he : T (hT.eigenvectorBasis rfl i) =
          ((hT.eigenvalues rfl i : ℝ) : ℂ) • hT.eigenvectorBasis rfl i :=
        hT.apply_eigenvectorBasis rfl i
      rcases lt_trichotomy (hT.eigenvalues rfl i) 0 with h | h | h
      · refine ⟨0, zero_mem _, c (μ • hT.eigenvectorBasis rfl i), ?_, by rw [hcc, zero_add]⟩
        rw [hs]
        refine Submodule.smul_mem _ _ (mem_positivePart_of_eigenvector hT (neg_pos.2 h) ?_)
        rw [hcT, he, hs, Complex.conj_ofReal, Complex.ofReal_neg, neg_smul]
      · rw [h, Complex.ofReal_zero, zero_smul] at he
        rw [hinj _ he, smul_zero]
        exact ⟨0, zero_mem _, 0, zero_mem _, by rw [hc0, add_zero]⟩
      · exact ⟨_, Submodule.smul_mem _ _ (mem_positivePart_of_eigenvector hT h he), 0, zero_mem _,
          by rw [hc0, add_zero]⟩
  obtain ⟨v, hv, v', hv', rfl⟩ := h1
  rw [hc, hcc] at hw
  have h2 : v - v' = c (v - v') := by
    have h3 := hc (v - v') v'
    rw [sub_add_cancel] at h3
    rw [h3] at hw
    rw [eq_comm, eq_sub_iff_add_eq]
    exact add_right_cancel (b := c v') (by rw [← hw]; abel)
  have h3 := inner_conj_eq_zero hcc hi hs hcT hT (sub_mem hv hv') (sub_mem hv hv')
  rw [← h2, inner_self_eq_zero, sub_eq_zero] at h3
  exact ⟨v, hv, by rw [h3]⟩

end Conjugation

end LaszloCone

end
