/-
Functions on manifolds which consist of two others whose ends are joined.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined

/-!
# Functions on joined manifolds

Let a manifold consist of two others whose ends are joined in necks.  Functions on the two parts
which are constant on the ends make up a function on the whole.

## Main results

* `FurtherProofs.InstantonKnot.IsJoined.exists_extension`: the function.
* `FurtherProofs.InstantonKnot.IsJoined.contMDiff_of_comp`: it is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.IsJoined

variable {E H E₁ H₁ E₂ H₂ E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*} {Φ : K → T₁.End J} {Φ' : K → T₂.End J}
  {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M} {a' : R → M} {c : ∀ k, ℝ × (Φ k).Slice → M}
  (h : IsJoined I Φ Φ' g a a' c)
include h

/-- Functions which are constant on the ends make up a function which is constant on the necks. -/
theorem exists_extension {Z : Type*} {φ : L → Z} {φ' : R → Z} {z : K → Z}
    (hφ : ∀ k, ∀ p ∈ (Φ k).map.source, φ ((Φ k).map p) = z k)
    (hφ' : ∀ k, ∀ p ∈ (Φ' k).map.source, φ' ((Φ' k).map p) = z k) :
    ∃ ψ : M → Z, (∀ x, ψ (a x) = φ x) ∧ (∀ x, ψ (a' x) = φ' x) ∧
      ∀ k, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, ψ (c k (t, y)) = z k := by
  have key (x : M) : ∃ w : Z, (∀ y, a y = x → w = φ y) ∧ (∀ y, a' y = x → w = φ' y) ∧
      ∀ k y, c k (0, y) = x → w = z k := by
    have h1 (k y) : c k (0, y) ∈ (range a ∪ range a')ᶜ :=
      h.compl_eq.ge (mem_iUnion.2 ⟨k, y, rfl⟩)
    by_cases hx : x ∈ range a ∪ range a'
    · rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨φ y, fun y' hy => congrArg φ (h.injective_left hy).symm,
          fun y' hy => (disjoint_left.1 h.disjoint ⟨y, rfl⟩ ⟨y', hy⟩).elim,
          fun k y' hy => (h1 k y' (.inl ⟨y, hy.symm⟩)).elim⟩
      · exact ⟨φ' y, fun y' hy => (disjoint_left.1 h.disjoint ⟨y', hy⟩ ⟨y, rfl⟩).elim,
          fun y' hy => congrArg φ' (h.injective_right hy).symm,
          fun k y' hy => (h1 k y' (.inr ⟨y, hy.symm⟩)).elim⟩
    · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx)
      exact ⟨z k, fun y' hy => (hx (.inl ⟨y', hy⟩)).elim, fun y' hy => (hx (.inr ⟨y', hy⟩)).elim,
        fun k' y' hy => congrArg (fun p : Σ k, (Φ k).Slice => z p.1)
          (h.injective_neck (a₁ := ⟨k, y⟩) (a₂ := ⟨k', y'⟩) hy.symm)⟩
  choose ψ h1 h2 h3 using key
  refine ⟨ψ, fun x => h1 _ x rfl, fun x => h2 _ x rfl, fun k t ht y => ?_⟩
  have hσ := (Φ k).sign_mul_self
  have h4 : |(Φ k).sign * t| < 1 := by
    rw [abs_mul, (Φ k).abs_sign, one_mul]
    exact abs_lt.2 ht
  have h5 {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 0 < 1 / u - 1 := by
    rw [sub_pos, lt_div_iff₀ hu, one_mul]
    exact hu1
  rcases lt_trichotomy ((Φ k).sign * t) 0 with h6 | h6 | h6
  · have h7 := h.neck_left k (-((Φ k).sign * t)) y (neg_pos.2 h6) (neg_lt.2 (abs_lt.1 h4).1)
    rw [neg_mul_neg, ← mul_assoc, hσ, one_mul] at h7
    rw [h7, h1 _ _ rfl, hφ k _ (((Φ k).mem_source_map _).2 ?_)]
    rw [← mul_assoc, hσ, one_mul]
    exact h5 (neg_pos.2 h6) (neg_lt.2 (abs_lt.1 h4).1)
  · obtain rfl : t = 0 := by rw [← one_mul t, ← hσ, mul_assoc, h6, mul_zero]
    exact h3 _ k y rfl
  · have h7 := h.neck_right k ((Φ k).sign * t) y h6 (abs_lt.1 h4).2
    rw [← mul_assoc, hσ, one_mul] at h7
    rw [h7, h2 _ _ rfl, hφ' k _ (((Φ' k).mem_source_map _).2 ?_)]
    rw [h.sign_eq, ← mul_assoc, neg_mul_neg, hσ, one_mul]
    exact h5 h6 (abs_lt.1 h4).2

/-- A function is smooth if it is so on the two parts and constant on the necks. -/
theorem contMDiff_of_comp {E₀ H₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H₀ Z] {ψ : M → Z} (hψ : ContMDiff I₁ I₀ ∞ fun x => ψ (a x))
    (hψ' : ContMDiff I₂ I₀ ∞ fun x => ψ (a' x)) {z : K → Z}
    (hz : ∀ k, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, ψ (c k (t, y)) = z k) : ContMDiff I I₀ ∞ ψ := by
  intro x
  by_cases hx : x ∈ range a ∪ range a'
  · rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (h.isLocalDiffeomorph_left y).contMDiffAt_comp_iff.1 (hψ y)
    · exact (h.isLocalDiffeomorph_right y).contMDiffAt_comp_iff.1 (hψ' y)
  · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 (h.compl_eq.le hx)
    refine (h.isLocalDiffeomorphAt_neck k y).contMDiffAt_comp_iff.1
      ((contMDiffAt_const (c := z k)).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_fst.preimage_mem_nhds (x := ((0 : ℝ), y))
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)] with p hp using hz k p.1 hp p.2

end FurtherProofs.InstantonKnot.IsJoined
