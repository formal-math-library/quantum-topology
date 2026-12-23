import Canon.Lemmas.Knot.Reparam

/-!
# Equivalent links and diffeomorphisms of the circles

An oriented link is a parametrized link up to orientation-preserving diffeomorphisms of the
parametrizing circles, an unoriented link one up to all diffeomorphisms of these circles.  The two
relations `Knot.Link.Equivalent` and `Knot.Link.UnorientedEquivalent` only mention relabellings and
reversals of the components; here we show that they are isotopy of oriented and of unoriented links
in this sense.
-/

open scoped Manifold ContDiff Real

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Two parametrized links are equivalent exactly when orientation-preserving diffeomorphisms of the
parametrizing circles, which may permute the circles, turn the first into a link isotopic to the
second.  The diffeomorphisms are given by their lifts `φ i : ℝ → ℝ`. -/
theorem equivalent_iff_exists_diffeomorph (L L' : Link I M n) :
    L.Equivalent L' ↔ ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ) (K : Link I M n),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ ∀ t, 0 < deriv (φ i) t ∧ φ i (t + 2 * π) = φ i t + 2 * π) ∧
        (∀ i t, K i t = L (σ i) (φ i t)) ∧ K.IsotopicB L' := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, fun _ t => t, L.reindex σ, fun _ => ⟨contDiff_id, fun t => ⟨by simp, rfl⟩⟩,
      fun _ _ => rfl, h⟩
  · rintro ⟨σ, φ, K, hφ, hK, h⟩
    exact ⟨σ, (isotopic_of_reparam φ (fun i => (hφ i).1) (fun i t => ((hφ i).2 t).1)
      (fun i t => ((hφ i).2 t).2) hK).trans h⟩

/-- Two parametrized links are equivalent as unoriented links exactly when diffeomorphisms of the
parametrizing circles, which may permute the circles and reverse some of them, turn the first into a
link isotopic to the second.  The diffeomorphisms are given by their lifts `φ i : ℝ → ℝ`. -/
theorem unorientedEquivalent_iff_exists_diffeomorph (L L' : Link I M n) :
    L.UnorientedEquivalent L' ↔ ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ) (K : Link I M n),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧
        ((∀ t, 0 < deriv (φ i) t ∧ φ i (t + 2 * π) = φ i t + 2 * π) ∨
          ∀ t, deriv (φ i) t < 0 ∧ φ i (t + 2 * π) = φ i t - 2 * π)) ∧
        (∀ i t, K i t = L (σ i) (φ i t)) ∧ K.IsotopicB L' := by
  classical
  constructor
  · rintro ⟨σ, ε, h⟩
    refine ⟨σ, fun i => flip (ε i), (L.reindex σ).reorient ε, fun i => ?_, fun _ _ => rfl, h⟩
    beta_reduce
    cases ε i
    · exact ⟨contDiff_id, .inl fun t => ⟨one_pos.trans_eq (deriv_id t).symm, rfl⟩⟩
    · exact ⟨contDiff_neg, .inr fun t => ⟨(deriv_neg t).trans_lt neg_one_lt_zero, neg_add' _ _⟩⟩
  · rintro ⟨σ, φ, K, hφ, hK, h⟩
    choose hc hφ using hφ
    have hε : ∀ i, ∃ b : Bool, ∀ t, 0 < deriv (fun t => flip b (φ i t)) t ∧
        flip b (φ i (t + 2 * π)) = flip b (φ i t) + 2 * π := by
      intro i
      rcases hφ i with hi | hi
      · exact ⟨false, hi⟩
      · refine ⟨true, fun t => ⟨?_, ?_⟩⟩
        · show 0 < deriv (fun t => -φ i t) t
          rw [deriv.fun_neg]
          linarith [(hi t).1]
        · show -φ i (t + 2 * π) = -φ i t + 2 * π
          rw [(hi t).2]
          ring
    choose ε hε using hε
    refine ⟨σ, ε, (isotopic_of_reparam (fun i t => flip (ε i) (φ i t)) (fun i => ?_)
      (fun i t => (hε i t).1) (fun i t => (hε i t).2) fun i t => ?_).trans h⟩
    · cases ε i
      exacts [hc i, (hc i).neg]
    · exact (hK i t).trans (congrArg (L (σ i)) (flip_flip (ε i) _).symm)

end Knot.Link
