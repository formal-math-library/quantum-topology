/-
Exponential weights on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weight

/-!
# Weights on long necks

Exponents on the halves of a long neck which agree on the neck up to a constant are glued to an
exponent.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isExponent`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {s₁ : L → ℝ} {s₂ : R → ℝ} {r : ℝ} {φ : L → ℝ} {φ' : R → ℝ}

/-- A function which is given on an identified part. -/
private theorem local_eq {j : OpenPartialHomeomorph L M} (hj : T₁.IsIdentification T j)
    (hφ : ContMDiff I₁ 𝓘(ℝ) ∞ φ) {ψ : M → ℝ} {x : L} (hx : x ∈ j.source)
    {c : ℝ} (h : ∀ y ∈ j.source, ψ (j y) = φ y + c) : ContMDiffAt I 𝓘(ℝ) ∞ ψ (j x) ∧
      ∀ i, frameDeriv T.frame i ψ (j x) = frameDeriv T₁.frame i φ x := by
  have h1 : ψ =ᶠ[𝓝 (j x)] fun z => φ (j.symm z) + c := by
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz
    rw [← h _ (j.map_target hz), j.right_inv hz]
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ ψ (j x) := ((hφ.contMDiffAt.comp _
    (hj.contMDiffAt_symm hx)).add contMDiffAt_const).congr_of_eventuallyEq h1
  refine ⟨h2, fun i => ?_⟩
  have h3 : ψ ∘ j =ᶠ[𝓝 x] fun y => φ y + c := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using h y hy
  rw [← hj.frameDeriv_comp hx i (h2.mdifferentiableAt (by simp))]
  have h4 := MetricBundle.deriv_add (F := MetricBundle.trivial T₁ ℝ) (i := i)
    (hφ.mdifferentiableAt (x := x) (by simp)) (mdifferentiableAt_const (c := c))
  simp only [MetricBundle.deriv_trivial, frameDeriv_fun_const, add_zero] at h4
  rw [← h4, frameDeriv, h3.mfderiv_eq]
  rfl

/-- **Exponents on a long neck** from those on the halves. -/
theorem exists_isExponent (X : LongNeck T₁ s₁ T₂ s₂ T r) (hφ : T₁.IsExponent φ)
    (hφ' : T₂.IsExponent φ') {c : ℝ}
    (h : ∀ x ∈ X.left.source, ∀ y ∈ X.right.source, X.left x = X.right y → φ x = φ' y + c) :
    ∃ ψ, T.IsExponent ψ ∧
      (∀ x ∈ X.left.source, ∀ i, frameDeriv T.frame i ψ (X.left x) = frameDeriv T₁.frame i φ x) ∧
      ∀ y ∈ X.right.source, ∀ i,
        frameDeriv T.frame i ψ (X.right y) = frameDeriv T₂.frame i φ' y := by
  classical
  let ψ (z : M) : ℝ := if z ∈ X.left.target then φ (X.left.symm z) else φ' (X.right.symm z) + c
  have h1 (x : L) (hx : x ∈ X.left.source) : ψ (X.left x) = φ x + 0 := by
    rw [add_zero]
    exact (if_pos (X.left.map_source hx)).trans (congrArg φ (X.left.left_inv hx))
  have h2 (y : R) (hy : y ∈ X.right.source) : ψ (X.right y) = φ' y + c := by
    by_cases hz : X.right y ∈ X.left.target
    · exact (if_pos hz).trans (h _ (X.left.map_target hz) y hy (X.left.right_inv hz))
    · exact (if_neg hz).trans (congrArg (φ' · + c) (X.right.left_inv hy))
  have h3 (x : L) (hx : x ∈ X.left.source) :=
    local_eq X.isNeckHalf_left.toIsIdentification hφ.contMDiff hx h1
  have h4 (y : R) (hy : y ∈ X.right.source) :=
    local_eq X.isNeckHalf_right.toIsIdentification hφ'.contMDiff hy h2
  have h5 (z : M) : (∃ x ∈ X.left.source, X.left x = z) ∨ ∃ y ∈ X.right.source, X.right y = z := by
    rcases le_total (X.time z) 0 with hz | hz
    · have h6 : z ∈ X.left.target := by
        rw [X.isNeckHalf_left.target_eq]
        exact hz.trans_lt X.pos
      exact .inl ⟨_, X.left.map_target h6, X.left.right_inv h6⟩
    · have h6 : z ∈ X.right.target := by
        rw [X.isNeckHalf_right.target_eq]
        exact (neg_nonpos.2 hz).trans_lt X.pos
      exact .inr ⟨_, X.right.map_target h6, X.right.right_inv h6⟩
  obtain ⟨C, hC⟩ := hφ.exists_bound
  obtain ⟨C', hC'⟩ := hφ'.exists_bound
  refine ⟨ψ, ⟨fun z => ?_, max C C', fun z i => ?_⟩, fun x hx => (h3 x hx).2,
    fun y hy => (h4 y hy).2⟩
  · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := h5 z
    exacts [(h3 x hx).1, (h4 y hy).1]
  · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := h5 z
    · rw [(h3 x hx).2]
      exact (hC x i).trans (le_max_left C C')
    · rw [(h4 y hy).2]
      exact (hC' y i).trans (le_max_right C C')

end FurtherProofs.InstantonKnot.LongNeck
