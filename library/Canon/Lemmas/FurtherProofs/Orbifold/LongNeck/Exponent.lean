/-
Exponential weights on manifolds with long necks, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Weights on long necks over orbifolds

Exponents on the halves of a long neck which agree on the neck up to a constant are glued to an
exponent.

## Main result

* `FurtherProofs.Orbifold.LongNeck.exists_isExponent`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R]
  [I₂.Boundaryless] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {s₁ : L → ℝ} {s₂ : R → ℝ} {r : ℝ} {φ : L → ℝ} {φ' : R → ℝ}

/-- A function which is given on an identified part. -/
private theorem local_eq {j : OpenPartialHomeomorph L M} (hj : T₁.IsIdentification T j)
    (hφ : IsSmoothFunction I₁ φ) {ψ : M → ℝ} {x : L} (hx : x ∈ j.source)
    {c : ℝ} (h : ∀ y ∈ j.source, ψ (j y) = φ y + c) : IsSmoothFunctionAt I ψ (j x) ∧
      ∀ i, T.frameDeriv i ψ (j x) = T₁.frameDeriv i φ x := by
  have h2 : ψ ∘ j =ᶠ[𝓝 x] fun y => φ y + c := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using h y hy
  have h1 : IsSmoothFunctionAt I₁ (fun y => φ y + c) x :=
    ContMDiffAt.add (hφ.isSmoothFunctionAt x) contMDiffAt_const
  have h3 : IsSmoothFunctionAt I ψ (j x) :=
    (hj.isSmoothFunctionAt_comp_iff hx).1 (h1.congr_of_eventuallyEq h2)
  refine ⟨h3, fun i => ?_⟩
  rw [← hj.frameDeriv_comp hx i h3.isDiffFunctionAt, T₁.frameDeriv_congr i h2,
    T₁.frameDeriv_fun_add i (hφ.isDiffFunctionAt x)
      ((isSmoothFunction_const c).isDiffFunctionAt x), T₁.frameDeriv_fun_const, add_zero]

omit [I₂.Boundaryless] in
/-- **Exponents on a long neck** from those on the halves. -/
theorem exists_isExponent (X : LongNeck T₁ s₁ T₂ s₂ T r) (hφ : T₁.IsExponent φ)
    (hφ' : T₂.IsExponent φ') {c : ℝ}
    (h : ∀ x ∈ X.left.source, ∀ y ∈ X.right.source, X.left x = X.right y → φ x = φ' y + c) :
    ∃ ψ, T.IsExponent ψ ∧
      (∀ x ∈ X.left.source, ∀ i, T.frameDeriv i ψ (X.left x) = T₁.frameDeriv i φ x) ∧
      ∀ y ∈ X.right.source, ∀ i,
        T.frameDeriv i ψ (X.right y) = T₂.frameDeriv i φ' y := by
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
  by_contra hG
  obtain ⟨C, hC⟩ := hφ.exists_bound
  obtain ⟨C', hC'⟩ := hφ'.exists_bound
  refine hG ⟨ψ, ⟨isSmoothFunction_iff.2 fun z => ?_, max C C', fun z i => ?_⟩,
    fun x hx => (h3 x hx).2, fun y hy => (h4 y hy).2⟩
  · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := h5 z
    exacts [(h3 x hx).1, (h4 y hy).1]
  · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := h5 z
    · rw [(h3 x hx).2]
      exact (hC x i).trans (le_max_left C C')
    · rw [(h4 y hy).2]
      exact (hC' y i).trans (le_max_right C C')

end FurtherProofs.Orbifold.LongNeck
