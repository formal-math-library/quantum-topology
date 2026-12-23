/-
The comparison of the covariant derivative complex with the cochains of a triangulation.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The comparison of forms and cochains

Lemmas on the correspondence `Gauge.IsReidemeisterTorsion.IsDeRhamCocycle` between the forms of
the covariant derivative complex of a connection and the cochains of a triangulation: it is
linear, and in degree zero it takes a function to its coordinates in the frames.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Set

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- The covariant exterior derivative is additive at a point where the two forms, read in the
chart, are differentiable. -/
theorem Connection.covariantExtDeriv_add_apply (A : Connection I M G) {k : ℕ}
    {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} {x : M}
    (h₁ : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η₁) (range I) (extChartAt I x x))
    (h₂ : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η₂) (range I) (extChartAt I x x)) :
    A.covariantExtDeriv (η₁ + η₂) x = A.covariantExtDeriv η₁ x + A.covariantExtDeriv η₂ x := by
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have hd : Manifold.extDeriv I (η₁ + η₂) x = Manifold.extDeriv I η₁ x + Manifold.extDeriv I η₂ x := by
    change extDerivWithin (Manifold.formInChartB I x (η₁ + η₂)) (range I) (extChartAt I x x) =
      extDerivWithin (Manifold.formInChartB I x η₁) (range I) (extChartAt I x x) +
        extDerivWithin (Manifold.formInChartB I x η₂) (range I) (extChartAt I x x)
    rw [Manifold.formInChart_add]
    exact extDerivWithin_add hu h₁ h₂
  simp only [Connection.covariantExtDeriv, Pi.add_apply, hd, Manifold.wedgeOne_add_right]
  abel

/-- The covariant exterior derivative commutes with multiplication by a real number, at every
point. -/
theorem Connection.covariantExtDeriv_smul_apply (A : Connection I M G) {k : ℕ} (c : ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) (x : M) :
    A.covariantExtDeriv (c • η) x = c • A.covariantExtDeriv η x := by
  simp only [Connection.covariantExtDeriv, Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right,
    Pi.add_apply, Pi.smul_apply, smul_add]

namespace IsReidemeisterTorsion

variable {A : Connection I M G} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}

/-- In degree zero a cochain corresponds to a family of functions when it gives their coordinates
in the frames, on the open stars. -/
theorem isDeRhamCocycle_zero_iff {q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} :
    IsDeRhamCocycle A T e 0 q η c ↔ ∀ s ∈ faces T, s.card = q + 1 → ∀ x ∈ openStarB T s,
      η s x 0 = ∑ j, c s j • e s j x :=
  Iff.rfl

/-- In positive degree a cochain corresponds to a family of forms when it corresponds to the
alternating sums of primitives of the forms on the open stars. -/
theorem isDeRhamCocycle_succ_iff {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} :
    IsDeRhamCocycle A T e (p + 1) q η c ↔
      ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
        (∀ s ∈ faces T, s.card = q + 1 → ∀ x ∈ openStarB T s,
          ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (θ s)) (Set.range I)
            (extChartAt I x x) ∧
          (∀ v, θ s x v ∈ Submodule.span ℝ (lieAlgebra G)) ∧
          A.covariantExtDeriv (θ s) x = η s x) ∧
        IsDeRhamCocycle A T e p (q + 1)
          (fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v)) c :=
  Iff.rfl

/-- The zero cochain corresponds to the zero forms. -/
theorem isDeRhamCocycle_zero_zero (A : Connection I M G) (T : TriangulationB M)
    (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸) (p q : ℕ) :
    IsDeRhamCocycle A T e p q 0 0 := by
  induction p generalizing q with
  | zero =>
    intro s _ _ x _
    simp
  | succ p ih =>
    refine ⟨0, fun s _ _ x _ => ⟨?_, fun v => ?_, ?_⟩, ?_⟩
    · rw [Pi.zero_apply, Manifold.formInChart_zero]
      exact contDiffWithinAt_const
    · simp
    · have h := A.covariantExtDeriv_smul_apply (0 : ℝ) (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) x
      rw [zero_smul, zero_smul] at h
      exact h
    · have h0 : (fun s : Finset (Fin T.numVertices) => ∑ v ∈ s,
          (-1 : ℝ) ^ (s.filter (· < v)).card •
            (0 : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸)
              (s.erase v)) = 0 := by
        funext s
        simp
      rw [h0]
      exact ih (q + 1)

/-- The correspondence between forms and cochains is additive. -/
theorem IsDeRhamCocycle.add {p q : ℕ}
    {η η' : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c c' : Finset (Fin T.numVertices) → Fin r → ℝ} (h : IsDeRhamCocycle A T e p q η c)
    (h' : IsDeRhamCocycle A T e p q η' c') : IsDeRhamCocycle A T e p q (η + η') (c + c') := by
  induction p generalizing q c c' with
  | zero =>
    intro s hs hc x hx
    rw [Pi.add_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply, h s hs hc x hx,
      h' s hs hc x hx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Pi.add_apply, add_smul]
  | succ p ih =>
    obtain ⟨θ, hθ, hc⟩ := h
    obtain ⟨θ', hθ', hc'⟩ := h'
    refine ⟨θ + θ', fun s hs hcard x hx => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hθ s hs hcard x hx
      obtain ⟨h1', h2', h3'⟩ := hθ' s hs hcard x hx
      refine ⟨?_, fun v => Submodule.add_mem _ (h2 v) (h2' v), ?_⟩
      · rw [Pi.add_apply, Manifold.formInChart_add]
        exact h1.add h1'
      · rw [Pi.add_apply, A.covariantExtDeriv_add_apply (h1.differentiableWithinAt (by simp))
          (h1'.differentiableWithinAt (by simp)), h3, h3']
        rfl
    · have h0 : (fun s : Finset (Fin T.numVertices) => ∑ v ∈ s,
          (-1 : ℝ) ^ (s.filter (· < v)).card • (θ + θ') (s.erase v)) =
          (fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v)) +
            fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ' (s.erase v) := by
        funext s
        simp [Finset.sum_add_distrib]
      rw [h0]
      exact ih hc hc'

/-- The correspondence between forms and cochains commutes with multiplication by a real
number. -/
theorem IsDeRhamCocycle.smul {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (a : ℝ) (h : IsDeRhamCocycle A T e p q η c) :
    IsDeRhamCocycle A T e p q (a • η) (a • c) := by
  induction p generalizing q c with
  | zero =>
    intro s hs hc x hx
    rw [Pi.smul_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h s hs hc x hx,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
  | succ p ih =>
    obtain ⟨θ, hθ, hc⟩ := h
    refine ⟨a • θ, fun s hs hcard x hx => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hθ s hs hcard x hx
      refine ⟨?_, fun v => Submodule.smul_mem _ a (h2 v), ?_⟩
      · rw [Pi.smul_apply, Manifold.formInChart_smul]
        exact h1.const_smul a
      · rw [Pi.smul_apply, A.covariantExtDeriv_smul_apply, h3]
        rfl
    · have h0 : (fun s : Finset (Fin T.numVertices) => ∑ v ∈ s,
          (-1 : ℝ) ^ (s.filter (· < v)).card • (a • θ) (s.erase v)) =
          a • fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v) := by
        funext s
        simp [Finset.smul_sum, smul_comm a]
      rw [h0]
      exact ih hc

/-- The correspondence between forms and cochains is compatible with finite sums. -/
theorem IsDeRhamCocycle.sum {ι : Type*} (t : Finset ι) {p q : ℕ}
    {η : ι → Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : ι → Finset (Fin T.numVertices) → Fin r → ℝ}
    (h : ∀ i ∈ t, IsDeRhamCocycle A T e p q (η i) (c i)) :
    IsDeRhamCocycle A T e p q (∑ i ∈ t, η i) (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact isDeRhamCocycle_zero_zero A T e p q
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end IsReidemeisterTorsion

end Gauge
