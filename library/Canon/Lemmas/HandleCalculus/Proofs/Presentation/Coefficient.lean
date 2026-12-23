/-
A multiple of the closing field outweighs the base field on the closing set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Data
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate
import Canon.Other.Proofs.Lemmas.Manifold.StepTime

/-!
# The coefficient of the closing field

On the closing set off the second hollow ball the closing flow has a time, a smooth function
rising at rate one.  A large multiple of the closing field added to any field makes this time
rise.

## Main results

* `HandleCalculus.Presentation.Data.exists_time`, `exists_coefficient`.
-/

noncomputable section

open Set Metric Filter Canon
open scoped Manifold ContDiff Topology
open Kirby (hollowBall)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  (D : Data M o t c ε)

namespace Data

/-- The closing set off the interior of the second hollow ball. -/
def middle : Set M := D.C \ interior (D.k '' hollowBall (range D.c') D.ε')

omit [T2Space M] in
theorem isCompact_middle : IsCompact D.middle :=
  (D.isClosed_C.isCompact).diff isOpen_interior

/-- A time of the closing flow near the middle. -/
theorem exists_time : ∃ (O : Set M) (τ : M → ℝ), IsOpen O ∧ D.middle ⊆ O ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ O ∧
    ∀ x ∈ O, differential (𝓡 4) 𝓘(ℝ, ℝ) τ x (D.Θ x) = 1 := by
  classical
  set K := D.k '' hollowBall (range D.c') D.ε'
  have hθc : Continuous fun q : ℝ × M => D.θ q.1 q.2 := D.isFlow.continuous
  have hθs : ∀ s, Continuous (D.θ s) := fun s =>
    hθc.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact K := (Kirby.isCompact_hollowBall _ _).image_of_continuousOn
    ((D.kinv_spec.contMDiffOn.continuousOn).mono D.kinv_spec.subset)
  obtain ⟨s₀, hs₀, hreach⟩ := D.reach
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := (⊤ : ℕ∞))
    (s := D.θ s₀ '' D.C) (t := (interior K)ᶜ)
    ((D.isClosed_C.isCompact).image (hθs s₀)).isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_iff.2 hreach))
  set O : Set M := D.θ 1 ⁻¹' interior D.C ∩ (D.θ 1 '' K)ᶜ
  have hO : IsOpen O :=
    (isOpen_interior.preimage (hθs 1)).inter ((hK.image (hθs 1)).isClosed.isOpen_compl)
  have hmid : D.middle ⊆ O := fun x hx => ⟨D.mapsTo_C 1 one_pos hx.1, fun ⟨y, hy, hyx⟩ =>
    hx.2 (hyx ▸ D.mapsTo_top 1 one_pos hy)⟩
  have hstep : ∀ C', IsCompact C' → C' ⊆ O → ∃ R, ∀ x ∈ C', ∀ u, R ≤ u →
      g (D.θ u x) = 0 ∧ g (D.θ (-u) x) = 1 := fun C' _ hC'O => by
    refine ⟨s₀ + 1, fun x hxC u hu => ⟨hg0 ?_, hg1 fun hmem => ?_⟩⟩
    · refine ⟨D.θ (u - s₀) x, ?_, by rw [← D.isFlow.map_add, add_sub_cancel]⟩
      rcases (show (1 : ℝ) ≤ u - s₀ by linarith).eq_or_lt with h | h
      · rw [← h]; exact interior_subset (hC'O hxC).1
      · rw [show u - s₀ = (u - s₀ - 1) + 1 by ring, D.isFlow.map_add]
        exact interior_subset (D.mapsTo_C _ (by linarith) (interior_subset (hC'O hxC).1))
    · refine (hC'O hxC).2 ⟨D.θ (-1) x, ?_, by rw [← D.isFlow.map_add]; simp [D.isFlow.map_zero]⟩
      rcases (show (1 : ℝ) ≤ u by linarith).eq_or_lt with h | h
      · exact h ▸ interior_subset hmem
      · have := D.mapsTo_top (u - 1) (by linarith) (interior_subset hmem)
        rw [← D.isFlow.map_add, show u - 1 + -u = -1 by ring] at this
        exact interior_subset this
  obtain ⟨τ, hτ, hτs⟩ := D.isFlow.exists_time_of_step g.contMDiff hO hstep
  refine ⟨O, τ, hO, hmid, hτ, fun x hx => ?_⟩
  have hd := hasDerivAt_comp_flow (f := τ) D.isFlow x 0 (by
    rw [D.isFlow.map_zero]
    exact ((hτ x hx).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [D.isFlow.map_zero] at hd
  refine hd.unique ?_
  simpa [hτs x hx] using (hasDerivAt_id (0 : ℝ)).const_add (τ x)

/-- With a large enough coefficient of the closing field some function of class `C¹` rises on the
middle. -/
theorem exists_coefficient {V : M → E4}
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M)) :
    ∃ (N : ℝ) (O : Set M) (τ : M → ℝ), 0 < N ∧ IsOpen O ∧ D.middle ⊆ O ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 τ O ∧
      ∀ x ∈ D.middle, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ x (V x + N • D.Θ x) := by
  obtain ⟨O, τ, hO, hmid, hτ, hτΘ⟩ := D.exists_time
  have hτ1 : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 τ O := hτ.of_le (by simp)
  obtain ⟨B, hB⟩ := D.isCompact_middle.exists_bound_of_continuousOn
    ((continuousOn_rate hV hO hτ1).mono hmid)
  refine ⟨max B 0 + 1, O, τ, by positivity, hO, hmid, hτ1, fun x hx => ?_⟩
  rw [map_add, map_smul, hτΘ x (hmid hx), smul_eq_mul, mul_one]
  have := hB x hx
  rw [Real.norm_eq_abs, abs_le] at this
  linarith [le_max_left B 0]

end Data

end HandleCalculus.Presentation

end
