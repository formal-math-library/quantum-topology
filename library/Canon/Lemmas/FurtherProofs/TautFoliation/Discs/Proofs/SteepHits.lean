/-
Small discs that all orbits meet soon are met in the slabs of a steep chart.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Lines
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.SteepClock

/-!
# Discs in the slabs of a steep chart

If every orbit of a flow comes to a disc within a short time, then so do the vertical segments
between two given heights of a steep chart.

## Main results

* `FurtherProofs.TautFoliation.exists_forall_mem_lenses`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {X : M → Space} {c : ℝ}
  {φ : ℝ → M → M} {χ : OpenPartialHomeomorph M Space}

/-- **The segments between two heights of a steep chart meet the discs**, if every orbit does so
soon. -/
theorem exists_forall_mem_lenses (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hχ : IsSteepChart X α e c χ) {a b : ℝ} (ha : 2 < a) (hab : a < b) (hb : b < 3) :
    ∃ τ > 0, ∀ (N : ℕ) (D : FlowDiscs M N), (∀ x, ∃ t ∈ Icc 0 τ, ∃ i, φ t x ∈ D.openDisc i) →
      ∀ p q : ℝ, |p| < 2 → |q| < 2 →
        ∃ s ∈ Ioo a b, χ.symm !₂[p, q, s] ∈ lenses D.chart D.halfHeight := by
  obtain ⟨k, hk, hv⟩ := hχ.exists_vertical
  refine ⟨(b - a) / (3 * k), div_pos (by linarith) (by positivity), fun N D h p q hp hq => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Space, g = fun t => !₂[p, q, (2 * a + b) / 3] +
    t • EuclideanSpace.single 2 k := ⟨_, rfl⟩
  have hgt : ∀ t, g t = !₂[p, q, (2 * a + b) / 3 + t * k] := fun t => by
    ext l
    fin_cases l <;> simp [hg]
  obtain ⟨t, ht, i, hi⟩ := h (χ.symm (g 0))
  have hkt : ∀ s ∈ Icc 0 t, 0 ≤ s * k ∧ s * k ≤ (b - a) / 3 := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hk.le
    rw [show (b - a) / (3 * k) * k = (b - a) / 3 by field_simp] at h1
    exact ⟨mul_nonneg hs.1 hk.le, h1⟩
  have h2 := flow_symm hχ.mem_maximalAtlas hX hφ (W := fun _ => EuclideanSpace.single 2 k) hv
    (g := g) (fun τ => by
      simpa [hg] using ((hasDerivAt_id τ).smul_const
        (EuclideanSpace.single (2 : Fin 3) k)).const_add !₂[p, q, (2 * a + b) / 3]) ht.1
    fun s hs => hχ.subset_target (by
      have h3 := hkt s hs
      rw [hgt]
      refine ⟨hp.le.trans (by norm_num), hq.le.trans (by norm_num), abs_le.2 ⟨?_, ?_⟩⟩
      · change (-4 : ℝ) ≤ (2 * a + b) / 3 + s * k
        linarith
      · change (2 * a + b) / 3 + s * k ≤ (4 : ℝ)
        linarith)
  rw [sub_zero] at h2
  rw [h2, hgt] at hi
  have h3 := hkt t ⟨ht.1, le_rfl⟩
  refine ⟨(2 * a + b) / 3 + t * k, ⟨by linarith, by linarith⟩, mem_iUnion.2 ⟨i, hi.1, ?_⟩⟩
  rw [hi.2.2]
  simpa using hi.2.1

end FurtherProofs.TautFoliation

end
