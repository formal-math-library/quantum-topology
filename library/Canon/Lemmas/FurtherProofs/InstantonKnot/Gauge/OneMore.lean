/-
One more gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# One more gauge

A manifold with a bundle comes with gauges, which cover it.  Any other open set over which the
bundle is isomorphic to one with a gauge may be added as the domain of another gauge.  Nothing else
changes.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isIdentification_subset_source`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **One more gauge.** -/
theorem exists_isIdentification_subset_source (hj : T'.IsPositive T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U)
    {C : Set N} (hC : IsClosed C) (hCj : C ⊆ j.source) {m : T'.Index} (hm : C ⊆ T'.source m) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁), T₁.frame = T.frame ∧
      F.IsIdentification F₁.toMetricBundle (.refl M) ∧ (∃ k, j '' C ⊆ T₁.source k) ∧
        ∃ g : T.Index → T₁.Index, ∀ k, T₁.source (g k) = T.source k ∧ T₁.turn (g k) = T.turn k ∧
          F₁.turn (g k) = F.turn k ∧ F₁.form (g k) = F.form k := by
  have hmul' (y : M) (p q : ℍ[ℝ]) : (U (j.symm y)).symm (p * q) =
      (U (j.symm y)).symm p * (U (j.symm y)).symm q :=
    (U (j.symm y)).injective (by simp [hmul])
  obtain ⟨T₀, F₀, _, s, hs, -, -, ⟨_, g, -, h0⟩, -, hCt, -, h1, -⟩ := exists_extension_source
    hj.symm hmul' (MetricBundle.IsCovered.symm hU hj.contMDiffOn_symm) hC hCj
  set i := j.symm.restrOpen s hs
  have h2 : F.IsIdentification F₀.toMetricBundle
      ((OpenPartialHomeomorph.refl M).trans i.symm.symm) := by
    rwa [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.refl_trans]
  have h3 : T.IsUnion I T₀ (.refl M) i.symm :=
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, h1.contMDiffOn_symm,
      h1.contMDiffOn, univ_union _, h2.toIsIdentification⟩
  refine ⟨h3.union, F.union h3 F₀ h2, ?_, F.isIdentification_union_left h3 h2, ⟨.inr (g m), ?_⟩,
    .inl, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine funext fun i => funext fun x => (if_pos (mem_univ x)).trans ?_
    show mfderiv I I id x (T.frame i x) = T.frame i x
    rw [mfderiv_id]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨i.map_target (hCt hx), ?_⟩
    show i (i.symm x) ∈ T₀.source (g m)
    rw [i.right_inv (hCt hx), (h0 m).1]
    exact hm hx
  · exact univ_inter _
  · exact funext fun x => if_pos (mem_univ x)
  · exact funext fun x => if_pos (mem_univ x)
  · exact funext fun i => funext fun x => if_pos (mem_univ x)

end FurtherProofs.InstantonKnot.QuaternionBundle
