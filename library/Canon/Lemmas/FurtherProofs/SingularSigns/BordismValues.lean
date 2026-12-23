/-
Paths of forms as values of the weighted spaces over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSpaces

/-!
# Values over a cobordism

A path of forms over the complement of a surface and a sheet in `ℝ × S³` is read off in the
orthonormal frame of a four-orbifold.  If this gives a square integrable form, up to the weight,
then the path belongs to the weighted space of values.

## Main result

* `FurtherProofs.Orbifold.BordismSpaces.exists_tgt_eq`
-/

open scoped Quaternion
open SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm readValue)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- **Paths with a square integrable reading** are values of the weighted spaces. -/
theorem BordismSpaces.exists_tgt_eq (𝒮 : BordismSpaces F V G R r) (h : IsCobordism V G A₀ R F r)
    {ε : ℝ} {ψ : PairPath} (hψ : ∀ t, ∀ x ∉ V t, (ψ t).1 x = 0 ∧ ∀ a, (ψ t).2 a x = 0)
    {y : Lp (ImaginaryForm 4) 2 T.volume} (hy : ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readValue R r ψ x) :
    ∃ hv : toClass ψ ∈ 𝒮.values ε, (𝒮.realisation ε).tgt ⟨_, hv⟩ = y := by
  obtain ⟨B, hB⟩ := h.exists_valueSpace ε
  obtain ⟨u, hu⟩ : ∃ u, B.Is u (valueScale.compLpL T.volume 2 y) := ⟨_, B.is_symm _⟩
  have h1 : ∀ᵐ x ∂T.volume, InstantonKnot.toForm (y x) =
      Real.exp (ε * (r x).1) • readValue R r (ofClass u) x := by
    filter_upwards [(hB _ hu.mem _).1 hu, valueScale.coeFn_compLpL T.volume 2 y] with x h1 h2
    rwa [h2, valueScale.symm_apply_apply] at h1
  have h2 := h.toClass_eq hψ ((B.mem_space_iff.1 hu.mem).1.mono fun p hp => hp.2.2) <| by
    filter_upwards [h.ae_mem, hy, h1] with x hx h2 h3
    exact h.valueAt_eq_of_readValue hx
      (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' (h2.symm.trans h3))
  have hv : toClass ψ ∈ 𝒮.values ε := by
    rw [h2, ← SetLike.mem_coe, 𝒮.coe_values]
    exact B.mem_space_iff.1 hu.mem
  refine ⟨hv, Lp.ext ?_⟩
  filter_upwards [𝒮.toForm_tgt ε ⟨_, hv⟩, h1] with x h3 h4
  exact InstantonKnot.toForm.injective (h3.trans (by rw [h4, h2]))

end FurtherProofs.Orbifold
