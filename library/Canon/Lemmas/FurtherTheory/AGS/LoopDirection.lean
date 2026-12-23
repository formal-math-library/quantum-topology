import Canon.DefectTQFT.AGS.FatGraph

/-!
# The direction of a loop at the vertex of a fat graph

Simplicity of the class of a loop and the curve that it represents do not depend on the direction
in which the loop runs.

## Main results

* `FurtherTheory.AGS.isSimpleLoopWord_inv`: the reversed class of a simple loop is one.
* `FurtherTheory.AGS.isCurveWordAlong_inv`: it represents the same curve.
-/

open Set

namespace FurtherTheory.AGS

open DefectTQFT.AGS

variable {n : ℕ} {P : Surface.GluingPattern n}

/-- A loop injective away from its end stays so when it is reversed. -/
theorem injOn_symm {X : Type*} [TopologicalSpace X] {x : X} {γ : Path x x}
    (h : InjOn γ (Ico 0 1)) : InjOn γ.symm (Ico 0 1) := by
  intro a ha b hb hab
  have key : ∀ t : unitInterval, t ∈ Ico (0 : unitInterval) 1 →
      (t = 0 ∧ γ.symm t = γ 0) ∨ (unitInterval.symm t ∈ Ioo (0 : unitInterval) 1) := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · exact .inl ⟨rfl, γ.symm.source.trans γ.source.symm⟩
    · refine .inr ⟨?_, ?_⟩
      · rw [← Subtype.coe_lt_coe]
        simp only [unitInterval.coe_symm_eq, Icc.coe_zero]
        linarith [show (t : ℝ) < 1 from ht.2]
      · rw [← Subtype.coe_lt_coe]
        simp only [unitInterval.coe_symm_eq, Icc.coe_one]
        linarith [unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 h0)]
  rcases key a ha with ⟨rfl, ea⟩ | ha' <;> rcases key b hb with ⟨rfl, eb⟩ | hb'
  · rfl
  · exact absurd (h ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self hb') (ea.symm.trans hab)) hb'.1.ne
  · exact absurd (h ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self ha') (eb.symm.trans hab.symm))
      ha'.1.ne
  · simpa using congrArg unitInterval.symm
      (h (Ioo_subset_Ico_self ha') (Ioo_subset_Ico_self hb') hab)

/-- The class of a simple loop read backwards is that of a simple loop. -/
theorem isSimpleLoopWord_inv {w : FreeGroup (Fin n)} (h : IsSimpleLoopWord P w) :
    IsSimpleLoopWord P w⁻¹ := by
  obtain ⟨γ, hγ, hi, hc⟩ := h
  refine ⟨γ.symm, by rw [map_inv, ← hγ, FundamentalGroup.Concat.inv_mk], injOn_symm hi,
    fun t ht => ?_⟩
  rcases hc (unitInterval.symm t) ht with h' | h'
  · exact .inr (by simpa using congrArg unitInterval.symm h')
  · exact .inl (by simpa using congrArg unitInterval.symm h')

variable {S : Type*} [TopologicalSpace S]

/-- The class of a loop read backwards represents the same curve. -/
theorem isCurveWordAlong_inv {e : C(GluingPattern.Carrier.{0} P, S)} {c : Set S}
    {w : FreeGroup (Fin n)} (h : IsCurveWordAlong e c w) : IsCurveWordAlong e c w⁻¹ := by
  obtain ⟨γ, x, δ, β, hγ, hi, hr, hh⟩ := h
  refine ⟨γ.symm, x, δ.symm, β, by rw [map_inv, ← hγ, FundamentalGroup.Concat.inv_mk],
    injOn_symm hi, by rw [Path.symm_range, hr], ?_⟩
  have h' := hh.symm₂
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm] at h'
  rw [← Path.map_symm]
  exact h'.trans ⟨(Path.Homotopy.transAssoc β δ.symm β.symm).symm⟩

end FurtherTheory.AGS
