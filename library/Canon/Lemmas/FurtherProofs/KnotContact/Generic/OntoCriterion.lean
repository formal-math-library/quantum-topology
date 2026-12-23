/-
Criteria for operators on marked half planes to be onto with their added unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Onto
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SingularParameters
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedKernel
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMap
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Decaying
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothTests

/-!
# A criterion for regular pieces

An operator of Fredholm type has a closed range, also with its added unknowns.  So it is onto if its
values on test maps come near all right-hand sides of a dense set.

## Main result

* `ScaledHalfPlane.BorderedOperator.isOnto_of_openTests`: the criterion.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {X : Finset ℂ} {w : ℂ → ℝ} {C : ℝ}

namespace BorderedOperator

variable {d : ℕ} {U Q : Type*} [Fintype U]

/-- An operator of Fredholm type with added unknowns is onto if the smooth maps with compact support
in the open half plane are limits of its values on test maps. -/
theorem isOnto_of_openTests [Fintype Q] [IsEmpty Q] {P : BorderedOperator d U Q}
    (hX : IsMarking P.marks) (hw : IsWeight P.marks C P.weight)
    (hB : FloerAnalysis.GLUA.IsBoundedField (area P.marks P.weight) (symbol P.marks P.term))
    (hv : ∀ j, MemLp (fun z => scale P.marks z • P.vector j z) 4 (area P.marks P.weight))
    (hfred : (operator P.marks P.weight P.boundary P.term).IsFredholm)
    (h : ∀ f ∈ openTests (Fin d → ℂ), ∀ ε > 0, ∃ (g : ℂ → Fin d → ℂ) (y : U → ℝ),
      IsTest P.marks P.boundary g ∧ eLpNorm (fun z => scale P.marks z •
        (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I + P.term z (g z) +
          ∑ j, y j • P.vector j z - f z)) 4 (area P.marks P.weight) ≤ ENNReal.ofReal ε) :
    P.IsOnto := by
  obtain ⟨Ψ, -, hΨ, -, -⟩ := P.exists_border hX hw hv fun i => isEmptyElim i
  set A := operator P.marks P.weight P.boundary P.term with hA
  have hT : (A.coprod Ψ).IsFredholm := KnotContact.isFredholm_of_comp_inl (by
    rwa [ContinuousLinearMap.coprod_comp_inl])
  have hdense : ((A.coprod Ψ).range : Set (Lp (Fin d → ℂ) 4 (area P.marks P.weight))) = univ := by
    rw [← hT.isClosed_range.closure_eq, ← dense_iff_closure_eq]
    refine (dense_closure.1 ((dense_openTests hX hw).mono ?_))
    rintro f ⟨f', hf', hff⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨g, y, hg, hgy⟩ := h f' hf' (ε / 2) (half_pos hε)
    obtain ⟨K, hK, hKX, hK0⟩ := hg.support
    have hjet : MemLp (jet P.marks g) 4 (area P.marks P.weight) := by
      refine memLp_area_of_isCompact hX hw
        (continuousOn_jet hX (hg.contDiffOn.mono sdiff_subset)) hK hKX fun z hz hzK => ?_
      have h1 : g =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds hzK)] with y hy hyK using hK0 y hy hyK
      have h2 := hK0 z hz.1 hzK
      simp [jet, h1.fderivWithin_eq h2, h2]
    obtain ⟨ξ, hξ⟩ := exists_section (F := P.boundary) hX (hg.contDiffOn.mono sdiff_subset)
      (fun s _ => hg.boundary s) hjet
    refine ⟨_, ⟨(ξ, y), rfl⟩, ?_⟩
    have h1 : ⇑((A.coprod Ψ) (ξ, y) - f) =ᵐ[area P.marks P.weight] fun z => scale P.marks z •
        (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I + P.term z (g z) +
          ∑ j, y j • P.vector j z - f' z) := by
      filter_upwards [Lp.coeFn_sub ((A.coprod Ψ) (ξ, y)) f, Lp.coeFn_add (A ξ) (Ψ y), hΨ y, hff,
        coeFn_operator hB ξ, hξ, ae_pos_area P.marks P.weight] with z h1 h2 h3 h4 h5 h6 hz
      have h7 : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz) fun y (hy : 0 < y.im) => hy.le
      rw [h1, Pi.sub_apply, ContinuousLinearMap.coprod_apply, h2, Pi.add_apply, h3, h4, h5, h6,
        symbol_apply, jet, fderivWithin_of_mem_nhds h7]
      module
    rw [dist_comm, dist_eq_norm, Lp.norm_def]
    exact ((congrArg ENNReal.toReal (eLpNorm_congr_ae h1)).trans_le
      (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hgy)).trans_lt (half_lt_self hε)
  intro g
  obtain ⟨⟨ξ, y⟩, hξ⟩ : g ∈ ((A.coprod Ψ).range : Set _) := hdense ▸ mem_univ g
  refine ⟨ξ, y, ?_⟩
  rw [← hξ]
  filter_upwards [hΨ y, Lp.coeFn_add (A ξ) (Ψ y)] with z h1 h2
  exact h2.trans (by rw [Pi.add_apply, h1])

end BorderedOperator

end ScaledHalfPlane

end
