/-
Planes round the intervals of banded points which miss a given closed set.
-/
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals

/-!
# Thin planes round the intervals of banded points

The intervals of the banded points of a surface are a given segment of the real line in planes of
the surface which miss a given closed set off the intervals.

## Main results

* `FurtherNotions.PointAction.exists_thin_plane`: a thin plane round the segment `[-1, 1]`.
* `FurtherNotions.PointAction.exists_thinCharts`
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

noncomputable section

namespace FurtherNotions.PointAction

/-- **A thin plane round the segment.**  An open part of the plane that contains the segment
`[-1, 1]` of the first axis contains an embedded plane in which it is the segment `[m - r, m + r]`
of the real line. -/
theorem exists_thin_plane {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, !₂[t, 0] ∈ U) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℂ → EuclideanSpace ℝ (Fin 2), IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ Injective φ ∧
      range φ ⊆ U ∧ ∀ t ∈ Icc (-1 : ℝ) 1, φ (m + r * t : ℝ) = !₂[t, 0] := by
  let b : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hb : ∀ t : ℝ, b t = !₂[t, 0] := fun t => by
    ext i
    fin_cases i <;> simp [b, Complex.orthonormalBasisOneI_repr_apply]
  obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image Complex.continuous_ofReal :
    IsCompact (Complex.ofReal '' Icc (-1) 1)).exists_thickening_subset_open
    (hU.preimage b.continuous) (by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_preimage, hb]
      exact h t ht)
  obtain ⟨σ, hσ, hσi, hσb, hσt⟩ := exists_squeeze (half_pos hε)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let c : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => r⁻¹ • (z - m)
      invFun := fun z => m + r • z
      left_inv := fun z => by simp [hr']
      right_inv := fun z => by simp [hr']
      contMDiff_toFun := (contDiff_id.sub contDiff_const).const_smul r⁻¹ |>.contMDiff
      contMDiff_invFun := (contDiff_const.add (contDiff_id.const_smul r)).contMDiff }
  refine ⟨fun z => b (σ (c z)), fun z => ?_, b.injective.comp (hσi.comp c.injective), ?_,
    fun t ht => ?_⟩
  · exact ((c.isLocalDiffeomorph z).comp _ _ (hσ _)).comp _ _ (b.toDiffeomorph.isLocalDiffeomorph _)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨h1, h2⟩ := hσb (c z)
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    refine hεU (mem_thickening_iff.2 ⟨((max (-1) (min 1 (σ (c z)).re) : ℝ) : ℂ),
      ⟨_, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h5 : |(σ (c z)).re - max (-1) (min 1 (σ (c z)).re)| < ε / 2 := by
      rcases max_cases (-1) (min 1 (σ (c z)).re) with h | h <;>
        rcases min_cases 1 (σ (c z)).re with h' | h' <;> rw [abs_lt] <;> constructor <;> linarith
    linarith
  · have h : c ((m + r * t : ℝ) : ℂ) = t := by
      change r⁻¹ • (((m + r * t : ℝ) : ℂ) - m) = t
      simp [hr']
    simp only [h]
    rw [hσt t ht, hb]

/-- **Thin planes round the intervals.**  The intervals of banded points lie in disjoint embedded
planes, in which they are the segment `[m - r, m + r]` of the real line, and these planes miss a
given closed set off the intervals. -/
theorem exists_thinCharts {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S)
    {K : Set S.surface.carrier} (hK : IsClosed K) (hKP : Disjoint K (intervalSet P)) (m : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ E : Fin P.count → ℂ → S.surface.carrier,
      (∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) ∧ (∀ i, Injective (E i)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      (∀ i, Disjoint K (range (E i))) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (m + r * t : ℝ) = P.interval i t := by
  obtain ⟨E, hE, hEi, hEd, -, hEt⟩ := exists_intervalCharts P
  obtain ⟨φ, hφ, hφi, hφU, hφt⟩ := exists_thin_plane (U := ⋂ i, E i ⁻¹' Kᶜ)
    (isOpen_iInter_of_finite fun i => hK.isOpen_compl.preimage (hE i).contMDiff.continuous)
    (fun t ht => mem_iInter.2 fun i hi => disjoint_left.1 hKP hi
      ((mem_intervalSet P).2 ⟨i, t, ht, (hEt i t ht).symm⟩)) m hr
  have hEφ : ∀ i, range (E i ∘ φ) ⊆ range (E i) := fun i => range_comp_subset_range φ (E i)
  refine ⟨fun i => E i ∘ φ, fun i z => (hφ z).comp _ _ (hE i _), fun i => (hEi i).comp hφi,
    fun i j hij => (hEd hij).mono (hEφ i) (hEφ j), fun i => ?_, fun i t ht => ?_⟩
  · rw [disjoint_left]
    rintro _ hx ⟨z, rfl⟩
    exact mem_iInter.1 (hφU (mem_range_self z)) i hx
  · exact (congrArg (E i) (hφt t ht)).trans (hEt i t ht)

end FurtherNotions.PointAction
