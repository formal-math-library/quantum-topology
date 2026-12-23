/-
Isotopies of knots and points in general position.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FoldChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.GenericFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Stability

/-!
# Generic isotopies

Isotopic knots with points in nondegenerate position are joined by a smooth isotopy of knots and
points with finitely many chords at every time, which are nondegenerate except at finitely many
times.

## Main results

* `KnotContact.exists_generic_isotopy`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace KnotContact

/-- **Generic isotopies.** Isotopic knots with points in nondegenerate position are joined by a
smooth isotopy of knots and points with simple folds and simple lines, whose chords are
nondegenerate except at finitely many times. -/
theorem exists_generic_isotopy {K K' : SpaceKnot} (h : K.IsotopicB K') {p p' : Space}
    (hK : HasMorseLinkChords K p) (hK' : HasMorseLinkChords K' p') :
    ∃ (F : ℝ → SpaceKnot) (P : ℝ → Space), ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.1 0 x.2) ∧
      ContDiff ℝ ∞ P ∧ F 0 = K ∧ F 1 = K' ∧ P 0 = p ∧ P 1 = p' ∧ (∀ t s, F t 0 s ≠ P t) ∧
      (∀ t, Finite (LinkChord (F t) (P t))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasSimpleFolds F P t ∧
        HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t))) ∧
      {t ∈ Icc (0 : ℝ) 1 | ¬ HasMorseLinkChords (F t) (P t)}.Finite := by
  obtain ⟨F₀, hF₀, rfl, rfl⟩ := h
  have hF₀ : ContDiff ℝ ∞ fun x : ℝ × ℝ => F₀ x.1 0 x.2 := by
    have := hF₀ 0
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
  let τ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F₀ (τ x.1) 0 x.2 :=
    hF₀.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  have hP : ContDiff ℝ ∞ fun t => p + τ t • (p' - p) := contDiff_const.add (hτ.smul contDiff_const)
  have hβ : ContDiff ℝ ∞ fun t => τ t * τ (1 - t) := hτ.mul (hτ.comp (by fun_prop))
  have hβ0 (t : ℝ) : τ t * τ (1 - t) = 0 ↔ t ≤ 0 ∨ 1 ≤ t := by
    rw [mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, Real.smoothTransition.zero_iff_nonpos,
      sub_nonpos]
  have hc : HasCompactSupport fun t => τ t * τ (1 - t) :=
    .of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => by
      rw [Function.mem_support, ne_eq, hβ0, not_or, not_le, not_le] at ht
      exact ⟨ht.1.le, ht.2.le⟩
  obtain ⟨-, G, Q, -, -, -, hG, hQ, h₀, h₁⟩ :=
    exists_generic_family (F := fun t => F₀ (τ t)) hF hP hβ hc one_pos
  have hl (t : ℝ) (ht : t ≤ 0) : G t = F₀ 0 ∧ Q t = p := by
    have := h₀ t ((hβ0 t).2 (.inl ht))
    simpa [τ, Real.smoothTransition.zero_of_nonpos ht] using this
  have hr (t : ℝ) (ht : 1 ≤ t) : G t = F₀ 1 ∧ Q t = p' := by
    have := h₀ t ((hβ0 t).2 (.inr ht))
    simpa [τ, Real.smoothTransition.one_of_one_le ht] using this
  have hm (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : τ t * τ (1 - t) ≠ 0 := fun h =>
    ((hβ0 t).1 h).elim h₀.not_ge h₁.not_ge
  have hn (t : ℝ) (h : t ≤ 0 ∨ 1 ≤ t) : HasMorseLinkChords (G t) (Q t) := by
    rcases h with h | h
    · rwa [(hl t h).1, (hl t h).2]
    · rwa [(hr t h).1, (hr t h).2]
  refine ⟨G, Q, hG, hQ, (hl 0 le_rfl).1, (hr 1 le_rfl).1, (hl 0 le_rfl).2, (hr 1 le_rfl).2,
    fun t => ?_, fun t => ?_, fun t ht => h₁ t (hm t ht.1 ht.2),
    finite_of_isolated isCompact_Icc (fun t ht => ht.1) fun t _ => ?_⟩ <;>
  rcases eq_or_ne (τ t * τ (1 - t)) 0 with ht | ht
  · exact (hn t ((hβ0 t).1 ht)).notMem
  · exact (h₁ t ht).1.notMem
  · exact (hn t ((hβ0 t).1 ht)).finite_linkChord
  · exact (h₁ t ht).1.finite_linkChord hG hQ
  · exact (((hn t ((hβ0 t).1 ht)).eventually hG hQ).filter_mono nhdsWithin_le_nhds).mono
      fun u hu h => h.2 hu
  · exact ((h₁ t ht).1.eventually_hasMorseLinkChords hG hQ).mono fun u hu h => h.2 hu

end KnotContact

end
