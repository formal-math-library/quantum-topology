/-
Nondegenerate chords of a family of knots and points are stable.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordJets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SimpleLines
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SmallChange

/-!
# Stability of nondegenerate chords

If the chords of a knot and a point are nondegenerate, so are those of the nearby members of a
smooth family of knots and points.

## Main results

* `KnotContact.continuous_jet`: the jets of the members of a family of knots.
* `KnotContact.HasMorseLinkChords.eventually`: nondegenerate chords stay nondegenerate.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The jets of the members of a family of knots depend continuously on the time and the
parameter. -/
theorem continuous_jet {F : ℝ → SpaceKnot} (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) :
    Continuous fun x : ℝ × ℝ => jet (F x.1 0) x.2 := by
  have h₁ := contDiff_deriv_family (f := fun t => F t 0) hF
  have h₂ := contDiff_deriv_family (f := fun t => deriv (F t 0)) h₁
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hF.continuous
  · exact h₁.continuous
  · exact h₂.continuous

/-- The jets of a knot have period `2π`. -/
theorem jet_add_int_mul (K : SpaceKnot) (s : ℝ) (k : ℤ) :
    jet (K 0) (s + k * (2 * Real.pi)) = jet (K 0) s := by
  have h := K.periodic 0
  have h₁ := Knot.Perturbation.periodic_deriv h
  have h₂ := Knot.Perturbation.periodic_deriv h₁
  simp only [jet, h.int_mul k s, h₁.int_mul k s, h₂.int_mul k s]

/-- **Stability.** Nondegenerate chords stay nondegenerate. -/
theorem HasMorseLinkChords.eventually {F : ℝ → SpaceKnot}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) {P : ℝ → Space} (hP : ContDiff ℝ ∞ P) {t : ℝ}
    (h : HasMorseLinkChords (F t) (P t)) :
    ∀ᶠ u in 𝓝 t, HasMorseLinkChords (F u) (P u) := by
  obtain ⟨h₁, h₂, h₃⟩ := hasMorseLinkChords_iff.1 h
  have hj := continuous_jet hF
  have hj' : Continuous fun x : ℝ × ℝ => F x.1 0 x.2 := hF.continuous
  have hP' := hP.continuous
  have hc : Continuous chordMap := by unfold chordMap; fun_prop
  have hf : Continuous footMap := by unfold footMap; fun_prop
  have key : ∀ᶠ u in 𝓝 t, ∀ y ∈ {x : ℝ × ℝ | x.1 ∈ Icc 0 (2 * Real.pi) ∧ |x.1 - x.2| ≤ Real.pi},
      F u 0 y.1 - P u ≠ 0 ∧ footMap (jet (F u 0) y.1, P u) ≠ 0 ∧
        (y.1 ≠ y.2 → chordMap (jet (F u 0) y.1, jet (F u 0) y.2) ≠ 0) := by
    refine isCompact_nearParameters.eventually_forall_of_forall_eventually ?_
    rintro ⟨s, s'⟩ ⟨-, hs⟩
    have q₁ : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1) := by fun_prop
    have q₂ : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2) := by fun_prop
    have c₁ := (hj'.comp q₁).sub (hP'.comp continuous_fst)
    have c₂ := hf.comp ((hj.comp q₁).prodMk (hP'.comp continuous_fst))
    refine ((c₁.tendsto (t, s, s')).eventually_ne (sub_ne_zero.2 (h₁ s))).and
      (((c₂.tendsto (t, s, s')).eventually_ne (h₃ s)).and ?_)
    by_cases hss : s = s'
    · subst hss
      filter_upwards [eventually_inner_ne_zero hF ((F t).deriv_ne_zero 0 s)] with z hz hne h0
      exact hz hne (congrArg Prod.fst h0)
    · have c₃ := hc.comp ((hj.comp q₁).prodMk (hj.comp q₂))
      exact ((c₃.tendsto (t, s, s')).eventually_ne
        (h₂ s s' fun h => hss (eq_of_abs_sub_le h hs))).mono fun z hz _ => hz
  filter_upwards [key] with u hu
  have hp (s : ℝ) (k : ℤ) : F u 0 (s + k * (2 * Real.pi)) = F u 0 s :=
    ((F u).periodic 0).int_mul k s
  refine hasMorseLinkChords_iff.2 ⟨fun s => ?_, fun s s' hne => ?_, fun s => ?_⟩
  · obtain ⟨k, -, hk, -⟩ := exists_near_parameters s s
    rw [← hp s k, ← sub_ne_zero]
    exact (hu (s + k * (2 * Real.pi), s + k * (2 * Real.pi)) ⟨hk, by simp [Real.pi_pos.le]⟩).1
  · obtain ⟨k, k', hk, hk'⟩ := exists_near_parameters s s'
    rw [← jet_add_int_mul (F u) s k, ← jet_add_int_mul (F u) s' k']
    refine (hu (s + k * (2 * Real.pi), s' + k' * (2 * Real.pi)) ⟨hk, hk'⟩).2.2 fun h => hne ?_
    rw [← hp s k, ← hp s' k']
    exact congrArg (F u 0) h
  · obtain ⟨k, -, hk, -⟩ := exists_near_parameters s s
    rw [← jet_add_int_mul (F u) s k]
    exact (hu (s + k * (2 * Real.pi), s + k * (2 * Real.pi)) ⟨hk, by simp [Real.pi_pos.le]⟩).2.1

end KnotContact

end
