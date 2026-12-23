/-
The substitution for chords of the strut plus terms of higher degree.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Jacobi.TwoLegged.HigherPart
import Canon.Lemmas.Jacobi.ChordSubstitution.Exists
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues

/-!
# The substitution of `s + γ` for chords

Let `γ` be a series of connected diagrams with two legs, all of degree at least two, and `s` the
strut.  The substitution of `s + γ` for chords exists, is the identity on the associated graded
space, and is the identity for `γ = 0`.  A two-legged series whose symmetrization is the anomaly
begins with the strut, so it is of this form.

## Main results

* `Jacobi.exists_substitution_openStrut_add`: the substitution with its properties.
* `Jacobi.component_one_eq_strut`: the series of the anomaly begins with the strut.
* `Jacobi.openStrut_add_higherPart`: a series that begins with the strut is `s + γ`.
-/

namespace Jacobi

open TangleSpace StatementNotions

variable {k : Type*} [Field k] [CharZero k]
  {β γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

variable (k) in
/-- The strut is a two-legged series. -/
theorem isTwoLegged_openStrut : IsTwoLegged k (openStrut k) := fun d => by
  rw [component_openStrut]
  split_ifs with h
  · subst h
    exact Submodule.subset_span ⟨SmallDiagram.strut, SmallDiagram.connected_strut, rfl, rfl, rfl⟩
  · exact zero_mem _

/-- The sum of two-legged series is two-legged. -/
theorem IsTwoLegged.add (hβ : IsTwoLegged k β) (hγ : IsTwoLegged k γ) : IsTwoLegged k (β + γ) :=
  fun d => by
    rw [map_add]
    exact add_mem (hβ d) (hγ d)

/-- A series without terms of degree at least two has the higher part zero. -/
theorem higherPart_eq_zero (hβ : IsTwoLegged k β)
    (h : ∀ i, 2 ≤ i → GradedCompletion.component _ i β = 0) : (higherPart k β hβ).1 = 0 :=
  GradedCompletion.ext fun i => by
    rw [component_higherPart, map_zero]
    split_ifs with hi
    exacts [h i hi, rfl]

/-- A two-legged series that begins with the strut is the strut plus its higher part. -/
theorem openStrut_add_higherPart (hβ : IsTwoLegged k β)
    (h1 : GradedCompletion.component _ 1 β = of k _ SmallDiagram.strut) :
    openStrut k + (higherPart k β hβ).1 = β :=
  GradedCompletion.ext fun d => by
    rw [map_add, component_openStrut, component_higherPart]
    rcases d with _ | _ | d
    · simp [hβ.component_zero]
    · simp [h1]
    · simp

/-- **The substitution of `s + γ` for chords** exists, is the identity on the associated graded
space, and is the identity for `γ = 0`. -/
theorem exists_substitution_openStrut_add
    (γ : {γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) //
      IsTwoLegged k γ ∧ γ ∈ GradedCompletion.degreeGE _ 2}) :
    ∃ Φ, IsPerChordSubstitution k (openStrut k + γ.1) Φ ∧
      (∀ N x, x ∈ GradedCompletion.degreeGE _ N → Φ x ∈ GradedCompletion.degreeGE _ N ∧
        GradedCompletion.component _ N (Φ x) = GradedCompletion.component _ N x) ∧
      (γ.1 = 0 → Φ = LinearMap.id) := by
  have h1 : GradedCompletion.component _ 1 (openStrut k + γ.1) = of k _ SmallDiagram.strut := by
    rw [map_add, component_openStrut, if_pos rfl,
      GradedCompletion.mem_degreeGE.mp γ.2.2 1 one_lt_two, add_zero]
  have h2 := (isTwoLegged_openStrut k).add γ.2.1
  obtain ⟨Φ, hΦ⟩ := exists_isPerChordSubstitution h2
  refine ⟨Φ, hΦ, fun N x hx => ⟨hΦ.1 N x hx, hΦ.component_eq_of_mem_degreeGE h2 h1 hx⟩, fun h => ?_⟩
  rw [h, add_zero] at hΦ
  exact hΦ.eq_id

variable (k) in
/-- The strut closed at its ends is the term of degree one of the anomaly. -/
theorem symmetrizationAt_strut [Algebra ℝ k] :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of k _ SmallDiagram.strut) = bottTaubesAnomalyTerm k 1 := by
  rw [bottTaubesAnomalyTerm_one, Diagram.closedClass,
    dif_pos (show Diagram.singleChord.IsLegLinked from fun v => v.elim0),
    symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩ _ SmallDiagram.strut le_rfl]
  exact (of_iso (SmallDiagram.iso_strut_of_card _ _ rfl rfl)).symm

/-- **A series whose symmetrization is the anomaly begins with the strut.** -/
theorem component_one_eq_strut [Algebra ℝ k]
    (h : completedSymmetrization k β = bottTaubesAnomaly k) :
    GradedCompletion.component _ 1 β = of k _ SmallDiagram.strut := by
  refine (symmetrizationAt_bijective_of_circle (k := k) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  have h1 := congrArg (GradedCompletion.component _ 1) h
  rw [completedSymmetrization, GradedCompletion.component_mapL] at h1
  refine h1.trans ((GradedCompletion.component_apply _ _).trans ?_)
  rw [bottTaubesAnomaly, PowerSeries.coeff_mk, symmetrizationAt_strut]

end Jacobi
