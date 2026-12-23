/-
The substitution of a two-legged series for chords exists, is unique and is unipotent.
-/
import Canon.Lemmas.Jacobi.ChordDegreeSpan
import Canon.Lemmas.Jacobi.EdgeSubstitution.Chords
import Canon.Lemmas.Jacobi.EdgeSubstitution.Completed

/-!
# Existence and uniqueness of the substitution for chords

A two-legged series that is put into the edges of diagrams on the circle is substituted for the
chords of chord diagrams.  A substitution is determined by the chord diagrams.  That of `r s + ⋯`,
`s` the strut, multiplies the first term of a series by a power of `r`, and so is bijective if `r`
is not zero.

## Main statements

* `Jacobi.exists_isPerChordSubstitution`
* `Jacobi.IsPerChordSubstitution.unique`
* `Jacobi.IsPerChordSubstitution.bijective`, `Jacobi.IsPerChordSubstitution.eq_id`
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram ChordDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} (hβ : IsTwoLegged k β)

/-- The series `β` put into the edges of diagrams on the circle, on the completed space. -/
def closedEdgeMap : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  ofParts (insertEdgesPart hβ fun _ => by simp)

/-- **The series in the edges of closed diagrams is substituted for chords.** -/
theorem isPerChordSubstitution_closedEdgeMap : IsPerChordSubstitution k β (closedEdgeMap hβ) := by
  refine ⟨fun N x hx => ofParts_mem_degreeGE _ hx, fun n c h x hx hx0 N => ?_⟩
  obtain ⟨e, he, hD⟩ := exists_chordsOf k h
  rw [closedEdgeMap, component_ofParts]
  by_cases hN : n ≤ N
  · rw [Finset.sum_eq_single n (fun d _ hd => by rw [hx0 d hd, map_zero]; rfl)
      (fun hn => absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hN)) hn), hx, hD]
    exact (insertEdges_of k β N _ _).trans (edgeInserted_chordsOf e k β he N)
  · rw [substitutedChords_of_lt hβ.component_zero c (not_le.mp hN)]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hx0 d (by rw [Finset.mem_range] at hd; omega), map_zero]
    rfl

include hβ in
/-- **The substitution exists.** -/
theorem exists_isPerChordSubstitution : ∃ Φ, IsPerChordSubstitution k β Φ :=
  ⟨_, isPerChordSubstitution_closedEdgeMap hβ⟩

/-- A term of a difference in the completion. -/
theorem component_sub_completion (N : ℕ)
    (x y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) :
    GradedCompletion.component _ N (x - y) =
      GradedCompletion.component _ N x - GradedCompletion.component _ N y :=
  LinearMap.map_sub _ x y

/-- The image of a difference in the completion. -/
theorem map_sub_completion
    (Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)))
    (x y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) :
    Φ (x - y) = Φ x - Φ y := by
  have h : Φ (x - y) + Φ y = Φ x := by
    rw [← Φ.map_add]
    exact congrArg Φ (Subtype.ext (sub_add_cancel x.1 y.1))
  exact Subtype.ext (eq_sub_of_add_eq (congrArg Subtype.val h))

namespace IsPerChordSubstitution

variable {Φ Φ' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
  GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}

omit hβ in
/-- **The substitution is unique.** -/
theorem unique (h : IsPerChordSubstitution k β Φ) (h' : IsPerChordSubstitution k β Φ') :
    Φ' = Φ := by
  refine linearMap_ext (fun N => ⟨N, h'.1 N⟩) (fun N => ⟨N, h.1 N⟩) fun d a => ?_
  obtain ⟨a, ha⟩ := a
  suffices ∃ ha', Φ' (ofHomogeneous _ d ⟨a, ha'⟩) = Φ (ofHomogeneous _ d ⟨a, ha'⟩) from this.2
  refine Submodule.span_induction (p := fun a _ => ∃ ha', Φ' (ofHomogeneous _ d ⟨a, ha'⟩) =
    Φ (ofHomogeneous _ d ⟨a, ha'⟩)) ?_ ?_ ?_ ?_ (degreePart_le_span_ofChordDiagram k d ha)
  · rintro _ ⟨⟨D, hD⟩, rfl⟩
    obtain ⟨c, hc, hmk⟩ := exists_word_order D
    subst hD
    refine ⟨Submodule.subset_span ⟨_, degree_ofChordDiagram_eq_order D, rfl⟩,
      GradedCompletion.ext fun N => ?_⟩
    have hx := fun ha' => (component_ofHomogeneous_self (𝒜 := degreePart k
      (fun _ : Unit => SiteKind.circle)) D.order ⟨of k _ (ofChordDiagram D), ha'⟩).trans
        ((ofChordSpace_of k D).symm.trans (by rw [← hmk]))
    have hx' := fun (a : degreePart k (fun _ : Unit => SiteKind.circle) D.order) e
      (he : e ≠ D.order) => (component_ofHomogeneous D.order e a).trans (if_neg he)
    exact (h'.2 _ c hc _ (hx _) (hx' _) N).trans (h.2 _ c hc _ (hx _) (hx' _) N).symm
  · exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : degreePart k _ d) = 0 from rfl,
      map_zero, map_zero, map_zero]⟩
  · rintro x y _ _ ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    rw [show (⟨x + y, add_mem hx hy⟩ : degreePart k _ d) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      map_add, map_add, map_add, ex, ey]
  · rintro r x _ ⟨hx, ex⟩
    refine ⟨Submodule.smul_mem _ r hx, ?_⟩
    rw [show (⟨r • x, Submodule.smul_mem _ r hx⟩ : degreePart k _ d) = r • ⟨x, hx⟩ from rfl,
      map_smul, map_smul, map_smul, ex]

omit hβ in
/-- The substitution of the strut is the identity. -/
theorem eq_id (h : IsPerChordSubstitution k (openStrut k) Φ) : Φ = LinearMap.id :=
  unique (isPerChordSubstitution_id k) h

section

variable (h : IsPerChordSubstitution k β Φ) (h0 : component _ 0 β = 0) {r : k}
  (h1 : component _ 1 β = r • of k _ SmallDiagram.strut)

include h h0 h1

/-- On the associated graded space the substitution of `r s + ⋯` is the power of `r`. -/
theorem component_of_mem_degreeGE {N : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hx : x ∈ degreeGE _ N) : component _ N (Φ x) = r ^ N • component _ N x := by
  have key : ∀ a : degreePart k (fun _ : Unit => SiteKind.circle) N,
      component _ N (Φ (ofHomogeneous _ N a)) = r ^ N • (a : ClosedSpace k) := by
    rintro ⟨a, ha⟩
    suffices ∃ ha', component _ N (Φ (ofHomogeneous _ N ⟨a, ha'⟩)) = r ^ N • a from this.2
    refine Submodule.span_induction (p := fun a _ => ∃ ha', component _ N
      (Φ (ofHomogeneous _ N ⟨a, ha'⟩)) = r ^ N • a) ?_ ?_ ?_ ?_
      (degreePart_le_span_ofChordDiagram k N ha)
    · rintro _ ⟨⟨D, hD⟩, rfl⟩
      obtain ⟨c, hc, hmk⟩ := exists_word_order D
      subst hD
      refine ⟨Submodule.subset_span ⟨_, degree_ofChordDiagram_eq_order D, rfl⟩, ?_⟩
      rw [h.2 _ c hc _ (by
          rw [component_ofHomogeneous_self, hmk]
          exact (ofChordSpace_of k D).symm)
        (fun e he => by rw [component_ofHomogeneous, if_neg he]) D.order,
        substitutedChords_self h0 c h1 hc, hmk]
      exact congrArg _ (ofChordSpace_of k D)
    · exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : degreePart k _ N) = 0 from rfl,
        map_zero, map_zero, map_zero, smul_zero]⟩
    · rintro x y _ _ ⟨hx', ex⟩ ⟨hy, ey⟩
      refine ⟨add_mem hx' hy, ?_⟩
      rw [show (⟨x + y, add_mem hx' hy⟩ : degreePart k _ N) = ⟨x, hx'⟩ + ⟨y, hy⟩ from rfl,
        map_add, map_add, map_add, ex, ey, smul_add]
    · rintro t x _ ⟨hx', ex⟩
      refine ⟨Submodule.smul_mem _ t hx', ?_⟩
      rw [show (⟨t • x, Submodule.smul_mem _ t hx'⟩ : degreePart k _ N) = t • ⟨x, hx'⟩ from rfl,
        map_smul, map_smul, map_smul, ex, smul_comm]
  have hd : x - ofHomogeneous _ N ⟨component _ N x, component_mem N x⟩ ∈ degreeGE _ (N + 1) := by
    refine mem_degreeGE.mpr fun e he => ?_
    rw [component_sub_completion, component_ofHomogeneous]
    split_ifs with he'
    · subst he'
      exact sub_self _
    · rw [mem_degreeGE.mp hx e (by omega), sub_zero]
  have e1 := mem_degreeGE.mp (h.1 _ _ hd) N N.lt_succ_self
  rw [map_sub_completion Φ, component_sub_completion, sub_eq_zero] at e1
  rw [e1, key]

/-- **The substitution of `r s + ⋯` is bijective** if `r` is not zero. -/
theorem bijective (hr : r ≠ 0) : Function.Bijective Φ :=
  bijective_of_component _ (fun N => Units.mk0 (r ^ N) (pow_ne_zero N hr)) h.1
    fun _ _ hx => component_of_mem_degreeGE h h0 h1 hx

end

/-- The substitution of a two-legged series `s + ⋯` is the identity on the associated graded
space. -/
theorem component_eq_of_mem_degreeGE (h : IsPerChordSubstitution k β Φ) (hβ : IsTwoLegged k β)
    (h1 : component _ 1 β = of k _ SmallDiagram.strut) {N : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hx : x ∈ degreeGE _ N) : component _ N (Φ x) = component _ N x := by
  rw [component_of_mem_degreeGE h hβ.component_zero (h1.trans (one_smul k _).symm) hx, one_pow,
    one_smul]

end IsPerChordSubstitution

end Jacobi

end
