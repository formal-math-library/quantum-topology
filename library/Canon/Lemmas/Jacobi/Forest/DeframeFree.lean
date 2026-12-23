import Canon.Lemmas.Jacobi.Forest.DeframeStar
import Canon.Lemmas.Jacobi.Forest.StrutCommutator

/-!
# The deframing of the diagrams with free legs

The deframing of the diagrams on `m` strands is carried to the diagrams with free legs of `m`
colours by the symmetrization map. The resulting operator respects the span of the diagrams with
a cycle, and it sends a diagram one of whose components is a strut with both legs of one colour
to a combination of diagrams with more trivalent vertices: on the strands such a diagram is,
up to diagrams with more trivalent vertices, a product with an isolated chord, which the
deframing kills.

## Main definitions and results

* `Jacobi.TangleSpace.deframe_mem_cyclePart`: the deframing respects the span of the diagrams
  with a cycle.
* `Jacobi.TangleSpace.deframe_mem_span_le_card_V`: the deframing respects the span of the
  diagrams with at least `v` trivalent vertices.
* `Jacobi.Forest.deframeFree k m`: the deframing of the diagrams with free legs of `m` colours.
* `Jacobi.Forest.deframeFree_mem_cyclePart`: it respects the span of the diagrams with a cycle.
* `Jacobi.Forest.deframeFree_of_stack_strandChord`: its value on a diagram with a strut with
  both legs of one colour among its components is a combination of diagrams with more trivalent
  vertices.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram TangleSpace

namespace TangleSpace

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] [Fintype S]

/-- The deframing respects the span of the diagrams with a cycle. -/
theorem deframe_mem_cyclePart {A : Set S} {x : TangleSpace k (fun _ : S => SiteKind.interval)}
    (hx : x ∈ cyclePart k (fun _ : S => SiteKind.interval)) :
    deframe k A x ∈ cyclePart k (fun _ : S => SiteKind.interval) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    refine deframe_of_mem k (cyclePart k _) (fun s _ x hx => ?_) D fun c h hP =>
      Submodule.subset_span ⟨_, D.hasCycle_part_one_of_isSelfChords h hP hD, rfl⟩
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨E, hE, rfl⟩ := hz
      rw [of_mul_of_eq_of_stack]
      exact Submodule.subset_span ⟨_, Diagram.HasCycle.sum_inr _ hE, rfl⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ha
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- The deframing respects the span of the diagrams with at least `v` trivalent vertices. -/
theorem deframe_mem_span_le_card_V {A : Set S} (v : ℕ)
    {x : TangleSpace k (fun _ : S => SiteKind.interval)}
    (hx : x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, v ≤ Fintype.card D.V ∧ x = of k _ D}) :
    deframe k A x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, v ≤ Fintype.card D.V ∧ x = of k _ D} := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    refine deframe_of_mem k _ (fun s _ x hx => ?_) D fun c h hP => ?_
    · induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨E, hE, rfl⟩ := hz
        rw [of_mul_of_eq_of_stack]
        exact Submodule.subset_span ⟨_, hE.trans (Fintype.card_le_of_injective
          (Sum.inr : E.V → ((strandChord s s).stack E).V) Sum.inr_injective), rfl⟩
      | zero =>
        rw [mul_zero]
        exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ r ha
    · have hw : ∀ w : D.V, c (Sum.inl w) = 1 := fun w => by
        rcases Fin.exists_fin_two.mp ⟨c (Sum.inl w), rfl⟩ with h0 | h1
        · exact (hP.1.false ⟨w, h0⟩).elim
        · exact h1
      exact Submodule.subset_span ⟨_, hD.trans (Fintype.card_le_of_injective
        (fun w => (⟨w, hw w⟩ : (D.part c h 1).V)) fun a b hab => congrArg Subtype.val hab), rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

end TangleSpace

namespace Forest

variable (k : Type*) [Field k] [CharZero k] (m : ℕ)

/-- The deframing of the Jacobi diagrams with free legs of `m` colours: the deframing of the
diagrams on `m` strands, at all strands, carried over by the symmetrization map. -/
def deframeFree : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) :=
  (strandSymm k m).symm.toLinearMap ∘ₗ deframe k Set.univ ∘ₗ (strandSymm k m).toLinearMap

variable {k m}

/-- The deframing of an element of the space of diagrams with free legs: its image under the
symmetrization map is deframed at all strands and carried back. -/
theorem deframeFree_apply (x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :
    deframeFree k m x = (strandSymm k m).symm (deframe k Set.univ (strandSymm k m x)) :=
  rfl

/-- The symmetrization map carries an element fixed by the deframing of the diagrams on the
strands to an element fixed by the deframing of the diagrams with free legs. -/
theorem deframeFree_eq_self_of_deframe_strandSymm
    {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : deframe k Set.univ (strandSymm k m x) = strandSymm k m x) : deframeFree k m x = x := by
  rw [deframeFree_apply, hx, LinearEquiv.symm_apply_apply]

/-- The deframing of the diagrams with free legs respects the span of the diagrams with a
cycle. -/
theorem deframeFree_mem_cyclePart {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :
    deframeFree k m x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
  have h1 : strandSymm k m x ∈ cyclePart k (fun _ : Fin m => SiteKind.interval) :=
    symmetrization_mem_cyclePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) hx
  exact symmetrizationEquiv_symm_mem_cyclePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ => by simp)
    (deframe_mem_cyclePart h1)

/-- The deframing of a diagram with free legs one of whose components is a strut with both legs
of the colour `j` is a combination of diagrams with more trivalent vertices. -/
theorem deframeFree_of_stack_strandChord (j : Fin m) (E : TangleDiagram (Fin m)) :
    deframeFree k m (of k _ ((strandChord j j).stack E)) ∈ Submodule.span k
      {x | ∃ D' : TangleDiagram (Fin m),
        Fintype.card ((strandChord j j).stack E).V < Fintype.card D'.V ∧ x = of k _ D'} := by
  set D := (strandChord j j).stack E with hD
  set v := Fintype.card D.V with hv
  -- the inverse of the symmetrization map, modulo diagrams with more vertices
  have hfuse : ∀ (D' : TangleDiagram (Fin m)) (p q : D'.L) (hpq : p ≠ q),
      Fintype.card (D'.fuse p q hpq).V = Fintype.card D'.V + 1 :=
    fun D' p q hpq => Fintype.card_option
  have h1 : (strandSymm k m).symm (of k _ D) - of k _ D ∈ Submodule.span k
      {x | ∃ D' : TangleDiagram (Fin m), v < Fintype.card D'.V ∧ x = of k _ D'} := by
    have h2 := symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := k)
      (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (fun _ => by simp)
      (P := fun D' : TangleDiagram (Fin m) => v ≤ Fintype.card D'.V)
      (fun D' s p q hpq hD' _ _ _ => by rw [hfuse]; omega) (D := D) le_rfl
    refine (Submodule.span_mono ?_ : fusionSpan k _ (List.finRange m)
      (fun D' : TangleDiagram (Fin m) => v ≤ Fintype.card D'.V) ≤ _) h2
    rintro _ ⟨D', s, p, q, hpq, hD', -, -, -, rfl⟩
    exact ⟨_, by rw [hfuse]; omega, rfl⟩
  -- its image under the symmetrization map
  have h3 : of k _ D - strandSymm k m (of k _ D) ∈ Submodule.span k
      {x | ∃ D' : TangleDiagram (Fin m), v + 1 ≤ Fintype.card D'.V ∧ x = of k _ D'} := by
    have h4 := symmetrization_mem_span (k := k) (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      (P := fun D' : TangleDiagram (Fin m) => v < Fintype.card D'.V)
      (fun D' s l hD' _ => hD') h1
    rw [map_sub] at h4
    have e : symmetrization k (List.finRange m) _ _ (List.nodup_finRange m)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
        ((strandSymm k m).symm (of k (fun _ : Fin m => SiteKind.interval) D)) = of k _ D :=
      (strandSymm k m).apply_symm_apply _
    rw [e] at h4
    exact h4
  -- the deframing kills the diagram on the strands
  have h5 : deframe k Set.univ (of k (fun _ : Fin m => SiteKind.interval) D) = 0 := by
    rw [hD, ← of_mul_of_eq_of_stack]
    exact deframe_strandChord_mul k (Set.mem_univ j) _
  have h6 := deframe_mem_span_le_card_V (A := Set.univ) (v + 1) h3
  rw [map_sub, h5, zero_sub] at h6
  have h7 := symmetrizationEquiv_symm_mem_span (k := k)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ => by simp)
    (P := fun D' : TangleDiagram (Fin m) => v + 1 ≤ Fintype.card D'.V)
    (fun D' s p q hpq hD' _ _ _ => by rw [hfuse]; omega) h6
  rw [map_neg] at h7
  have h8 := Submodule.neg_mem _ h7
  rw [neg_neg] at h8
  exact h8

end Forest

end Jacobi

end
