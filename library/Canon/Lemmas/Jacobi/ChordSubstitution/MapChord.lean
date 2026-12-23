/-
The image of one chord under the substitution of a two-legged series for chords.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Exists
import Canon.Lemmas.Jacobi.ChordSubstitution.UnknotCrossing
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Symmetrization

/-!
# The image of one chord

The substitution of a two-legged series sends the circle with one chord to the symmetrization of the
series: two points on a circle have one cyclic order.

## Main results

* `Jacobi.substitutedChords_chord`
* `Jacobi.IsPerChordSubstitution.map_closedOfStrand_chord`
-/

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- A diagram with two legs glued into the frame of one chord is twice the diagram closed at its
legs. -/
theorem frameGluing_oneChord (D : TangleDiagram Unit) (hD : Fintype.card D.L = 2) :
    frameGluing k (fun _ : Fin (2 * 1) => (0 : Fin 1)) (atChord k 0 (of k _ D)) =
      (2 : k) • symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of k _ D) := by
  classical
  set E := D.colourLegs (0 : Colour 1)
  rw [atChord_of, frameGluing_of k _ _ hD, Finset.filter_true_of_mem fun _ _ _ _ _ =>
    Subsingleton.elim _ _]
  have hclose : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) (of k _ D) =
      of k (fun _ : Unit => SiteKind.circle) D := by
    rw [symmetrizationAt]
    refine (lift_of _ _ _ _ _ _ D).trans ?_
    show orderingSum (fun _ : Unit => SiteKind.circle) () (fun n => ((n.factorial : k))⁻¹) D = _
    rw [orderingSum_of_numLegs_le_two _ rfl D (by rw [numLegs_unit, hD]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
  have hterm : ∀ b : E.L ≃ Fin (2 * 1), of k (fun _ : Unit => SiteKind.circle)
      (E.forgetColours.setLegs () (List.ofFn b.symm)) = of k _ D := by
    intro b
    have hperm : (List.ofFn b.symm).Perm (D.legs ()) :=
      (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 b.symm.injective) (D.legs_nodup ())).2
        fun l => ⟨fun _ => D.mem_legs_unit l, fun _ => List.mem_ofFn.2 ⟨b l, b.symm_apply_apply l⟩⟩
    refine Eq.trans ?_ (of_iso (Iso.setLegs_of_isRotated D rfl hperm
      (isRotated_of_perm_of_length_le_two hperm (by
        rw [show (D.legs ()).length = 2 from (D.numLegs_unit).trans hD]))))
    have hperm' : (List.ofFn b.symm).Perm (E.forgetColours.legs ()) :=
      (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 b.symm.injective)
        (E.forgetColours.legs_nodup ())).2 fun l => ⟨fun _ => E.forgetColours.mem_legs_unit l,
          fun _ => List.mem_ofFn.2 ⟨b l, b.symm_apply_apply l⟩⟩
    refine of_iso ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u => ?_⟩
    obtain ⟨⟩ := u
    refine SiteKind.SameLegs.of_eq _ ?_
    exact (setLegs_legs_self _ hperm').trans ((List.map_id _).trans
      (setLegs_legs_self D hperm)).symm
  rw [hclose, Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (α := E.L) (Fintype.equivFinOfCardEq hD), show Fintype.card E.L = 2 from hD,
    Nat.factorial_two, ← Nat.cast_smul_eq_nsmul k, Nat.cast_two]

variable {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- On one chord the substitution gives the series closed at its legs. -/
theorem substitutedChords_chord (hβ : IsTwoLegged k β) (N : ℕ) :
    substitutedChords k β (fun _ : Fin (2 * 1) => (0 : Fin 1)) N =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (component _ N β) := by
  have key : ∀ y ∈ Submodule.span k {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
      Fintype.card D.L = 2 ∧ D.degree = N ∧ y = of k (fun _ : Unit => SiteKind.asterisk) D},
      frameGluing k (fun _ : Fin (2 * 1) => (0 : Fin 1)) (atChord k 0 y) =
        (2 : k) • symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, -, hD, -, rfl⟩ := hy
      exact frameGluing_oneChord D hD
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz, smul_add]
    | smul r y _ hy => rw [map_smul, map_smul, map_smul, hy, smul_comm]
  rw [substitutedChords, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton, List.ofFn_succ,
    List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero, pow_one, key _ (hβ N),
    inv_smul_smul₀ (two_ne_zero' k)]

/-- **The image of one chord.**  The substitution of a two-legged series sends the circle with one
chord to the symmetrization of the series. -/
theorem IsPerChordSubstitution.map_closedOfStrand_chord (hβ : IsTwoLegged k β)
    {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hΦ : IsPerChordSubstitution k β Φ) :
    Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))) =
      completedSymmetrization k β := by
  classical
  have hcode : ChordDiagram.IsCode fun _ : Fin 1 =>
      List.ofFn fun p : Fin (2 * 1) => ((0 : Fin 1) : ℕ) := by decide
  set x := closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)) with hx
  have hcomp : ∀ d, component _ d x = if d = 1 then ofChordSpace k
      (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ hcode)) else 0 := by
    intro d
    rw [hx, component_closedOfStrand]
    unfold ofDiagram
    rw [component_ofHomogeneous]
    simp only [StrandChord.Diagram.degree_chord]
    split_ifs
    · rw [ChordAlgebra.closure_of k (fun s => by simp [Fin.fin_one_eq_zero s])]
      refine congrArg (fun D => ofChordSpace k (ChordDiagram.Space.of k D)) ?_
      congr 1
      funext i
      rw [StrandChord.Diagram.closureWord_chord_diag]
      rfl
    · rw [map_zero, map_zero]
  refine GradedCompletion.ext fun N => ?_
  rw [hΦ.2 1 (fun _ => 0) hcode x (by rw [hcomp, if_pos rfl])
      (fun d hd => by rw [hcomp, if_neg hd]) N, substitutedChords_chord hβ,
    completedSymmetrization, component_mapL]

end Jacobi

end
