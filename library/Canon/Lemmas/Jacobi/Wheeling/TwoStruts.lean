import Canon.Lemmas.Jacobi.Wheeling.WheelsCabling
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# The wheeling map on two struts

The first case in which the wheeling map `∂_Ω` is not the identity, and the example by which one
checks that `χ ∘ ∂_Ω` is multiplicative where the symmetrization map `χ` alone is not. The
disjoint union of two struts is the open diagram with two chords `P`; the wheeling map sends it
to `P + w₂ / 6`, where `w₂` is the wheel with two spokes; on a circle the symmetrization of `P`
is `(2 / 3) P + (1 / 3) X`, with `X` the two crossing chords, and that of `w₂` is `2 (P - X)`.
Hence `χ (∂_Ω P) = P`, the connected sum of two chords.

## Main statements

* `Jacobi.wheelingMap_of_parallelChords`: `∂_Ω P = P + w₂ / 6`.
* `Jacobi.wheelingMap_wheel_two`: `∂_Ω w₂ = w₂`.
* `Jacobi.symmetrizationAt_of_parallelChords`: `χ P = (2 / 3) P + (1 / 3) X`.
* `Jacobi.symmetrizationAt_wheel_two`: `χ w₂ = 2 (P - X)`.
* `Jacobi.symmetrizationAt_wheelingMap_of_parallelChords`: `χ (∂_Ω P) = P`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram GradedCompletion

/-- Two struts side by side are the diagram with the two chords `0 — 1` and `2 — 3`, whatever
the kind of the site. -/
theorem SmallDiagram.iso_parallelChords_unionAt (κ : Unit → SiteKind) :
    Iso κ parallelChords (unionAt () strut strut) := by
  refine ⟨(Equiv.sumEmpty Empty Empty).symm, (finSumFinEquiv (m := 2) (n := 2)).symm, ?_,
    fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l | l
    · exact v.elim
    · exact v.elim
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
  · have h : (unionAt () strut strut).legs s
        = (parallelChords.legs s).map (finSumFinEquiv (m := 2) (n := 2)).symm := rfl
    rw [h]
    cases κ s
    · rfl
    · exact List.IsRotated.refl _
    · exact List.Perm.refl _
    · exact List.Perm.refl _

variable (k : Type*) [Field k] [CharZero k]

/-- In the algebra of open diagrams the square of the strut is the diagram with two chords. -/
theorem OpenSpace.of_strut_mul_of_strut :
    (of k _ strut : OpenSpace k) * of k _ strut = of k _ parallelChords := by
  rw [OpenSpace.of_mul_of]
  exact of_iso (k := k) (iso_parallelChords_unionAt _)

/-- In the algebra of diagrams on a circle the square of the chord is the diagram with two
chords side by side. -/
theorem ClosedSpace.of_strut_mul_of_strut :
    (of k _ strut : ClosedSpace k) * of k _ strut = of k _ parallelChords := by
  rw [ClosedSpace.of_mul_of]
  exact of_iso (k := k) (iso_parallelChords_unionAt _)

/-- The term of degree two of the wheels element is `b₂ w₂ = w₂ / 48`. -/
theorem component_two_wheelsElement :
    component _ 2 (wheelsElement k) = (1 / 48 : k) • wheel k 2 := by
  rw [wheelsElement, component_two_exp]
  · simp [component_apply, modifiedBernoulli_one, modifiedBernoulli_two]
  · simp [component_apply, modifiedBernoulli_zero]

/-- The wheeling map on two struts: `∂_Ω P = P + w₂ / 6`. The term `b₂ w₂` of the wheels
element can be glued to one leg of each strut in eight ways. -/
theorem wheelingMap_of_parallelChords :
    wheelingMap k () (Or.inl rfl) (of k _ parallelChords)
      = of k (fun _ : Unit => SiteKind.asterisk) parallelChords + (1 / 6 : k) • wheel k 2 := by
  have h := wheelingMap_strut_pow (k := k) 2
  rw [pow_two, OpenSpace.of_strut_mul_of_strut, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, component_zero_wheelsElement, component_one_wheelsElement,
    component_two_wheelsElement] at h
  rw [h]
  simp only [Nat.choose_zero_right, pow_zero, Nat.factorial_zero, mul_one, Nat.cast_one, one_smul,
    Nat.sub_zero, pow_two, OpenSpace.of_strut_mul_of_strut, mul_zero, smul_zero, add_zero,
    Nat.choose_self, Nat.sub_self, one_mul, Nat.factorial_two]
  rw [smul_smul]
  norm_num

/-- The wheeling map fixes the wheel with two spokes: gluing the term `b₂ w₂` of the wheels
element into both of its legs leaves no leg. -/
theorem wheelingMap_wheel_two : wheelingMap k () (Or.inl rfl) (wheel k 2) = wheel k 2 := by
  have hn : (wheelDiagram 2).numLegs () = 2 := rfl
  have h2 : diffOp k () (Or.inl rfl) (component _ 2 (wheelsElement k))
      (of k (fun _ : Unit => SiteKind.asterisk) (wheelDiagram 2)) = 0 := by
    have key := OpenSpace.balancedPart_le_comap
      ((diffOp k () (Or.inl rfl)).flip
        (of k (fun _ : Unit => SiteKind.asterisk) (wheelDiagram 2))) ⊥ 2
      (fun C hV hL => by
        rw [LinearMap.flip_apply, diffOp_of_of, Submodule.mem_bot]
        have hne : Nonempty (C.V ⊕ (wheelDiagram 2).V) :=
          ⟨Sum.inl (Fintype.card_pos_iff.mp (by omega)).some⟩
        refine TangleDiagram.diffOp_eq_zero_of_card_le C (wheelDiagram 2) k _ () ?_
        rw [hL]
        exact (Fintype.card_fin 2).le)
    exact (Submodule.mem_bot k).mp (key (component_wheelsElement_mem_balancedPart k 2))
  rw [wheel, wheelingMap_of, hn, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, component_zero_wheelsElement, component_one_wheelsElement,
    diffOp_one_eq_id, LinearMap.id_apply, map_zero, LinearMap.zero_apply, h2, add_zero, add_zero]

/-- The symmetrization of two struts onto a circle: of the twenty-four orders of the four legs,
sixteen give two chords side by side and eight give two crossing chords. -/
theorem symmetrizationAt_of_parallelChords :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of k _ parallelChords)
      = (2 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
        + (1 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) crossedChords := by
  have h1 : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of k _ parallelChords)
      = orderingSum (fun _ : Unit => SiteKind.circle) () (fun n => ((n.factorial : k))⁻¹)
          parallelChords :=
    lift_of _ _ _ _ _ _ parallelChords
  rw [h1, orderingSum_parallelChords, smul_add, ← Nat.cast_smul_eq_nsmul k,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- The symmetrization of the wheel with two spokes onto a circle is twice the difference of
two chords side by side and two crossing chords. -/
theorem symmetrizationAt_wheel_two :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) (wheel k 2)
      = (2 : k) • (of k (fun _ : Unit => SiteKind.circle) parallelChords
          - of k (fun _ : Unit => SiteKind.circle) crossedChords) := by
  rw [wheel, symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩ _ (wheelDiagram 2) le_rfl,
    of_wheelDiagram_two, ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat]

/-- The wheeling map followed by the symmetrization map sends two struts to two chords side by
side on the circle, the connected sum of two chords. -/
theorem symmetrizationAt_wheelingMap_of_parallelChords :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) (of k _ parallelChords))
      = of k (fun _ : Unit => SiteKind.circle) parallelChords := by
  rw [wheelingMap_of_parallelChords, map_add, map_smul, symmetrizationAt_of_parallelChords,
    symmetrizationAt_wheel_two]
  module

end Jacobi

end
