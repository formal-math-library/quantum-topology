/-
The generators of a capped piece.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based

/-!
# Generators of capped pieces

All crossings of a capped piece are crossings of the right diagram.  So its generators are the
generators of that diagram that occupy the arc of the piece.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_cappedGenerator_equiv`: the bijection, which keeps the
  points.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- A set of crossings of the right diagram is matched on a capped piece exactly when it is a
generator that occupies the arc. -/
theorem isMatched_right_image {x : Set H.Surface} (hx : x ⊆ crossings H) :
    IsMatched (fun k => range ((cappedBased L H i).lower k))
        (fun j => range ((cappedBased L H i).upper j)) (right L H '' x) ↔
      ∃ g : H.IsGenerator x, i ∈ H.occupied ⟨x, g⟩ := by
  classical
  have hd : ∀ y ∈ x, y ∉ H.endChart.symm '' ball 0 (1 / 2) := fun y hy =>
    notMem_disc H (crossings_notMem H (hx hy)) (ball_subset_ball (by norm_num))
  have hkey : ∀ (C : Set (GluedSurface L H)) (A : Set H.Surface),
      (∀ y ∈ x, (right L H y ∈ C ↔ y ∈ A)) →
      ((∃! p, p ∈ right L H '' x ∧ p ∈ C) ↔ ∃! y, y ∈ x ∧ y ∈ A) := by
    intro C A hA
    have := existsUnique_union_iff L H (x₁ := ∅) (empty_subset _) hx (A₁ := ∅) (C := C) (A₂ := A)
      (fun _ h => h.elim) hA
    simpa using this
  have halpha : ∀ a, ∀ y ∈ x, (right L H y ∈ range (lowerCircle L H (.inl (.inr a))) ↔
      y ∈ range (H.alpha a)) := fun a y hy =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (right L H).injOn (mem_piece' L H (notMem_disc H (alpha_notMem H a s)
      (ball_subset_ball (by norm_num)))) (mem_piece' L H (hd y hy)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (right L H) hs⟩⟩
  have hbeta : ∀ j, ∀ y ∈ x, (right L H y ∈ range (upperCircle L H (.inr j)) ↔
      y ∈ range (H.beta j)) := fun j y hy =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (right L H).injOn (mem_piece' L H (notMem_disc H (beta_notMem H j s)
      (ball_subset_ball (by norm_num)))) (mem_piece' L H (hd y hy)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (right L H) hs⟩⟩
  have harc : ∀ l, ∀ y ∈ x, (right L H y ∈ range (lowerCircle L H (.inr l)) ↔
      y ∈ range (H.arc l)) := by
    intro l y hy
    show right L H y ∈ range (gluedArcCircle L H l) ↔ _
    rw [range_gluedArcCircle]
    exact ⟨mem_arc_of_right L H (hd y hy),
      fun h => (mem_gluedArc_iff L H l _).2 (.inr (.inl ⟨y, ⟨h, hd y hy⟩, rfl⟩))⟩
  have hlow : ∀ k, (cappedBased L H i).lower k = lowerCircle L H (cappedIndex L H i k) :=
    fun _ => rfl
  constructor
  · rintro ⟨hsub, hlo, hup⟩
    have hi : ∃! y, y ∈ x ∧ y ∈ range (H.arc i) := by
      have := hlo (finSumFinEquiv (.inl 0))
      simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inl] at this
      exact (hkey _ _ (harc i)).1 this
    have hnone : ∀ l, l ≠ i → x ∩ range (H.arc l) = ∅ := fun l hl => by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hyl⟩ => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub ⟨y, hy, rfl⟩).1
      refine disjoint_left.1 ((lowerCircle_spec L H).2 (fun e => ?_)) ((harc l y hy).2 hyl) hk
      revert e
      simp only [cappedIndex]
      rcases finSumFinEquiv.symm k with u | a <;> simp [hl]
    refine ⟨⟨hx, fun j => ?_, fun a => ?_, fun l => ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.exists⟩⟩
    · exact (hkey _ _ (hbeta j)).1 (hup j)
    · have := hlo (finSumFinEquiv (.inr a))
      simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inr] at this
      exact (hkey _ _ (halpha a)).1 this
    · rcases eq_or_ne l i with rfl | hl
      · exact fun p hp q hq => hi.unique hp hq
      · simp [hnone l hl]
  · rintro ⟨g, hocc⟩
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied (⟨x, g⟩ : H.Generator))
    obtain rfl : i = l := by simpa [hl] using hocc
    refine ⟨?_, fun k => ?_, fun j => (hkey _ _ (hbeta j)).2 (g.2.1 j)⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases (hx hy).1.1 with (h | h) | h
        · exact absurd h (hx hy).1.2
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          refine mem_iUnion.2 ⟨finSumFinEquiv (.inr a), ?_⟩
          simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inr]
          exact (halpha a y hy).2 ha
        · obtain ⟨l', hl'⟩ := mem_iUnion.1 h
          have hmem : l' ∈ H.occupied ⟨x, g⟩ :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hl'⟩
          obtain rfl : l' = i := by simpa [hl] using hmem
          refine mem_iUnion.2 ⟨finSumFinEquiv (.inl 0), ?_⟩
          simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inl]
          exact (harc l' y hy).2 hl'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hx hy).2
        exact mem_iUnion.2 ⟨j, (hbeta j y hy).2 hj⟩
    · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
      simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply]
      rcases u with u | a
      · rw [Sum.elim_inl]
        refine (hkey _ _ (harc i)).2 ?_
        obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hocc).2
        exact ⟨y, hy, fun y' hy' => g.2.2.2 i hy' hy⟩
      · rw [Sum.elim_inr]
        exact (hkey _ _ (halpha a)).2 (g.2.2.1 a)

/-- **The generators of a capped piece** are the generators of the right diagram that occupy its
arc; a tuple of a generator runs over the points of this. -/
theorem exists_cappedGenerator_equiv :
    ∃ e : (cappedBased L H i).Generator ≃ {y : H.Generator // i ∈ H.occupied y},
      ∀ z t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' (e z).1.1 := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv (cappedBased L H i).lower_disjoint
    (cappedBased L H i).upper_disjoint
  let f : {y : H.Generator // i ∈ H.occupied y} → (cappedBased L H i).Generator := fun y =>
    e.symm ⟨right L H '' y.1.1,
      (isMatched_right_image L H i (generator_subset H y.1)).2 ⟨y.1.2, y.2⟩⟩
  have hsrc : ∀ y : H.Generator, y.1 ⊆ (right L H).source := fun y p hp => mem_piece' L H
    (notMem_disc H (crossings_notMem H (generator_subset H y hp)) (ball_subset_ball (by norm_num)))
  have hinj : Injective f := fun y y' h => Subtype.ext (Subtype.ext
    (((right L H).injOn.image_eq_image_iff (hsrc y.1) (hsrc y'.1)).1
      (congrArg Subtype.val (e.symm.injective h))))
  have hsurj : Surjective f := fun z => by
    set X : Set (GluedSurface L H) := (e z).1
    have hm := (e z).2
    set x := crossings H ∩ right L H ⁻¹' X
    have hX : right L H '' x = X := by
      refine subset_antisymm (image_subset_iff.2 inter_subset_right) fun p hp => ?_
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hm.1 hp).2
      have hd := notMem_disc H (beta_notMem H j s)
        (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hm.1 hp).1
      refine ⟨H.beta j s, ⟨⟨⟨(right_mem_lower_iff L H hd).1 (mem_iUnion.2 ⟨_, hk⟩), fun h => ?_⟩,
        mem_iUnion.2 ⟨j, s, rfl⟩⟩, hp⟩, rfl⟩
      exact hd (h.symm ▸ puncture_mem H (by norm_num))
    obtain ⟨g, hocc⟩ := (isMatched_right_image L H i inter_subset_left).1
      (by rw [show right L H '' x = (e z).1 from hX]; exact hm)
    exact ⟨⟨⟨x, g⟩, hocc⟩, e.injective ((e.apply_symm_apply _).trans (Subtype.ext hX))⟩
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, fun z t ht => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj z
  rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm (f y) = y from
    Equiv.ofBijective_symm_apply_apply f ⟨hinj, hsurj⟩ y]
  exact (he _ t ht).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))

end FloerTheory.BorderedUniqueness.Cap

end
