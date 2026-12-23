/-
The linking matrix of a braid word and the linking numbers of its closed braid.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.PresentsLinking
import Canon.Lemmas.ReshetikhinTuraev.ClosureDiagramLinking

/-!
# The linking matrix of a braid word and the linking numbers of its closed braid

The linking matrix `ReshetikhinTuraev.linkingMatrix w` is read off a braid word.  The word also
has a closed braid in `ℝ³` (`Braid.IsClosedBraidFrom`), a link whose components have Gauss
linking numbers `Knot.Link.linkingNumber`.  This file shows that the entries of the matrix off
the diagonal are these linking numbers.

## Main results

* `ReshetikhinTuraev.linkingMatrix_of_forall_ne`: the row of a strand that no letter touches
  vanishes.
* `ReshetikhinTuraev.linkingNumber_eq_linkingMatrix`: the linking number of two different
  components of the closed braid of a word is the entry of the linking matrix of the word at
  the cycles of their base slots.
-/

open scoped Manifold

namespace FurtherProofs.RationalSurgery.ReshetikhinTuraev

open _root_.ReshetikhinTuraev
open FurtherProofs.RationalSurgery
open Equiv Braid

variable {n m : ℕ}

/-! ### A strand that no letter touches -/

/-- A strand that no letter touches stays in its position. -/
theorem startOf_eq_self_iff (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) (j : ℕ) (q : Fin n) :
    p = startOf w j q ↔ p = q := by
  have hfix : strandPerm (w.take j) p = p :=
    strandPerm_apply_of_forall_ne (w.take j) fun a ha => hp a (List.mem_of_mem_take ha)
  unfold startOf
  constructor
  · intro h
    have hq : strandPerm (w.take j) p = q := by rw [h, Equiv.apply_symm_apply]
    exact hfix.symm.trans hq
  · intro h
    rw [← h, Equiv.eq_symm_apply, hfix]

/-- A strand that no letter touches crosses no strand. -/
theorem crossing_of_forall_ne (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) (b : Fin n) :
    crossing w p b = 0 := by
  rw [crossing, crossingAux_eq_sum]
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  have hj := hp _ (List.get_mem w j)
  simp only [Perm.one_apply]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hj.1 (congrArg Fin.val ((startOf_eq_self_iff w hp j.val _).1 h1))
  · exact hj.2 (congrArg Fin.val ((startOf_eq_self_iff w hp j.val _).1 h1))

/-- The row of the linking matrix at a strand that no letter touches vanishes: the strand
closes to an unknotted component with framing `0` that is not linked with the others. -/
theorem linkingMatrix_of_forall_ne (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) (c : Component w) :
    linkingMatrix w (Component.mk w p) c = 0 := by
  have hfix : strandPerm w p = p := strandPerm_apply_of_forall_ne w hp
  have h2 := two_mul_linkingMatrix w (Component.mk w p) c
  have h0 : (∑ a, ∑ b, if Component.mk w a = Component.mk w p ∧ Component.mk w b = c then
      crossing w a b else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : Component.mk w a = Component.mk w p ∧ Component.mk w b = c
    · rw [if_pos hab]
      have ha : a = p := by
        have hs := (Component.mk_eq_mk_iff w a p).1 hab.1
        exact (hs.symm.eq_of_left hfix).symm
      rw [ha]
      exact crossing_of_forall_ne w hp b
    · exact if_neg hab
  rw [h0] at h2
  omega

/-! ### The closed braid -/

variable {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The base slot of the component of a closed braid through a slot lies on the cycle of the
slot. -/
theorem mk_baseOf (h : IsClosedBraidFrom w f L) (k : Fin n) :
    Component.mk w (f (h.baseOf k)) = Component.mk w k :=
  (Component.mk_eq_mk_iff w _ _).2 ⟨h.turnOf k, by rw [zpow_natCast]; exact h.pow_turnOf k⟩

/-- The strand through a dart of the closure diagram starts its turn in a slot on the cycle of
the position in which the strand through the dart starts. -/
theorem mk_startOf_dartPoint (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Component.mk w (startOf w (dartPoint w d).1.val (dartPoint w d).2) =
      Component.mk w (dartSlot w d) := by
  obtain ⟨j, i⟩ := d
  have above1 : startOf w (dartPoint w (j, 1)).1.val (dartPoint w (j, 1)).2 =
      dartSlot w (j, 1) := rfl
  have above2 : startOf w (dartPoint w (j, 2)).1.val (dartPoint w (j, 2)).2 =
      dartSlot w (j, 2) := rfl
  have h0 : (closureDiagram w).componentOf (j, 2) = (closureDiagram w).componentOf (j, 0) :=
    (closureDiagram w).componentOf_opp (j, 0)
  have h3 : (closureDiagram w).componentOf (j, 1) = (closureDiagram w).componentOf (j, 3) :=
    (closureDiagram w).componentOf_opp (j, 3)
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rw [(componentOf_closureDiagram_eq_iff w (j, 0) (j, 2)).1 h0.symm, above2]
    exact congrArg _ (dartSlot_opp w j 0)
  · rw [above1]
  · rw [above2]
  · rw [(componentOf_closureDiagram_eq_iff w (j, 3) (j, 1)).1 h3.symm, above1]
    exact congrArg _ (dartSlot_opp w j 3)

/-- **The linking numbers of a closed braid are read off its word.**  The Gauss linking number
of two different components of the closed braid of a word is the entry of the linking matrix of
the word at the cycles of the slots in which the two components start. -/
theorem linkingNumber_eq_linkingMatrix (h : IsClosedBraidFrom w f L) {a b : Fin m}
    (hab : a ≠ b) :
    L.linkingNumber a b = linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) := by
  classical
  have hD : h.planeDiagram.IsProjectionOf L := h.isProjectionOf_planeDiagram
  have hm := h.isMarking hD
  -- a component without crossings lies on a strand that no letter touches
  have hfree : ∀ c : Fin m, (∀ t, h.planeDiagram c t ∉ h.planeDiagram.crossings) →
      ∀ x ∈ w, (f c).val ≠ x.1.val ∧ (f c).val ≠ x.1.val + 1 := by
    intro c hc
    refine forall_ne_of_forall_not_isCrossPt w fun θ => ?_
    have := hc (θ / Function.minimalPeriod (strandPerm w) (f c))
    rw [h.mem_crossings_iff hD, mul_div_cancel₀ _ (h.period_pos c).ne'] at this
    exact this
  -- and has linking number zero with every other component
  have hzero : ∀ i j : Fin m, i ≠ j →
      ((∀ t, h.planeDiagram i t ∉ h.planeDiagram.crossings) ∨
        ∀ t, h.planeDiagram j t ∉ h.planeDiagram.crossings) → L.linkingNumber i j = 0 := by
    intro i j hij hno
    have h2 := hD.two_mul_linkingNumber_eq hij
    have hempty : h.planeDiagram.crossings ∩
        (Set.range (h.planeDiagram i) ∩ Set.range (h.planeDiagram j)) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, ⟨s, rfl⟩, ⟨t, ht⟩⟩
      rcases hno with hno | hno
      · exact hno s hp
      · exact hno t (ht ▸ hp)
    rw [hempty, finsum_mem_empty] at h2
    omega
  by_cases ha : ∀ t, h.planeDiagram a t ∉ h.planeDiagram.crossings
  · rw [hzero a b hab (Or.inl ha), linkingMatrix_of_forall_ne w (hfree a ha)]
  by_cases hb : ∀ t, h.planeDiagram b t ∉ h.planeDiagram.crossings
  · rw [hzero a b hab (Or.inr hb), linkingMatrix_apply_comm,
      linkingMatrix_of_forall_ne w (hfree b hb)]
  push Not at ha hb
  obtain ⟨t, ht⟩ := ha
  obtain ⟨t', ht'⟩ := hb
  obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
  obtain ⟨d', hd'⟩ := hm.exists_comp_eq ht'
  have hne : h.dartComp d ≠ h.dartComp d' := by rw [hd, hd']; exact hab
  have hcomp : ∀ x y : (closureDiagram w).Dart,
      (closureDiagram w).componentOf x = (closureDiagram w).componentOf y ↔
        h.dartComp x = h.dartComp y := fun x y =>
    ⟨fun hc => hm.comp_eq_of_rel (Quotient.exact (Sum.inl_injective hc)),
      fun hc => congrArg Sum.inl (Quotient.sound (hm.rel_of_comp_eq hc))⟩
  have h1 : (closureDiagram w).linking (closureOrientation w)
      ((closureDiagram w).componentOf d) ((closureDiagram w).componentOf d') =
      L.linkingNumber (h.dartComp d) (h.dartComp d') := by
    rw [← hm.sum_sign_over_eq hD hne]
    unfold Diagram.PD.linking Diagram.PD.overComponent Diagram.PD.underComponent
    refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
    rw [hcomp, hcomp]
  have h2 : (closureDiagram w).linking (closureOrientation w)
      ((closureDiagram w).componentOf d) ((closureDiagram w).componentOf d') =
      linkingMatrix w (Component.mk w (f (h.dartComp d)))
        (Component.mk w (f (h.dartComp d'))) := by
    have h3 := linkingMatrix_closureDiagram w d' d
    have e1 := mk_startOf_dartPoint w d
    have e2 := mk_startOf_dartPoint w d'
    have e3 : Component.mk w (f (h.dartComp d)) = Component.mk w (dartSlot w d) :=
      mk_baseOf h (dartSlot w d)
    have e4 : Component.mk w (f (h.dartComp d')) = Component.mk w (dartSlot w d') :=
      mk_baseOf h (dartSlot w d')
    rw [e1, e2] at h3
    rw [e3, e4, linkingMatrix_apply_comm]
    exact h3
  rw [← hd, ← hd', ← h1, h2]

end FurtherProofs.RationalSurgery.ReshetikhinTuraev
