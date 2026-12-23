/-
A marked link diagram as the union of a marked tangle diagram and the mirror image of another one.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureCode
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureDatum
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Arcs

/-!
# The tensor factors of a closed marked diagram

A link diagram is drawn as the union of a tangle diagram and the mirror image of another one.  Its
crossings are those of the two diagrams.  If its marks are those of the two diagrams, and next to a
crossing and at the ends of an arc there are the same marks, then its tensor factors are those of
the two diagrams.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureDarts`: the union of the two marked diagrams.
* `FurtherTheorems.TangleCobordism.ClosureDarts.datum`: the tensor factors of the union.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- If every closed component without crossings has a mark, there is no tensor factor of such a
component. -/
theorem isEmpty_marklessLoops {D : TangleB.PD a b} {m : Marking D} (h : ∀ l, 0 < m.loopMarks l) :
    IsEmpty (Fin m.marklessLoops.length) := by
  have h1 : m.marklessLoops = [] :=
    List.filter_eq_nil_iff.2 fun l _ => by simpa using (h l).ne'
  rw [h1]
  exact Fin.isEmpty

/-- The places in a list without repetitions, told by what the list has there. -/
theorem exists_equiv_get {α β : Type*} {L : List α} (hL : L.Nodup) {g : β → α}
    (hg : Function.Injective g) (h : ∀ x, x ∈ L ↔ ∃ r, g r = x) :
    ∃ e : Fin L.length ≃ β, ∀ r, L.get (e.symm r) = g r := by
  classical
  refine ⟨((hL.getEquiv L).trans (Equiv.subtypeEquivRight h)).trans
    (Equiv.ofInjective g hg).symm, fun r => ?_⟩
  have h1 := congrArg Subtype.val ((hL.getEquiv L).apply_symm_apply ⟨g r, (h _).2 ⟨r, rfl⟩⟩)
  exact h1

/-- The strands of two marked diagrams with the same end points start at the same ones. -/
theorem out_boundary_eq (D₀ D₁ : MarkedCode ε) (p : Fin a ⊕ Fin b) :
    D₀.orientation.out (Sum.inr p) = D₁.orientation.out (Sum.inr p) :=
  (D₀.out_eq p).trans (D₁.out_eq p).symm

/-- The marked link diagram `m` is drawn as the union of the marked tangle diagram `D₁` and the
mirror image of the marked tangle diagram `D₀`.  Its marks are those of the two diagrams, the end
points in common; the same marks are next to a crossing and at the ends of an arc. -/
structure ClosureDarts {X : Σ P : Diagram.PD, P.Orientation} (D₀ D₁ : MarkedCode ε)
    (m : LinkMarking X) extends ClosureCode D₀.orientation D₁.orientation X where
  /-- The marks of the mirror image. -/
  mark₀ : D₀.Mark → m.MarkVar
  /-- The marks of the inside. -/
  mark₁ : D₁.Mark → m.MarkVar
  mark₀_injective : Function.Injective mark₀
  mark₁_injective : Function.Injective mark₁
  /-- Every mark is one of the outside or of the inside. -/
  exists_mark : ∀ x, (∃ y, mark₀ y = x) ∨ ∃ y, mark₁ y = x
  /-- The common marks are the end points. -/
  mark_eq_iff : ∀ x y, mark₀ x = mark₁ y ↔
    ∃ p, x = D₀.marking.boundaryMark _ p ∧ y = D₁.marking.boundaryMark _ p
  /-- The marks next to the crossings. -/
  markAt₀ : ∀ x, m.markAt (dart₀ x) = mark₀ (D₀.marking.nearMark _ (Sum.inl x))
  markAt₁ : ∀ x, m.markAt (dart₁ x) = mark₁ (D₁.marking.nearMark _ (Sum.inl x))
  /-- The arcs of the mirror image are reversed. -/
  arc₀ : ∀ y z, (y, z) ∈ D₀.arcs → (mark₀ z, mark₀ y) ∈ m.linkArcs
  arc₁ : ∀ y z, (y, z) ∈ D₁.arcs → (mark₁ y, mark₁ z) ∈ m.linkArcs
  /-- Every closed component without crossings has a mark. -/
  marked₀ : ∀ l, 0 < D₀.marking.loopMarks l
  marked₁ : ∀ l, 0 < D₁.marking.loopMarks l
  marked : ∀ l, 0 < m.loopMarks l

namespace ClosureDarts

variable {X : Σ P : Diagram.PD, P.Orientation} {D₀ D₁ : MarkedCode ε} {m : LinkMarking X}
  (h : ClosureDarts D₀ D₁ m)

/-- The arc of the union that an arc of one of the two diagrams becomes. -/
def arc : Fin D₀.arcs.length ⊕ Fin D₁.arcs.length → m.MarkVar × m.MarkVar
  | .inl r => (h.mark₀ (D₀.arcs.get r).2, h.mark₀ (D₀.arcs.get r).1)
  | .inr r => (h.mark₁ (D₁.arcs.get r).1, h.mark₁ (D₁.arcs.get r).2)

/-- Arcs of the two diagrams are arcs of the union. -/
theorem arc_mem (r : Fin D₀.arcs.length ⊕ Fin D₁.arcs.length) :
    h.arc r ∈ m.linkArcs := by
  rcases r with r | r
  · exact h.arc₀ _ _ (List.get_mem _ r)
  · exact h.arc₁ _ _ (List.get_mem _ r)

/-- An end point of the inside is one of the outside. -/
theorem mark_boundary (p : Fin a ⊕ Fin b) :
    h.mark₀ (D₀.marking.boundaryMark _ p) = h.mark₁ (D₁.marking.boundaryMark _ p) :=
  (h.mark_eq_iff _ _).2 ⟨p, rfl, rfl⟩

/-- Different arcs of the two diagrams are different arcs of the union. -/
theorem arc_injective : Function.Injective h.arc := by
  have key : ∀ r r', h.arc (.inl r) ≠ h.arc (.inr r') := by
    intro r r' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h0 := List.get_mem D₀.arcs r
    have h1 := List.get_mem D₁.arcs r'
    obtain ⟨p, hp, hp'⟩ := (h.mark_eq_iff _ _).1 e1
    generalize D₀.arcs.get r = x at h0 hp
    generalize D₁.arcs.get r' = x' at h1 hp'
    obtain ⟨x1, x2⟩ := x
    obtain ⟨x1', x2'⟩ := x'
    obtain rfl : x2 = _ := hp
    obtain rfl : x1' = _ := hp'
    have h2 := out_of_mem_arcs D₁.marking D₁.orientation h1
    rw [← out_boundary_eq D₀ D₁, out_of_mem_arcs_right D₀.marking D₀.orientation h0] at h2
    simp at h2
  have n₀ : D₀.arcs.Nodup := (nodup_map_fst_arcs D₀.marking D₀.orientation).of_map
  have n₁ : D₁.arcs.Nodup := (nodup_map_fst_arcs D₁.marking D₁.orientation).of_map
  rintro (r | r) (r' | r') e
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact congrArg Sum.inl (n₀.get_inj_iff.1
      (Prod.ext (h.mark₀_injective e2) (h.mark₀_injective e1)))
  · exact absurd e (key r r')
  · exact absurd e.symm (key r' r)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact congrArg Sum.inr (n₁.get_inj_iff.1
      (Prod.ext (h.mark₁_injective e1) (h.mark₁_injective e2)))

/-- Every mark of the union is the start of an arc of one of the two diagrams, or the last mark
before a crossing. -/
theorem exists_arc (w : m.MarkVar) :
    (∃ r, (h.arc r).1 = w) ∨ ∃ d, X.2.out d = false ∧ m.markAt d = w := by
  have key₁ : ∀ y, (∃ r, (h.arc r).1 = h.mark₁ y) ∨
      (∃ d, X.2.out d = false ∧ m.markAt d = h.mark₁ y) ∨
        ∃ p, D₁.orientation.out (Sum.inr p) = false ∧ D₁.marking.boundaryMark _ p = y := by
    intro y
    rcases exists_mem_arcs D₁.marking D₁.orientation y with ⟨z, hz⟩ | ⟨x, hx, rfl⟩ | h1
    · obtain ⟨r, hr⟩ := List.get_of_mem hz
      refine Or.inl ⟨.inr r, ?_⟩
      show h.mark₁ (D₁.arcs.get r).1 = _
      rw [hr]
    · exact Or.inr (Or.inl ⟨_, (h.out₁ x).trans hx, h.markAt₁ x⟩)
    · exact Or.inr (Or.inr h1)
  have key₀ : ∀ y, (∃ r, (h.arc r).1 = h.mark₀ y) ∨
      (∃ d, X.2.out d = false ∧ m.markAt d = h.mark₀ y) ∨
        ∃ p, D₀.orientation.out (Sum.inr p) = true ∧ D₀.marking.boundaryMark _ p = y := by
    intro y
    rcases exists_mem_arcs_right D₀.marking D₀.orientation y with ⟨z, hz⟩ | ⟨x, hx, rfl⟩ | h1
    · obtain ⟨r, hr⟩ := List.get_of_mem hz
      refine Or.inl ⟨.inl r, ?_⟩
      show h.mark₀ (D₀.arcs.get r).2 = _
      rw [hr]
    · exact Or.inr (Or.inl ⟨_, (h.out₀ x).trans (by rw [hx]; rfl), h.markAt₀ x⟩)
    · exact Or.inr (Or.inr h1)
  rcases h.exists_mark w with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases key₀ y with h1 | h1 | ⟨p, hp, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [h.mark_boundary]
      rcases key₁ (D₁.marking.boundaryMark _ p) with h1 | h1 | ⟨q, hq, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · obtain rfl : q = p := Sum.inl.inj h2
        rw [out_boundary_eq D₀ D₁, hq] at hp
        simp at hp
  · rcases key₁ y with h1 | h1 | ⟨p, hp, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [← h.mark_boundary]
      rcases key₀ (D₀.marking.boundaryMark _ p) with h1 | h1 | ⟨q, hq, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · obtain rfl : q = p := Sum.inl.inj h2
        rw [← out_boundary_eq D₀ D₁, hq] at hp
        simp at hp

/-- The arcs of the union are those of the two diagrams. -/
theorem mem_linkArcs_iff (x : m.MarkVar × m.MarkVar) : x ∈ m.linkArcs ↔ ∃ r, h.arc r = x := by
  constructor
  · intro hx
    rcases h.exists_arc x.1 with ⟨r, hr⟩ | ⟨d, hd, h1⟩
    · exact ⟨r, List.inj_on_of_nodup_map (nodup_map_fst_arcs m _) (h.arc_mem r) hx hr⟩
    · refine absurd ?_ (nearMark_notMem_arcs m (linkOrientation X.1 X.2) (x := d) hd x.2)
      have h2 : m.nearMark (linkOrientation X.1 X.2) (Sum.inl d) = x.1 := h1
      rwa [h2]
  · rintro ⟨r, rfl⟩
    exact h.arc_mem r

/-- The tensor factors of the union are those of the two diagrams. -/
theorem exists_factor : ∃ e : m.Position ≃ D₀.Position ⊕ D₁.Position,
    (∀ c, e.symm (.inl (.inl c)) = .inl (h.dart₀ (c, 0)).1) ∧
    (∀ c, e.symm (.inr (.inl c)) = .inl (h.dart₁ (c, 0)).1) ∧
    (∀ r, ∃ r', e.symm (.inl (.inr (.inl r))) = .inr (.inl r') ∧
      m.linkArcs.get r' = h.arc (.inl r)) ∧
    ∀ r, ∃ r', e.symm (.inr (.inr (.inl r))) = .inr (.inl r') ∧
      m.linkArcs.get r' = h.arc (.inr r) := by
  obtain ⟨f, hf⟩ := exists_equiv_get (nodup_map_fst_arcs m (linkOrientation X.1 X.2)).of_map
    h.arc_injective h.mem_linkArcs_iff
  have e₀ := isEmpty_marklessLoops h.marked₀
  have e₁ := isEmpty_marklessLoops h.marked₁
  have e := isEmpty_marklessLoops h.marked
  let g := Equiv.ofBijective _ h.bijective_crossing
  refine ⟨(g.symm.sumCongr ((f.sumCongr (Equiv.equivOfIsEmpty _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _))).trans (Equiv.sumSumSumComm _ _ _ _), fun c => rfl,
    fun c => rfl, fun r => ⟨_, rfl, hf _⟩, fun r => ⟨_, rfl, hf _⟩⟩

/-- The marked link diagram is the union of the marked tangle diagram inside and the mirror image of
the one outside. -/
noncomputable def datum : ClosureDatum D₀ D₁ m where
  mark₀ := h.mark₀
  mark₁ := h.mark₁
  mark₀_injective := h.mark₀_injective
  mark₁_injective := h.mark₁_injective
  exists_mark := h.exists_mark
  mark_eq_iff := h.mark_eq_iff
  factor := h.exists_factor.choose
  kind₀ r := by
    obtain ⟨h1, h2, h3, h4⟩ := h.exists_factor.choose_spec
    rcases r with c | r | r
    · rw [h1]
      show Sum.inl (!(TangleB.PD.ofLinkCode X.1).isOver _) = Sum.inl (!(!D₀.code.isOver _))
      rw [h.outIndex₀]
      refine congrArg Sum.inl (congrArg not ?_)
      rw [← isOver_add_three, ← h.isOver₀, h.dart₀_eq c (_ + 3)]
      exact (X.1.isOver_eq _ _).symm
    · obtain ⟨r', h5, -⟩ := h3 r
      rw [h5]
    · exact (isEmpty_marklessLoops h.marked₀).elim r
  kind₁ r := by
    obtain ⟨h1, h2, h3, h4⟩ := h.exists_factor.choose_spec
    rcases r with c | r | r
    · rw [h2]
      show Sum.inl (!(TangleB.PD.ofLinkCode X.1).isOver _) = Sum.inl (!D₁.code.isOver _)
      rw [h.outIndex₁]
      refine congrArg Sum.inl (congrArg not ?_)
      rw [← h.isOver₁, h.dart₁_eq c (outIndex D₁.orientation c)]
      exact (X.1.isOver_eq _ _).symm
    · obtain ⟨r', h5, -⟩ := h4 r
      rw [h5]
    · exact (isEmpty_marklessLoops h.marked₁).elim r
  ends₀ r := by
    obtain ⟨h1, h2, h3, h4⟩ := h.exists_factor.choose_spec
    rcases r with c | r | r
    · have key : ∀ i, m.markAt ((h.dart₀ (c, 0)).1,
          outIndex (linkOrientation X.1 X.2) (h.dart₀ (c, 0)).1 + i) =
          h.mark₀ (D₀.marking.nearMark _ (Sum.inl (c, outIndex D₀.orientation c + (3 - i)))) := by
        intro i
        rw [← h.markAt₀, h.dart₀_eq c (_ + _), h.outIndex₀]
        congr 2
        ring
      have k0 := key 0
      have k3 := key 3
      rw [add_zero, sub_zero] at k0
      rw [sub_self, add_zero] at k3
      rw [h1]
      exact congr_arg₂ _ (key 1) (congr_arg₂ _ k0 (congr_arg₂ _ k3 (congr_arg₂ _ (key 2) rfl)))
    · obtain ⟨r', h5, h6⟩ := h3 r
      rw [h5]
      show [(m.linkArcs.get r').1, (m.linkArcs.get r').2] = _
      rw [h6]
      rfl
    · exact (isEmpty_marklessLoops h.marked₀).elim r
  ends₁ r := by
    obtain ⟨h1, h2, h3, h4⟩ := h.exists_factor.choose_spec
    rcases r with c | r | r
    · have key : ∀ i, m.markAt ((h.dart₁ (c, 0)).1,
          outIndex (linkOrientation X.1 X.2) (h.dart₁ (c, 0)).1 + i) =
          h.mark₁ (D₁.marking.nearMark _ (Sum.inl (c, outIndex D₁.orientation c + i))) := by
        intro i
        rw [← h.markAt₁, h.dart₁_eq c (_ + _), h.outIndex₁, add_assoc]
      have k0 := key 0
      rw [add_zero, add_zero] at k0
      rw [h2]
      exact congr_arg₂ _ (key 1) (congr_arg₂ _ k0 (congr_arg₂ _ (key 3) (congr_arg₂ _ (key 2) rfl)))
    · obtain ⟨r', h5, h6⟩ := h4 r
      rw [h5]
      show [(m.linkArcs.get r').1, (m.linkArcs.get r').2] = _
      rw [h6]
      rfl
    · exact (isEmpty_marklessLoops h.marked₁).elim r

end ClosureDarts

end FurtherTheorems.TangleCobordism
