/-
The arcs of a drawn diagram between its crossings.
-/
import Canon.LinkPoly.FoamEvaluation.Coded
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The arcs of a drawn diagram

The segments of a drawn diagram follow each other by a permutation.  The two segments of each
crossing, named by the crossing and the side from which they come, cut the components through
crossings into arcs, and the other components are made of plain segments only.

* `GlFoam.DrawnDiagram.succEdge`: the segment that follows.
* `GlFoam.DrawnDiagram.strand`: the segment of a crossing from the lower left or lower right.
* `GlFoam.DrawnDiagram.arcLength`, `GlFoam.DrawnDiagram.arcEnd`: the number of plain segments
  after a segment of a crossing, and the segment of a crossing that comes then.
* `GlFoam.DrawnDiagram.arcSegment`: the places along the arcs, with their successors.
* `GlFoam.DrawnDiagram.loop_ext`: two components without crossings with a common segment are
  equal, and `GlFoam.DrawnDiagram.arcSegment_not_mem` none passes along an arc.
* `GlFoam.DrawnDiagram.arcTo_iff`: the arcs of codes are these arcs.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The segment that starts where a segment ends. -/
noncomputable def succEdge : Equiv.Perm (Fin D.numEdges) :=
  Equiv.ofBijective (fun e => (D.existsUnique_next e).exists.choose) <|
    Finite.injective_iff_bijective.1 fun a b h => by
      have ha : D.tail ((D.existsUnique_next a).exists.choose) = D.head a :=
        (D.existsUnique_next a).exists.choose_spec
      have hb : D.tail ((D.existsUnique_next b).exists.choose) = D.head b :=
        (D.existsUnique_next b).exists.choose_spec
      exact (D.existsUnique_prev _).unique ha.symm (hb.symm.trans (congrArg D.tail h.symm))

/-- The following segment starts at the end. -/
theorem tail_succEdge (e : Fin D.numEdges) : D.tail (D.succEdge e) = D.head e :=
  (D.existsUnique_next e).exists.choose_spec

/-- Segments with one end are equal. -/
theorem head_injective : Function.Injective D.head := fun a b h => by
  obtain ⟨a', ha, -⟩ := D.existsUnique_next a
  exact (D.existsUnique_prev a').unique ha.symm (h.symm.trans ha.symm)

/-- A segment follows another when it is the next one. -/
theorem follows_iff {e e' : Fin D.numEdges} : D.Follows e e' ↔ D.succEdge e = e' :=
  ⟨fun h => (D.existsUnique_next e).unique (D.tail_succEdge e) h,
    fun h => h ▸ D.tail_succEdge e⟩

/-- Following segments and iterating the successor agree. -/
theorem reflTransGen_follows_iff {e e' : Fin D.numEdges} :
    Relation.ReflTransGen D.Follows e e' ↔ ∃ n, D.succEdge^[n] e = e' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, D.follows_iff.1 h]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      exact ih.tail (D.follows_iff.2 (Function.iterate_succ_apply' D.succEdge n e).symm)

/-- The segment of a crossing that comes from the lower left, or from the lower right. -/
noncomputable def strand (x : Fin D.numCrossings × Bool) : Fin D.numEdges :=
  bif x.2 then D.leftStrand x.1 else D.rightStrand x.1

/-- Different places have different segments. -/
theorem strand_injective : Function.Injective D.strand := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  have := @D.strands_injective (bif l then .inl c else .inr c) (bif l' then .inl c' else .inr c')
  cases l <;> cases l' <;> simp_all [strand]

/-- The segments in crossings are the segments of the crossings. -/
theorem not_isPlain_iff {e : Fin D.numEdges} : ¬ D.IsPlain e ↔ ∃ x, D.strand x = e := by
  rw [D.isPlain_iff e]
  simp only [ne_eq, not_forall, not_not]
  constructor
  · rintro ⟨c | c, h⟩
    · exact ⟨(c, true), h⟩
    · exact ⟨(c, false), h⟩
  · rintro ⟨⟨c, l⟩, h⟩
    cases l
    · exact ⟨.inr c, h⟩
    · exact ⟨.inl c, h⟩

/-- A segment of a crossing is not plain. -/
theorem not_isPlain_strand (x : Fin D.numCrossings × Bool) : ¬ D.IsPlain (D.strand x) :=
  D.not_isPlain_iff.2 ⟨x, rfl⟩

/-- The successor comes back to every segment. -/
theorem exists_iterate_succEdge (e : Fin D.numEdges) : ∃ n, D.succEdge^[n + 1] e = e := by
  have h := orderOf_pos D.succEdge
  refine ⟨orderOf D.succEdge - 1, ?_⟩
  rw [Nat.sub_add_cancel h, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- After every segment of a crossing comes a segment of a crossing. -/
theorem exists_not_isPlain (x : Fin D.numCrossings × Bool) :
    ∃ n, ¬ D.IsPlain (D.succEdge^[n + 1] (D.strand x)) := by
  obtain ⟨n, hn⟩ := D.exists_iterate_succEdge (D.strand x)
  exact ⟨n, hn.symm ▸ D.not_isPlain_strand x⟩

open Classical in
/-- The number of plain segments between a segment of a crossing and the next one. -/
noncomputable def arcLength (x : Fin D.numCrossings × Bool) : ℕ :=
  Nat.find (D.exists_not_isPlain x)

open Classical in
/-- The segment of a crossing at which the arc after a segment of a crossing arrives. -/
noncomputable def arcEnd (x : Fin D.numCrossings × Bool) : Fin D.numCrossings × Bool :=
  (D.not_isPlain_iff.1 (Nat.find_spec (D.exists_not_isPlain x))).choose

/-- The end of an arc comes after its plain segments. -/
theorem strand_arcEnd (x : Fin D.numCrossings × Bool) :
    D.strand (D.arcEnd x) = D.succEdge^[D.arcLength x + 1] (D.strand x) := by
  classical
  exact (D.not_isPlain_iff.1 (Nat.find_spec (D.exists_not_isPlain x))).choose_spec

/-- An arc has plain segments inside. -/
theorem isPlain_iterate {x : Fin D.numCrossings × Bool} {k : ℕ} (hk : k < D.arcLength x) :
    D.IsPlain (D.succEdge^[k + 1] (D.strand x)) := by
  classical
  exact not_not.1 (Nat.find_min (D.exists_not_isPlain x) hk)

/-- A place along an arc: the segment of the crossing first, then the plain segments. -/
noncomputable def arcSegment (p : Σ x : Fin D.numCrossings × Bool, Fin (D.arcLength x + 1)) :
    Fin D.numEdges :=
  D.succEdge^[p.2.val] (D.strand p.1)

/-- The plain places along an arc are the later ones. -/
theorem isPlain_arcSegment_iff
    (p : Σ x : Fin D.numCrossings × Bool, Fin (D.arcLength x + 1)) :
    D.IsPlain (D.arcSegment p) ↔ p.2.val ≠ 0 := by
  obtain ⟨x, k, hk⟩ := p
  cases k with
  | zero => simpa [arcSegment] using D.not_isPlain_strand x
  | succ k => simpa [arcSegment] using D.isPlain_iterate (k := k) (by omega)

/-- Different places along arcs have different segments. -/
theorem arcSegment_injective : Function.Injective D.arcSegment := by
  have key : ∀ (x y : Fin D.numCrossings × Bool) (a b : ℕ), a ≤ b → b ≤ D.arcLength y →
      D.succEdge^[a] (D.strand x) = D.succEdge^[b] (D.strand y) → x = y ∧ a = b := by
    intro x y a b hab hb h
    rw [show b = a + (b - a) by omega, Function.iterate_add_apply] at h
    have h' := (D.succEdge.injective.iterate a) h
    cases hc : b - a with
    | zero =>
      rw [hc] at h'
      exact ⟨D.strand_injective h', by omega⟩
    | succ c =>
      rw [hc] at h'
      exact absurd (h' ▸ D.isPlain_iterate (x := y) (k := c) (by omega))
        (D.not_isPlain_strand x)
  rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩ h
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨rfl, rfl⟩ := key x y a b hab (by omega) h
    rfl
  · obtain ⟨rfl, rfl⟩ := key y x b a hab (by omega) h.symm
    rfl

/-- The successor of a place along an arc. -/
theorem succEdge_arcSegment (x : Fin D.numCrossings × Bool) (k : Fin (D.arcLength x + 1)) :
    D.succEdge (D.arcSegment ⟨x, k⟩) =
      if h : k.val < D.arcLength x then D.arcSegment ⟨x, k.val + 1, by omega⟩
      else D.strand (D.arcEnd x) := by
  have e : D.succEdge (D.arcSegment ⟨x, k⟩) = D.succEdge^[k.val + 1] (D.strand x) :=
    (Function.iterate_succ_apply' D.succEdge k.val _).symm
  split_ifs with h
  · exact e
  · rw [e, D.strand_arcEnd, show k.val = D.arcLength x by omega]

/-- Different arcs arrive at different segments. -/
theorem arcEnd_injective : Function.Injective D.arcEnd := by
  intro x y h
  have hx := D.succEdge_arcSegment x (Fin.last _)
  have hy := D.succEdge_arcSegment y (Fin.last _)
  rw [dif_neg (by simp)] at hx hy
  rw [h, ← hy] at hx
  exact congrArg Sigma.fst (D.arcSegment_injective (D.succEdge.injective hx))

/-- The permutation of the segments of crossings by the arcs. -/
noncomputable def arcPerm : Equiv.Perm (Fin D.numCrossings × Bool) :=
  Equiv.ofBijective D.arcEnd (Finite.injective_iff_bijective.1 D.arcEnd_injective)

/-- An arc leads to its end and to nothing else. -/
theorem arcTo_iff (x : Fin D.numCrossings × Bool) (e : Fin D.numEdges) :
    D.ArcTo (D.strand x) e ↔ e = D.strand (D.arcEnd x) := by
  constructor
  · rintro ⟨hp, e₁, h₁, hr⟩
    have he : ∀ z, Relation.ReflTransGen (fun a b => D.IsPlain a ∧ D.Follows a b) e₁ z →
        ∃ n ≤ D.arcLength x, z = D.succEdge^[n + 1] (D.strand x) := by
      intro z hz
      induction hz with
      | refl => exact ⟨0, Nat.zero_le _, (D.follows_iff.1 h₁).symm⟩
      | tail _ h ih =>
        obtain ⟨n, hn, rfl⟩ := ih
        refine ⟨n + 1, ?_, ?_⟩
        · by_contra hlt
          obtain rfl : n = D.arcLength x := by omega
          exact D.not_isPlain_strand _ (D.strand_arcEnd x ▸ h.1)
        · exact (D.follows_iff.1 h.2).symm.trans (Function.iterate_succ_apply' _ _ _).symm
    obtain ⟨n, hn, rfl⟩ := he e hr
    rcases Nat.lt_or_eq_of_le hn with hlt | rfl
    · exact absurd (D.isPlain_iterate hlt) hp
    · exact (D.strand_arcEnd x).symm
  · rintro rfl
    refine ⟨D.not_isPlain_strand _, D.succEdge (D.strand x), D.follows_iff.2 rfl, ?_⟩
    rw [D.strand_arcEnd x]
    suffices h : ∀ n ≤ D.arcLength x,
        Relation.ReflTransGen (fun a b => D.IsPlain a ∧ D.Follows a b) (D.succEdge (D.strand x))
          (D.succEdge^[n + 1] (D.strand x)) from h _ le_rfl
    intro n hn
    induction n with
    | zero => exact .refl
    | succ n ih =>
      exact (ih (by omega)).tail ⟨D.isPlain_iterate (by omega),
        D.follows_iff.2 (Function.iterate_succ_apply' _ _ _).symm⟩

/-- The components without crossings. -/
abbrev PlainLoop : Type := {S // S ∈ D.plainComponents}

/-- A segment of a component without crossings. -/
noncomputable def loopBase (S : D.PlainLoop) : Fin D.numEdges := S.2.choose

/-- A component without crossings is the orbit of its segment. -/
theorem mem_loop_iff (S : D.PlainLoop) (e : Fin D.numEdges) :
    e ∈ S.1 ↔ ∃ n, D.succEdge^[n] (D.loopBase S) = e := by
  conv_lhs => rw [show S.1 = {x | Relation.ReflTransGen D.Follows (D.loopBase S) x} from
    S.2.choose_spec.1]
  exact D.reflTransGen_follows_iff

/-- Its segments are plain. -/
theorem isPlain_of_mem_loop {S : D.PlainLoop} {e : Fin D.numEdges} (h : e ∈ S.1) : D.IsPlain e :=
  S.2.choose_spec.2 e h

/-- The number of segments of a component without crossings. -/
noncomputable def loopLength (S : D.PlainLoop) : ℕ :=
  Function.minimalPeriod D.succEdge (D.loopBase S)

/-- A component has a segment. -/
theorem loopLength_pos (S : D.PlainLoop) : 0 < D.loopLength S := by
  obtain ⟨n, hn⟩ := D.exists_iterate_succEdge (D.loopBase S)
  exact Function.IsPeriodicPt.minimalPeriod_pos (n := n + 1) (Nat.succ_pos n) hn

/-- Two components with a common segment are equal. -/
theorem loop_ext {S S' : D.PlainLoop} {e : Fin D.numEdges} (h : e ∈ S.1) (h' : e ∈ S'.1) :
    S = S' := by
  suffices key : ∀ (T T' : D.PlainLoop), e ∈ T.1 → e ∈ T'.1 → T.1 ⊆ T'.1 from
    Subtype.ext ((key S S' h h').antisymm (key S' S h' h))
  intro T T' hT hT' x hx
  obtain ⟨a, rfl⟩ := (D.mem_loop_iff T x).1 hx
  obtain ⟨b, hb⟩ := (D.mem_loop_iff T _).1 hT
  obtain ⟨c, hc⟩ := (D.mem_loop_iff T' _).1 hT'
  -- the segment `e` leads back to the base of `T`
  have hper := Function.isPeriodicPt_minimalPeriod D.succEdge (D.loopBase T)
  have hmul := hper.mul_const (b + 1)
  refine (D.mem_loop_iff T' _).2
    ⟨(a + (D.loopLength T * (b + 1) - b)) + c, ?_⟩
  rw [Function.iterate_add_apply, hc, ← hb, ← Function.iterate_add_apply]
  have hle : b ≤ D.loopLength T * (b + 1) :=
    le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left _ (D.loopLength_pos T))
  rw [show a + (D.loopLength T * (b + 1) - b) + b = a + D.loopLength T * (b + 1) by omega,
    Function.iterate_add_apply, show D.loopLength T = Function.minimalPeriod D.succEdge
      (D.loopBase T) from rfl, hmul.eq]

/-- No component without crossings passes along an arc. -/
theorem arcSegment_not_mem (p : Σ x : Fin D.numCrossings × Bool, Fin (D.arcLength x + 1))
    (S : D.PlainLoop) : D.arcSegment p ∉ S.1 := by
  intro h
  obtain ⟨n, hn⟩ := (D.mem_loop_iff S _).1 h
  obtain ⟨m, hm⟩ := D.exists_iterate_succEdge (D.strand p.1)
  have hper : Function.IsPeriodicPt D.succEdge (m + 1) (D.strand p.1) := hm
  refine D.not_isPlain_strand p.1 (D.isPlain_of_mem_loop (S := S)
    ((D.mem_loop_iff S _).2 ⟨((m + 1) * (p.2.val + 1) - p.2.val) + n, ?_⟩))
  rw [Function.iterate_add_apply, hn, arcSegment, ← Function.iterate_add_apply,
    Nat.sub_add_cancel ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))),
    (hper.mul_const _).eq]

end DrawnDiagram

end GlFoam
