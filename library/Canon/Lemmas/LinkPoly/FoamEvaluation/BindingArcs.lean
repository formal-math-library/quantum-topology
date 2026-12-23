/-
The facets between two bindings at a vertex of a closed foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkDarts

/-!
# Two bindings at a vertex

Any two bindings that meet at a vertex of a closed foam border one facet there.  The boundary of
the facet comes in along the one and goes out along the other, so if both bindings lead away from
the vertex, or both towards it, the facet is thick at one of them and thin at the other, and
otherwise it is thick at both or thin at both.

* `GlFoam.Foam.exists_arc`: the facet between two bindings.
* `GlFoam.Foam.facet_of_thick_of_eq`: two bindings with the same direction.
* `GlFoam.Foam.facet_of_thick_of_ne`: two bindings with opposite directions.
-/

namespace GlFoam

open Triangulation

namespace Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- Two bindings at a vertex border one facet there, and its boundary comes in along one of them
and goes out along the other. -/
theorem exists_arc (hF : F.IsClosed) {d e : F.Dart} (hd : IsBinding F.vertex d.1)
    (he : IsBinding F.vertex e.1) (hp : dartPoint F.vertex e = dartPoint F.vertex d)
    (hn : dartNode e ≠ dartNode d) :
    ∃ d' ∈ dartsWith d, ∃ e' ∈ dartsWith e, F.facet e'.1.1 = F.facet d'.1.1 ∧ e'.2 = !d'.2 := by
  classical
  let v := dartPoint F.vertex d
  let z : neighbours F.vertex v := ⟨dartNode d, dartNode_mem_neighbours _⟩
  let z' : neighbours F.vertex v :=
    ⟨dartNode e, by rw [show v = _ from hp.symm]; exact dartNode_mem_neighbours _⟩
  have hbr : ∀ (x : F.Dart), dartPoint F.vertex x = v → ∀ y : neighbours F.vertex v,
      (y : α) = dartNode x → IsBinding F.vertex x.1 →
      y ∈ branchPoints (linkGraph F.vertex v) := by
    intro x hx
    rw [← hx]
    intro y hy hb
    exact (mem_branchPoints_iff hF x hy).2 hb
  have hzz : z ≠ z' := fun h => hn (congrArg Subtype.val h).symm
  obtain ⟨-, -, -, -, hjoin⟩ := isInteriorLink_of_closed hF d
  obtain ⟨p₀, hp₀⟩ := hjoin z (hbr d rfl z rfl hd) z' (hbr e hp z' rfl he) hzz
  have key : ∀ {y w : neighbours F.vertex v} (p : (linkGraph F.vertex v).Walk y w),
      p.IsPath → y ≠ w →
      (∀ x ∈ p.support, x ≠ y → x ∈ branchPoints (linkGraph F.vertex v) → x = w) →
      ∃ a b : F.Dart, dartPoint F.vertex a = v ∧ dartNode a = y ∧ dartPoint F.vertex b = v ∧
        dartNode b = w ∧ F.facet b.1.1 = F.facet a.1.1 ∧ b.2 = !a.2 ∧
        ∃ x ∈ p.support, x ≠ y ∧ (x : α) = dartNode (otherCorner a) := by
    intro y w p
    induction p with
    | nil => intro _ h; exact absurd rfl h
    | @cons y x w hadj q ih =>
      intro hpath hyw hclean
      obtain ⟨a, hav, hay, hax⟩ := exists_dart_of_adj hadj
      obtain ⟨hq, hyq⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hpath
      have hxy : x ≠ y := hadj.ne'
      have hov : dartPoint F.vertex (otherCorner a) = v := by rw [dartPoint_otherCorner, hav]
      have hx : ∃ x' ∈ (SimpleGraph.Walk.cons hadj q).support, x' ≠ y ∧
          (x' : α) = dartNode (otherCorner a) := ⟨x, by simp, hxy, hax.symm⟩
      by_cases hxw : x = w
      · exact ⟨a, otherCorner a, hav, hay, hov, hxw ▸ hax, by rw [otherCorner_fst],
          otherCorner_snd a, hx⟩
      obtain ⟨a', b, hav', hax', hbv, hbw, hf, hs, x', hx', -, hxn⟩ := ih hq hxw
        fun x' hx' _ hb => hclean x' (by simp [hx']) (fun h => hyq (h ▸ hx')) hb
      have hreg : Triangulation.IsRegular F.vertex (otherCorner a).1 :=
        (hF.regular_or_binding _).resolve_right fun hb =>
          hxw (hclean x (by simp) hxy (hbr _ hov x hax.symm hb))
      obtain ⟨a'', -, hs'', heq⟩ := dartsWith_of_regular hreg
      have hm : a' ∈ dartsWith (otherCorner a) :=
        mem_dartsWith.2 ⟨hav'.trans hov.symm, hax'.trans hax.symm⟩
      have hfac := facet_eq_of_regular hreg (mem_dartsWith_iff.1 hm).1
      rw [heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · rw [otherCorner_otherCorner, hay] at hxn
        exact absurd ((Subtype.ext hxn : x' = y) ▸ hx') hyq
      · refine ⟨a, b, hav, hay, hbv, hbw, ?_, ?_, hx⟩
        · rw [hf, hfac, otherCorner_fst]
        · rw [hs, hs'', otherCorner_snd, Bool.not_not]
  obtain ⟨a, b, hav, hay, hbv, hbw, hf, hs, -⟩ := key p₀.bypass p₀.bypass_isPath hzz
    fun x hx hxy hb => (hp₀ x (p₀.support_bypass_subset_support hx) hb).resolve_left hxy
  exact ⟨a, mem_dartsWith.2 ⟨hav, hay⟩, b, mem_dartsWith.2 ⟨hbv.trans hp.symm, hbw⟩, hf, hs⟩

/-- Different thick sides with one end in common stand at different points of its link. -/
theorem dartNode_ne_of_thick {s s' : F.Side} (hs : IsThick F.vertex F.prev s)
    (hs' : IsThick F.vertex F.prev s') (hne : s ≠ s') {b b' : Bool}
    (h : dartPoint F.vertex (s', b') = dartPoint F.vertex (s, b)) :
    dartNode (s', b') ≠ dartNode (s, b) := by
  intro hn
  have he : edge F.vertex s' = edge F.vertex s :=
    (mem_dartsWith_iff.1 (mem_dartsWith.2 ⟨h, hn⟩)).1
  obtain ⟨x, -, hx⟩ := existsUnique_thick hs.1
  exact hne ((hx s ⟨hs, rfl⟩).trans (hx s' ⟨hs', he⟩).symm)

/-- Of two bindings that both lead away from a vertex, or both towards it, the thick facet of one
is a thin facet of the other. -/
theorem facet_of_thick_of_eq (hF : F.IsClosed) {s s' : F.Side} (hs : IsThick F.vertex F.prev s)
    (hs' : IsThick F.vertex F.prev s') (hne : s ≠ s') (b : Bool)
    (h : dartPoint F.vertex (s', b) = dartPoint F.vertex (s, b)) :
    (F.facet s.1 = F.facet (F.prev s').1 ∨ F.facet s.1 = F.facet (F.prev (F.prev s')).1) ∨
      F.facet s'.1 = F.facet (F.prev s).1 ∨ F.facet s'.1 = F.facet (F.prev (F.prev s)).1 := by
  obtain ⟨d, hd, e, he, hf, hb⟩ := exists_arc hF (d := (s, b)) (e := (s', b)) hs.1 hs'.1 h
    (dartNode_ne_of_thick hs hs' hne h)
  rw [dartsWith_of_thick hs] at hd
  rw [dartsWith_of_thick hs'] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd he
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> simp_all

/-- Two bindings of which one leads to a vertex and the other away from it have the thick facet or
a thin facet in common. -/
theorem facet_of_thick_of_ne (hF : F.IsClosed) {s s' : F.Side} (hs : IsThick F.vertex F.prev s)
    (hs' : IsThick F.vertex F.prev s') (h : head F.vertex s' = tail F.vertex s) :
    F.facet s'.1 = F.facet s.1 ∨
      (F.facet (F.prev s').1 = F.facet (F.prev s).1 ∨
        F.facet (F.prev s').1 = F.facet (F.prev (F.prev s)).1) ∨
      F.facet (F.prev (F.prev s')).1 = F.facet (F.prev s).1 ∨
        F.facet (F.prev (F.prev s')).1 = F.facet (F.prev (F.prev s)).1 := by
  have hne : s ≠ s' := fun e => tail_ne_head s (by rw [← h, e])
  obtain ⟨d, hd, e, he, hf, hb⟩ := exists_arc hF (d := (s, true)) (e := (s', false)) hs.1 hs'.1
    (by simpa [dartPoint] using h)
    (dartNode_ne_of_thick hs hs' hne (by simpa [dartPoint] using h))
  rw [dartsWith_of_thick hs] at hd
  rw [dartsWith_of_thick hs'] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd he
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> simp_all

end Foam

end GlFoam
