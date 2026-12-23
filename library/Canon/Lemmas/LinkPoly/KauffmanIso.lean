/-
The value of an unoriented link diagram computed towards a layered diagram: relabellings.
-/
import Canon.Lemmas.LinkPoly.KauffmanCounts

/-!
# Relabelling a diagram does not change the value computed towards a stacking

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` computes a planar diagram towards the target of a
stacking.  This file shows that a relabelling of the diagram (another numbering of the crossings
and of the darts at each crossing, `Diagram.PD.Iso`) gets the same value, computed towards the
target of the same heights read through the relabelling.

A relabelling carries components to components, so the heights read through it are a stacking,
and the two diagrams differ from their targets at corresponding crossings.  Changing these
crossings one after the other, in the order of the first diagram, the relation at a crossing
gives the same terms on both sides: the smoothed diagrams are relabellings of each other, with
one crossing less, and the diagrams that agree with their targets have the same numbers of
components and the same signs at the crossings of a component with itself.

## Main statements

* `Diagram.PD.IsIsoVia.componentOf_dartEquiv_eq_iff`: a relabelling carries the components to
  the components.
* `LinkPoly.KauffmanDescent.selfWrithe_eq_of_isIsoVia`,
  `LinkPoly.KauffmanDescent.IsStacking.of_isIsoVia`,
  `LinkPoly.KauffmanDescent.target_of_isIsoVia`: the signs of the self-crossings, the stackings
  and their targets under a relabelling.
* `LinkPoly.KauffmanDescent.descent_eq_of_isIsoVia`: the value computed towards corresponding
  targets.
* `LinkPoly.KauffmanDescent.descent_of_iso`: the value computed towards the target of a
  stacking.
-/

namespace Diagram

namespace PD

namespace IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the components to the components: two darts lie on one component
exactly when their images do. -/
theorem componentOf_dartEquiv_eq_iff (h : D.IsIsoVia D' e r) (d d' : D.Dart) :
    D'.componentOf (h.dartEquiv d) = D'.componentOf (h.dartEquiv d') ↔
      D.componentOf d = D.componentOf d' := by
  constructor
  · intro hc
    have key := D'.eq_of_componentOf_eq (fun x => D.componentOf (h.dartEquiv.symm x))
      (fun x => ?_) (fun x => ?_) hc
    · simpa using key
    · have h1 := h.edge_dartEquiv (h.dartEquiv.symm x)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Equiv.symm_apply_apply, D.componentOf_edge]
    · have h1 := h.opp_dartEquiv (h.dartEquiv.symm x)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Equiv.symm_apply_apply, D.componentOf_opp]
  · intro hc
    exact D.eq_of_componentOf_eq (fun x => D'.componentOf (h.dartEquiv x))
      (fun x => by rw [← h.edge_dartEquiv, D'.componentOf_edge])
      (fun x => by rw [← h.opp_dartEquiv, D'.componentOf_opp]) hc

end IsIsoVia

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram

/-- A relabelling keeps the sum of the signs of the crossings of a component with itself. -/
theorem selfWrithe_eq_of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (hv : D.IsIsoVia D' e r) : selfWrithe D = selfWrithe D' := by
  obtain ⟨o⟩ := D.nonempty_orientation
  rw [selfWrithe_eq D o, selfWrithe_eq D' (hv.mapOrientation o), ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hv.sign_mapOrientation o c]
  have e0 : hv.dartEquiv (c, 0 - r c) = (e c, 0) := Prod.ext rfl (sub_add_cancel 0 (r c))
  have e1 : hv.dartEquiv (c, 0 - r c + 1) = (e c, 1) := Prod.ext rfl (by
    show 0 - r c + 1 + r c = 1
    ring)
  have hiff : D'.componentOf (e c, 0) = D'.componentOf (e c, 1) ↔
      D.componentOf (c, 0) = D.componentOf (c, 1) := by
    rw [← e0, ← e1, hv.componentOf_dartEquiv_eq_iff]
    exact eq_comm.trans (D.componentOf_rot_eq_iff (c, 0 - r c))
  by_cases hc : D.componentOf (c, 0) = D.componentOf (c, 1)
  · rw [if_pos hc, if_pos (hiff.2 hc)]
  · rw [if_neg hc, if_neg fun h => hc (hiff.1 h)]

/-- The heights of a stacking, read through a relabelling, are a stacking of the relabelled
diagram. -/
theorem IsStacking.of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} {h : D.Dart → ℕ} (hh : IsStacking D h) (hv : D.IsIsoVia D' e r) :
    IsStacking D' (h ∘ hv.dartEquiv.symm) := by
  have hedge : ∀ x, hv.dartEquiv.symm (D'.edge x) = D.edge (hv.dartEquiv.symm x) := by
    intro x
    have h1 := hv.edge_dartEquiv (hv.dartEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply]
  have hopp : ∀ x, hv.dartEquiv.symm (D'.opp x) = D.opp (hv.dartEquiv.symm x) := by
    intro x
    have h1 := hv.opp_dartEquiv (hv.dartEquiv.symm x)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply]
  have hcomp : ∀ x y, D'.componentOf x = D'.componentOf y ↔
      D.componentOf (hv.dartEquiv.symm x) = D.componentOf (hv.dartEquiv.symm y) := by
    intro x y
    rw [← hv.componentOf_dartEquiv_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x => ?_, fun x₁ x₂ x' h2 h' hlt => ?_⟩
  · show h (hv.dartEquiv.symm (D'.opp x)) = h (hv.dartEquiv.symm x)
    rw [hopp, hh.opp]
  · rcases hh.injective _ _ hxy with h1 | h1
    · exact Or.inl (hv.dartEquiv.symm.injective h1)
    · exact Or.inr (hv.dartEquiv.symm.injective (h1.trans (hopp x).symm))
  · show h (hv.dartEquiv.symm (D'.edge x)) < h (hv.dartEquiv.symm x) ∨
      h (hv.dartEquiv.symm (D'.edge (D'.opp x))) < h (hv.dartEquiv.symm x) ∨
      ∀ y, D'.componentOf y = D'.componentOf x →
        h (hv.dartEquiv.symm x) ≤ h (hv.dartEquiv.symm y)
    rw [hedge, hedge, hopp]
    rcases hh.unimodal (hv.dartEquiv.symm x) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr fun y hy => h1 _ ((hcomp y x).1 hy))
  · exact hh.separated _ _ _ ((hcomp x₂ x₁).1 h2) (fun hc => h' ((hcomp x' x₁).2 hc)) hlt

/-- The target of a stacking read through a relabelling names, at every crossing, the strand
that the target of the stacking names: the relabelled diagram differs from the one target
exactly at the crossings at which the diagram differs from the other. -/
theorem target_of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    {h : D.Dart → ℕ} (hh : IsStacking D h) (hv : D.IsIsoVia D' e r) (c : D.Crossing) :
    D'.oddOver (e c) ≠ target D' (h ∘ hv.dartEquiv.symm) (e c) ↔ D.oddOver c ≠ target D h c := by
  have hs : ∀ i : ZMod 4, hv.dartEquiv.symm (e c, i) = (c, i - r c) := fun i =>
    hv.dartEquiv.symm_apply_eq.mpr (Prod.ext rfl (sub_add_cancel i (r c)).symm)
  have ho : D'.oddOver (e c) = D.isOver (c, 1 - r c) := by
    have := hv.2.2 c (1 - r c)
    rwa [sub_add_cancel] at this
  have ht : target D' (h ∘ hv.dartEquiv.symm) (e c) = decide (h (c, 1 - r c) < h (c, 0 - r c)) := by
    show decide (h (hv.dartEquiv.symm (e c, 1)) < h (hv.dartEquiv.symm (e c, 0))) = _
    rw [hs, hs]
  have h2 : h (c, 2) = h (c, 0) := hh.opp (c, 0)
  have h3 : h (c, 3) = h (c, 1) := hh.opp (c, 1)
  have hne : h (c, 0) ≠ h (c, 1) := by
    intro h01
    rcases hh.injective _ _ h01 with h' | h'
    · have h'' : (1 : ZMod 4) = 0 := congrArg Prod.snd h'
      exact absurd h'' (by decide)
    · have h'' : (1 : ZMod 4) = 0 + 2 := congrArg Prod.snd h'
      exact absurd h'' (by decide)
  have hd : decide (h (c, 0) < h (c, 1)) = !decide (h (c, 1) < h (c, 0)) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [decide_eq_true hlt, decide_eq_false (not_lt.mpr hlt.le)]
      rfl
    · rw [decide_eq_false (not_lt.mpr hlt.le), decide_eq_true hlt]
      rfl
  have d0 : decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) = false := by decide
  have d1 : decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) = true := by decide
  have d2 : decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) = false := by decide
  have d3 : decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) = true := by decide
  rw [ho, ht, D.isOver_eq]
  show _ ↔ D.oddOver c ≠ decide (h (c, 1) < h (c, 0))
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key (r c) with hr | hr | hr | hr <;> rw [hr]
  · show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == D.oddOver c) ≠
      decide (h (c, 1) < h (c, 0)) ↔ _
    rw [d1]
    generalize D.oddOver c = o
    generalize decide (h (c, 1) < h (c, 0)) = t
    revert o t
    decide
  · show (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == D.oddOver c) ≠
      decide (h (c, 0) < h (c, 3)) ↔ _
    rw [h3, hd, d0]
    generalize D.oddOver c = o
    generalize decide (h (c, 1) < h (c, 0)) = t
    revert o t
    decide
  · show (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == D.oddOver c) ≠
      decide (h (c, 3) < h (c, 2)) ↔ _
    rw [h3, h2, d3]
    generalize D.oddOver c = o
    generalize decide (h (c, 1) < h (c, 0)) = t
    revert o t
    decide
  · show (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == D.oddOver c) ≠
      decide (h (c, 2) < h (c, 1)) ↔ _
    rw [h2, hd, d2]
    generalize D.oddOver c = o
    generalize decide (h (c, 1) < h (c, 0)) = t
    revert o t
    decide

variable {R : Type*} [CommRing R]

/-- **Relabelling a diagram and its target.**  Let the values be good for the planar diagrams
with at most `n` crossings.  If a planar diagram with `n + 1` crossings and a relabelling of it
differ from their targets at corresponding crossings, the values computed towards the two
targets are equal. -/
theorem descent_eq_of_isIsoVia {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R} {n : ℕ}
    (hG : Good κ a z d n) (m : ℕ) :
    ∀ (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4), D.IsIsoVia D' e r →
      D.IsPlanar → D.numCrossings = n + 1 → ∀ (g : D.Crossing → Bool) (g' : D'.Crossing → Bool),
      (∀ c, D'.oddOver (e c) ≠ g' (e c) ↔ D.oddOver c ≠ g c) → (badSet D g).card = m →
      descent κ a z d (value κ a z d) D g = descent κ a z d (value κ a z d) D' g' := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D D' e r hv hD hn g g' hg hm
    have hD' : D'.IsPlanar := hv.isPlanar_iff.1 hD
    have hn' : D'.numCrossings = n + 1 := hv.numCrossings_eq.symm.trans hn
    by_cases hne : (badSet D g).Nonempty
    · have hmem : (badSet D g).min' hne ∈ badSet D g := Finset.min'_mem _ hne
      have e1 : descent κ a z d (value κ a z d) (switch D ((badSet D g).min' hne)) g =
          descent κ a z d (value κ a z d) (switch D' (e ((badSet D g).min' hne))) g' := by
        refine ih _ (hm ▸ card_badSet_switch hmem) (switch D _) (switch D' _) e r
          (hv.crossingChange _) (switch_isPlanar hD _) hn g g' (fun c => ?_) rfl
        rw [oddOver_switch, oddOver_switch]
        by_cases hc : c = (badSet D g).min' hne
        · rw [if_pos hc, if_pos (congrArg e hc)]
          have := hg c
          revert this
          cases D'.oddOver (e c) <;> cases g' (e c) <;> cases D.oddOver c <;> cases g c <;> simp
        · rw [if_neg hc, if_neg fun h => hc (e.injective h)]
          exact hg c
      have e2 : ∀ b, value κ a z d (D.resolve ((badSet D g).min' hne) b) =
          value κ a z d (D'.resolve (e ((badSet D g).min' hne)) b) := fun b =>
        hG.iso _ _ (hD.resolve _ b) (by show D.numCrossings - 1 ≤ n; omega)
          (PD.Iso.resolve hv _ b)
      rw [descent_of_nonempty κ a z d _ D g hne,
        descent_skein κ hκ a z d (value κ a z d) (n + 1)
          (fun E hE hEn c' => hG.skein hκ exists_isStacking _ E hE rfl (by omega) c') D' hD' hn'
          g' (e ((badSet D g).min' hne)), e1, e2 false, e2 true]
    · have he : badSet D g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have he' : badSet D' g' = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun c' hc' => ?_
        have h1 := hg (e.symm c')
        rw [Equiv.apply_symm_apply] at h1
        have h2 : e.symm c' ∈ badSet D g := mem_badSet.mpr (h1.mp (mem_badSet.mp hc'))
        rw [he] at h2
        exact absurd h2 (Finset.notMem_empty _)
      rw [descent_of_empty κ a z d _ D g he, descent_of_empty κ a z d _ D' g' he',
        selfWrithe_eq_of_isIsoVia hv, hv.numComponents_eq]

/-- **Relabellings.**  Let the values be good for the planar diagrams with at most `n`
crossings.  The value of a planar diagram with `n + 1` crossings computed towards the target of
a stacking is the value of a relabelling of the diagram computed towards the target of the
stacking read through the relabelling. -/
theorem descent_of_iso {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R} {n : ℕ}
    (hG : Good κ a z d n) {D D' : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1)
    (hiso : D.Iso D') {h : D.Dart → ℕ} (hh : IsStacking D h) :
    ∃ h', IsStacking D' h' ∧ descent κ a z d (value κ a z d) D (target D h) =
      descent κ a z d (value κ a z d) D' (target D' h') := by
  obtain ⟨e, r, hv⟩ := (PD.iso_iff D D').1 hiso
  exact ⟨h ∘ hv.dartEquiv.symm, hh.of_isIsoVia hv,
    descent_eq_of_isIsoVia hκ hG _ D D' e r hv hD hn _ _ (target_of_isIsoVia hh hv) rfl⟩

end KauffmanDescent

end LinkPoly
