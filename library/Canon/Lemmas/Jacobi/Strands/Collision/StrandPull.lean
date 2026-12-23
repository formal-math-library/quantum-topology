/-
Cabling diagrams on strands along a map of strands.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Cabling diagrams along a map of strands

Along `f : X → Option S` a diagram on the strands `S` goes to the sum of the diagrams got by
moving each of its legs to a strand over its own, the legs keeping their order on each strand.
Deletion, doubling and permutation of strands are cases of this map, which respects the relations
and stacking.

## Main definitions

* `Jacobi.Strands.strandPull`: the map of algebras.

## Main results

* `Jacobi.Strands.strandPull_of`
* `Jacobi.Strands.strandPull_mem`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Strands

open TangleSpace TangleDiagram

variable {S X : Type} [Fintype X]

/-- An assignment of strands in `X` to the legs that lies over their sites. -/
def IsLift (f : X → Option S) (D : TangleDiagram S) (g : D.L → X) : Prop :=
  ∀ i, ∀ l ∈ D.legs i, f (g l) = some i

open Classical in
/-- The lifted diagram. -/
def liftStrands (f : X → Option S) (D : TangleDiagram S) (g : D.L → X) (h : IsLift f D g) :
    TangleDiagram X where
  V := D.V
  L := D.L
  graph := D.graph
  legs j := ((f j).elim [] D.legs).filter fun l => g l = j
  legs_nodup j := by
    refine List.Nodup.filter _ ?_
    cases f j
    exacts [List.nodup_nil, D.legs_nodup _]
  legs_disjoint i j hij a ha hb := by
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hij (ha.2.symm.trans hb.2)
  legs_cover l := by
    obtain ⟨i, hi⟩ := D.legs_cover l
    exact ⟨g l, List.mem_filter.2 ⟨by rw [h i l hi]; exact hi, by simp⟩⟩
  linked_leg := D.linked_leg

variable (k : Type*) [CommRing k] (f : X → Option S)

open Classical in
/-- The class of the lift, zero where the assignment does not lie over the sites. -/
def liftTerm (D : TangleDiagram S) (g : D.L → X) : (TangleSpace k fun _ : X => SiteKind.interval) :=
  if h : IsLift f D g then of k _ (liftStrands f D g h) else 0

variable {k f}

omit [Fintype X] in
/-- The class of a lift. -/
theorem liftTerm_of {D : TangleDiagram S} {g : D.L → X} (h : IsLift f D g) :
    liftTerm k f D g = of k _ (liftStrands f D g h) := dif_pos h

omit [Fintype X] in
/-- No lift, no term. -/
theorem liftTerm_of_not {D : TangleDiagram S} {g : D.L → X} (h : ¬IsLift f D g) :
    liftTerm k f D g = 0 := dif_neg h

variable (k f)

/-- The sum over the lifts respects the identification of diagrams. -/
theorem sum_liftTerm_iso (D E : TangleDiagram S)
    (h : Iso (fun _ : S => SiteKind.interval) D E) :
    ∑ g : E.L → X, liftTerm k f E g = ∑ g : D.L → X, liftTerm k f D g := by
  classical
  obtain ⟨fV, e, hgraph, hlegs⟩ := h
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl X))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hl : ∀ i, E.legs i = (D.legs i).map e := hlegs
  have hiff : IsLift f E (Equiv.arrowCongr e (Equiv.refl X) g) ↔ IsLift f D g := by
    simp [IsLift, hl]
  by_cases hv : IsLift f D g
  · rw [liftTerm_of (hiff.2 hv), liftTerm_of hv]
    refine of_iso ⟨fV, e, hgraph, fun j => ?_⟩
    change ((f j).elim [] E.legs).filter (fun l => g (e.symm l) = j) =
      (((f j).elim [] D.legs).filter fun l => g l = j).map e
    have : (f j).elim [] E.legs = ((f j).elim [] D.legs).map e := by
      cases f j
      · simp
      · exact hl _
    rw [this, List.filter_map]
    exact congrArg (List.map e) (List.filter_congr fun a _ => by simp)
  · rw [liftTerm_of_not (fun h' => hv (hiff.1 h')), liftTerm_of_not hv]

/-- The sum over the lifts respects the relation STU. -/
theorem sum_liftTerm_stu (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    ∑ g : (D.fuse p q hpq).L → X, liftTerm k f (D.fuse p q hpq) g =
      ∑ g : D.L → X, liftTerm k f D g -
        ∑ g : D.L → X, liftTerm k f (D.permLegs (Equiv.swap p q)) g := by
  classical
  have hp : p ∈ D.legs s := by rw [hl]; simp
  have hq : q ∈ D.legs s := by rw [hl]; simp
  have hsite : ∀ i l, l ∈ D.legs i → Equiv.swap p q l ∈ D.legs i := by
    intro i l hli
    by_cases hlp : l = p
    · subst hlp
      rw [Equiv.swap_apply_left]
      obtain rfl : i = s := by_contra fun e => D.legs_disjoint i s e hli hp
      exact hq
    by_cases hlq : l = q
    · subst hlq
      rw [Equiv.swap_apply_right]
      obtain rfl : i = s := by_contra fun e => D.legs_disjoint i s e hli hq
      exact hp
    rwa [Equiv.swap_apply_of_ne_of_ne hlp hlq]
  have hperm : ∀ g : D.L → X, IsLift f (D.permLegs (Equiv.swap p q)) g ↔ IsLift f D g := by
    intro g
    constructor
    · intro h i l hli
      exact h i l (List.mem_map.2 ⟨_, hsite i l hli, Equiv.swap_apply_self _ _ _⟩)
    · intro h i l hli
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hli
      exact h i _ (hsite i m hm)
  have hfuse : ∀ g : D.L → X, g q = g p →
      (IsLift f (D.fuse p q hpq) (fun j => g j.1) ↔ IsLift f D g) := by
    intro g hg
    have key : ∀ i (l : {l : D.L // l ≠ q}), l ∈ (D.fuse p q hpq).legs i ↔ l.1 ∈ D.legs i := by
      intro i l
      constructor
      · intro hm
        obtain ⟨m, hm', e⟩ := List.mem_filterMap.1 hm
        split_ifs at e with h'
        obtain rfl := Option.some.inj e
        exact hm'
      · intro hm
        exact List.mem_filterMap.2 ⟨l.1, hm, dif_pos l.2⟩
    constructor
    · intro h i l hli
      by_cases hlq : l = q
      · subst hlq
        obtain rfl : i = s := by_contra fun e => D.legs_disjoint i s e hli hq
        rw [hg]
        exact h i ⟨p, hpq⟩ ((key _ _).2 hp)
      · exact h i ⟨l, hlq⟩ ((key _ _).2 hli)
    · intro h i l hli
      exact h i l.1 ((key _ _).1 hli)
  have key : ∀ g : D.L → X,
      liftTerm k f D g - liftTerm k f (D.permLegs (Equiv.swap p q)) g =
        if g q = g p then liftTerm k f (D.fuse p q hpq) (fun j => g j.1) else 0 := by
    intro g
    by_cases hv : IsLift f D g
    swap
    · rw [liftTerm_of_not hv, liftTerm_of_not (fun h => hv ((hperm g).1 h)), sub_zero]
      split_ifs with hg
      · rw [liftTerm_of_not (fun h => hv ((hfuse g hg).1 h))]
      · rfl
    have hgp : f (g p) = some s := hv s p hp
    rw [liftTerm_of hv, liftTerm_of ((hperm g).2 hv)]
    have hfilt : ∀ j, ((f j).elim [] fun i => (D.legs i).map (Equiv.swap p q)) =
        ((f j).elim [] D.legs).map (Equiv.swap p q) := fun j => by cases f j <;> rfl
    have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup s
    have hfix : ∀ x, x ∈ l₁ ∨ x ∈ l₂ → Equiv.swap p q x = x := by
      intro x hx
      obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
      rw [List.nodup_cons, List.nodup_cons] at h2
      rcases hx with hx | hx
      · exact Equiv.swap_apply_of_ne_of_ne (hdis x hx p (by simp)) (hdis x hx q (by simp))
      · exact Equiv.swap_apply_of_ne_of_ne (fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ hx)))
          (fun e => h2.2.1 (e ▸ hx))
    by_cases hg : g q = g p
    · rw [if_pos hg, liftTerm_of ((hfuse g hg).2 hv)]
      have hσ : ∀ x, g (Equiv.swap p q x) = g x := by
        intro x
        by_cases hxp : x = p
        · rw [hxp, Equiv.swap_apply_left, hg]
        · by_cases hxq : x = q
          · rw [hxq, Equiv.swap_apply_right, hg]
          · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
      have e1 : liftStrands f (D.permLegs (Equiv.swap p q)) g ((hperm g).2 hv) =
          (liftStrands f D g hv).permLegs (Equiv.swap p q) := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change (((f j).elim [] fun i => (D.legs i).map (Equiv.swap p q)).filter fun l => g l = j) =
          (((f j).elim [] D.legs).filter fun l => g l = j).map (Equiv.swap p q)
        rw [hfilt, List.filter_map]
        exact congrArg (List.map _) (List.filter_congr fun a _ => by simp [hσ a])
      have e2 : (liftStrands f D g hv).fuse p q hpq =
          liftStrands f (D.fuse p q hpq) (fun j => g j.1) ((hfuse g hg).2 hv) := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change ((((f j).elim [] D.legs).filter fun l => g l = j).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
          (((f j).elim [] fun i => (D.legs i).filterMap
            fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).filter
              fun l => g l.1 = j)
        rcases f j with - | i
        · rfl
        change (((D.legs i).filter fun l => g l = j).filterMap _) =
          ((D.legs i).filterMap _).filter _
        rw [List.filterMap_filter, List.filter_filterMap]
        refine List.filterMap_congr fun a _ => ?_
        by_cases ha : a = q
        · simp [ha]
        · by_cases hj : g a = j <;> simp [ha, hj, Option.filter]
      have hlegs : (liftStrands f D g hv).legs (g p) =
          (l₁.filter fun l => g l = g p) ++ p :: q :: (l₂.filter fun l => g l = g p) := by
        change (((f (g p)).elim [] D.legs).filter fun l => g l = g p) = _
        rw [hgp, Option.elim_some, hl, List.filter_append, List.filter_cons_of_pos (by simp),
          List.filter_cons_of_pos (by simpa using hg)]
      rw [e1, ← e2]
      exact (of_stu (liftStrands f D g hv) hpq (Or.inl rfl) hlegs).symm
    · rw [if_neg hg]
      have e : liftStrands f (D.permLegs (Equiv.swap p q)) g ((hperm g).2 hv) =
          liftStrands f D g hv := by
        refine mk_legs_congr _ (funext fun j => ?_) ..
        change (((f j).elim [] fun i => (D.legs i).map (Equiv.swap p q)).filter fun l => g l = j) =
          ((f j).elim [] D.legs).filter fun l => g l = j
        rcases f j with - | i
        · rfl
        simp only [Option.elim_some]
        by_cases hi : i = s
        · subst hi
          have hmap : (D.legs i).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
            have h1 : l₁.map (Equiv.swap p q) = l₁ :=
              (List.map_congr_left fun x hx => hfix x (Or.inl hx)).trans (List.map_id' l₁)
            have h2 : l₂.map (Equiv.swap p q) = l₂ :=
              (List.map_congr_left fun x hx => hfix x (Or.inr hx)).trans (List.map_id' l₂)
            rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
              Equiv.swap_apply_right, h1, h2]
          rw [hmap, hl, List.filter_append, List.filter_append]
          congr 1
          by_cases hpj : g p = j
          · have hqj : ¬g q = j := fun h => hg (h.trans hpj.symm)
            simp [hpj, hqj]
          · by_cases hqj : g q = j <;> simp [hpj, hqj]
        · have : (D.legs i).map (Equiv.swap p q) = D.legs i := by
            refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
            exact Equiv.swap_apply_of_ne_of_ne
              (fun e => D.legs_disjoint i s hi hx (e ▸ hp))
              (fun e => D.legs_disjoint i s hi hx (e ▸ hq))
          rw [this]
      rw [e, sub_self]
  refine Eq.trans ?_ (Finset.sum_sub_distrib _ _)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun g _ => key g).symm
  refine Eq.symm ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => X : (D.L → X) ≃ X × ((D.fuse p q hpq).L → X)) _
    (fun x : X × ((D.fuse p q hpq).L → X) =>
      if x.1 = x.2 (⟨p, hpq⟩ : {l : D.L // l ≠ q}) then
        liftTerm k f (D.fuse p q hpq) x.2
      else 0) (fun g => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (g (⟨p, hpq⟩ : {l : D.L // l ≠ q})) fun _ =>
    liftTerm k f (D.fuse p q hpq) g, if_pos (Finset.mem_univ _)]

open Classical in
/-- Cabling as a linear map. -/
def strandPullLinear : (TangleSpace k fun _ : S => SiteKind.interval) →ₗ[k]
    (TangleSpace k fun _ : X => SiteKind.interval) :=
  TangleSpace.lift (fun D => ∑ g : D.L → X, liftTerm k f D g)
    (sum_liftTerm_iso k f)
    (fun D v i j hij => by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : IsLift f D g
      · rw [liftTerm_of h, liftTerm_of (D := D.swapSlots v i j) (g := g) h]
        exact of_swapSlots (liftStrands f D g h) v hij
      · rw [liftTerm_of_not h, liftTerm_of_not (D := D.swapSlots v i j) (g := g) h, neg_zero])
    (fun D v w hD hvw => by
      refine Eq.trans ?_ Finset.sum_add_distrib
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : IsLift f D g
      · exact (liftTerm_of h).trans ((of_ihx (liftStrands f D g h) hD hvw).trans
          (congrArg₂ (· + ·)
            (liftTerm_of (D := D.ihxSwap v w 1 hD (by decide)) (g := g) h).symm
            (liftTerm_of (D := D.ihxSwap v w 2 hD (by decide)) (g := g) h).symm))
      · exact (liftTerm_of_not h).trans ((add_zero 0).symm.trans (congrArg₂ (· + ·)
            (liftTerm_of_not (D := D.ihxSwap v w 1 hD (by decide)) (g := g) h).symm
            (liftTerm_of_not (D := D.ihxSwap v w 2 hD (by decide)) (g := g) h).symm)))
    (fun D s l₁ l₂ p q hpq _ hl => sum_liftTerm_stu k f D s l₁ l₂ p q hpq hl)
    (fun _ _ _ hs _ => nomatch hs)

variable {k f}

open Classical in
/-- The value on a diagram. -/
theorem strandPullLinear_of (D : TangleDiagram S) :
    strandPullLinear k f (of k _ D) = ∑ g : D.L → X, liftTerm k f D g :=
  lift_of _ _ _ _ _ _ D

omit [Fintype X] in
/-- The lift of a stacked diagram is the stack of the lifts. -/
theorem liftStrands_stack (D E : TangleDiagram S) (g : D.L → X) (g' : E.L → X)
    (hD : IsLift f D g) (hE : IsLift f E g') (h : IsLift f (D.stack E) (Sum.elim g g')) :
    liftStrands f (D.stack E) (Sum.elim g g') h =
      (liftStrands f D g hD).stack (liftStrands f E g' hE) := by
  classical
  refine mk_legs_congr _ (funext fun j => ?_) ..
  change (((f j).elim [] (D.stack E).legs).filter fun l => Sum.elim g g' l = j) =
    ((((f j).elim [] D.legs).filter fun l => g l = j).map (Sum.inl : D.L → D.L ⊕ E.L)) ++
      (((f j).elim [] E.legs).filter fun l => g' l = j).map (Sum.inr : E.L → D.L ⊕ E.L)
  rcases f j with - | i
  · rfl
  change (((D.legs i).map Sum.inl ++ (E.legs i).map Sum.inr).filter _) = _
  rw [List.filter_append, List.filter_map, List.filter_map]
  rfl

variable (k f)

open Classical in
/-- **Cabling along a map of strands**, a map of algebras. -/
def strandPull : (TangleSpace k fun _ : S => SiteKind.interval) →ₐ[k]
    (TangleSpace k fun _ : X => SiteKind.interval) :=
  AlgHom.ofLinearMap (strandPullLinear k f)
    (by
      change strandPullLinear k f (of k _ (empty S)) = of k _ (empty X)
      rw [strandPullLinear_of]
      have hu : Unique ((empty S).L → X) :=
        ⟨⟨fun l => (IsEmpty.false (α := Empty) l).elim⟩,
          fun g => funext fun l => (IsEmpty.false (α := Empty) l).elim⟩
      rw [Fintype.sum_unique, liftTerm_of (fun i l => (IsEmpty.false (α := Empty) l).elim)]
      refine congrArg _ (mk_legs_congr _ (funext fun j => ?_) ..)
      cases f j <;> rfl)
    (fun a b => by
      induction a using TangleSpace.induction_on with
      | h0 => simp
      | hof D =>
        induction b using TangleSpace.induction_on with
        | h0 => simp
        | hof E =>
          rw [show (of k _ D * of k _ E : TangleSpace k fun _ : S => SiteKind.interval) =
              of k _ (D.stack E) from stack_of_of k _ _ D E,
            strandPullLinear_of, strandPullLinear_of, strandPullLinear_of, Finset.sum_mul_sum]
          refine (Fintype.sum_equiv
            (Equiv.sumArrowEquivProdArrow D.L E.L X : ((D.stack E).L → X) ≃ _)
            _ (fun q => liftTerm k f D q.1 * liftTerm k f E q.2) fun g => ?_).trans
            (Fintype.sum_prod_type _)
          obtain ⟨⟨g₁, g₂⟩, rfl⟩ :=
            (Equiv.sumArrowEquivProdArrow D.L E.L X).symm.surjective g
          have hiff : IsLift f (D.stack E) (Sum.elim g₁ g₂) ↔ IsLift f D g₁ ∧ IsLift f E g₂ := by
            constructor
            · intro h
              exact ⟨fun i l hl =>
                  h i (Sum.inl l) (List.mem_append_left _ (List.mem_map_of_mem hl)),
                fun i l hl => h i (Sum.inr l) (List.mem_append_right _ (List.mem_map_of_mem hl))⟩
            · rintro ⟨h₁, h₂⟩ i l hl
              rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
              exacts [h₁ i m hm, h₂ i m hm]
          rw [Equiv.apply_symm_apply]
          change liftTerm k f (D.stack E) (Sum.elim g₁ g₂) = _
          by_cases h : IsLift f D g₁ ∧ IsLift f E g₂
          · rw [liftTerm_of (hiff.2 h), liftTerm_of h.1, liftTerm_of h.2,
              liftStrands_stack D E g₁ g₂ h.1 h.2]
            exact (stack_of_of k _ _ _ _).symm
          · rw [liftTerm_of_not (fun h' => h (hiff.1 h'))]
            rcases not_and_or.1 h with h | h <;> simp [liftTerm_of_not h]
        | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
        | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
      | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
      | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx])

variable {k f}

open Classical in
/-- The cabling of the class of a diagram. -/
theorem strandPull_of (D : TangleDiagram S) :
    strandPull k f (of k _ D) = ∑ g : D.L → X, liftTerm k f D g :=
  strandPullLinear_of D

/-- Cabling keeps the degree. -/
theorem strandPull_mem {d : ℕ} {x : (TangleSpace k fun _ : S => SiteKind.interval)}
    (hx : x ∈ degreePart k (fun _ : S => SiteKind.interval) d) :
    strandPull k f x ∈ degreePart k (fun _ : X => SiteKind.interval) d := by
  classical
  have h : degreePart k (fun _ : S => SiteKind.interval) d ≤
      (degreePart k (fun _ : X => SiteKind.interval) d).comap
        (strandPull k f).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, strandPull_of]
    refine Submodule.sum_mem _ fun g _ => ?_
    by_cases hg : IsLift f D g
    · rw [liftTerm_of hg]
      exact Submodule.subset_span ⟨liftStrands f D g hg, hD, rfl⟩
    · rw [liftTerm_of_not hg]
      exact Submodule.zero_mem _
  exact h hx

end Jacobi.Strands

end
