import Canon.Lemmas.Jacobi.SetLegs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Sums over the orderings of the legs at one site

For a diagram `D` on a skeleton and a site `s`, the sum over all orderings of the legs at `s` of
the classes of the reordered diagrams, with a coefficient that depends only on the number of these
legs, respects the relations of the space of diagrams in which the legs at `s` are unordered. This
is what makes the symmetrization maps well defined.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S]

/-- The sum over all orderings of the legs of `D` at the site `s` of the classes, in the space of
diagrams with the kinds `κ'`, of the diagrams with the legs at `s` in that order, multiplied by
the coefficient `c n` for `n` legs at `s`. -/
def orderingSum (κ' : S → SiteKind) (s : S) (c : ℕ → k) (D : TangleDiagram S) :
    TangleSpace k κ' :=
  c (D.numLegs s) • ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum

theorem list_sum_map_neg {ι M : Type*} [AddCommGroup M] (l : List ι) (f : ι → M) :
    (l.map fun i => - f i).sum = - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

theorem list_sum_map_sub {ι M : Type*} [AddCommGroup M] (l : List ι) (f g : ι → M) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sub_add_sub_comm]

theorem finset_sum_list_sum {ι α M : Type*} [AddCommMonoid M] (t : Finset ι) (l : List α)
    (f : ι → α → M) :
    ∑ i ∈ t, (l.map (f i)).sum = (l.map fun a => ∑ i ∈ t, f i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

variable {κ κ' : S → SiteKind} {s : S} (c : ℕ → k)

theorem orderingSum_iso (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D E : TangleDiagram S) (h : Iso κ D E) :
    orderingSum κ' s c E = orderingSum κ' s c D := by
  obtain ⟨g, hperm, hiso⟩ := h.exists_setLegs hs hκ
  have hn : E.numLegs s = D.numLegs s := by
    unfold numLegs
    rw [hperm.length_eq, List.length_map]
  unfold orderingSum
  rw [hn]
  congr 1
  have h1 : ((E.legs s).permutations.map fun l => of k κ' (E.setLegs s l)).Perm
      ((((D.legs s).permutations.map (List.map g))).map fun l => of k κ' (E.setLegs s l)) := by
    rw [List.map_permutations]
    exact hperm.permutations.map _
  rw [h1.sum_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  exact of_iso (hiso l (List.mem_permutations.mp hl))

theorem orderingSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    orderingSum κ' s c (D.swapSlots v i j) = - orderingSum κ' s c D := by
  change c (D.numLegs s) • ((D.legs s).permutations.map
    fun l => of k κ' ((D.setLegs s l).swapSlots v i j)).sum = _
  unfold orderingSum
  rw [← smul_neg, ← list_sum_map_neg]
  congr 2
  exact List.map_congr_left fun l _ => of_swapSlots (D.setLegs s l) v hij

theorem orderingSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    orderingSum κ' s c D = orderingSum κ' s c (D.ihxSwap v w 1 hD (by decide))
      + orderingSum κ' s c (D.ihxSwap v w 2 hD (by decide)) := by
  change _ = c (D.numLegs s) • ((D.legs s).permutations.map
      fun l => of k κ' ((D.setLegs s l).ihxSwap v w 1 hD (by decide))).sum
    + c (D.numLegs s) • ((D.legs s).permutations.map
      fun l => of k κ' ((D.setLegs s l).ihxSwap v w 2 hD (by decide))).sum
  unfold orderingSum
  rw [← smul_add, ← List.sum_map_add]
  congr 2
  exact List.map_congr_left fun l _ => of_ihx (D.setLegs s l) hD hvw

/-- The sum over the orderings for a diagram whose legs at `s` are the images of those of another
diagram. -/
theorem orderingSum_of_map (D E : TangleDiagram S) (f : D.L → E.L)
    (h : E.legs s = (D.legs s).map f) :
    orderingSum κ' s c E = c (D.numLegs s) • ((D.legs s).permutations.map
      fun l => of k κ' (E.setLegs s (l.map f))).sum := by
  have hn : E.numLegs s = D.numLegs s := by
    unfold numLegs
    rw [h, List.length_map]
  unfold orderingSum
  rw [hn, h, ← List.map_permutations, List.map_map]
  rfl

/-- The sum over the orderings for a diagram whose legs are renamed. -/
theorem orderingSum_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) :
    orderingSum κ' s c (D.permLegs σ) = c (D.numLegs s) • ((D.legs s).permutations.map
      fun l => of k κ' ((D.setLegs s l).permLegs σ)).sum := by
  rw [orderingSum_of_map c D (D.permLegs σ) σ rfl]
  congr 2
  exact List.map_congr_left fun l _ => congrArg (of k κ') (setLegs_permLegs D s l σ)

/-- The sum over the orderings for a diagram in which a leg of another site is merged into a
leg. -/
theorem orderingSum_fuse (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) (hq : q ∉ D.legs s) :
    orderingSum κ' s c (D.fuse p q hpq) = c (D.numLegs s) • ((D.legs s).permutations.map
      fun l => of k κ' ((D.setLegs s l).fuse p q hpq)).sum := by
  rw [orderingSum_of_map c D (D.fuse p q hpq) _ (filterMap_keepLeg_eq_map D hpq hq)]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  have hl' : l.Perm (D.legs s) := List.mem_permutations.mp hl
  have hql : q ∉ l := fun h => hq (hl'.mem_iff.mp h)
  rw [setLegs_fuse D s hl' p q hpq, filterMap_keepLeg_eq_map D hpq hql]
  rfl

theorem orderingSum_stu (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    orderingSum κ' s c (D.fuse p q hpq) =
      orderingSum κ' s c D - orderingSum κ' s c (D.permLegs (Equiv.swap p q)) := by
  have hts : t ≠ s := by
    rintro rfl
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
  have hq : q ∉ D.legs s := fun h =>
    D.legs_disjoint t s hts (by rw [hl]; simp) h
  rw [orderingSum_fuse c D p q hpq hq, orderingSum_permLegs]
  unfold orderingSum
  rw [← smul_sub, ← list_sum_map_sub]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  refine of_stu (D.setLegs s l) hpq ?_ ((setLegs_legs_of_ne D l hts).trans hl)
  rw [hκ t hts]
  exact ht

theorem orderingSum_link_of_ne (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) (t : S)
    (hts : t ≠ s) (ℓ : D.L) (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) =
        c (D.numLegs s) • ((D.legs s).permutations.map fun l =>
          if v.1 ∈ D.legs t then of k κ' ((D.setLegs s l).fuse v.1 ℓ v.2) else 0).sum := by
    intro v
    split_ifs
    · exact orderingSum_fuse c D v.1 ℓ v.2 hq
    · rw [List.sum_map_zero, smul_zero]
  rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.smul_sum, finset_sum_list_sum]
  have h2 : ∀ l : List D.L, (∑ v : {v : D.L // v ≠ ℓ},
      if v.1 ∈ D.legs t then of k κ' ((D.setLegs s l).fuse v.1 ℓ v.2) else 0) = 0 := by
    intro l
    have hlt : (D.setLegs s l).legs t = D.legs t := setLegs_legs_of_ne D l hts
    have := of_link (k := k) (κ := κ') (D.setLegs s l) (s := t) (ℓ := ℓ)
      (by rw [hκ t hts]; exact ht) (by rw [hlt]; exact hℓ)
    rw [hlt] at this
    exact this
  rw [List.map_congr_left fun l _ => h2 l, List.sum_map_zero, smul_zero]

/-- STU at the skeleton component `s`, for the diagram in which the leg `ℓ` is merged into the
leg `v`, in terms of the positions of `ℓ` in the list of the legs at `s`: just after `v` and just
before `v`. -/
theorem of_fuseSetLegs (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle)
    (D : TangleDiagram S) (ℓ : D.L) (a b : List {x : D.L // x ≠ ℓ}) (v : {x : D.L // x ≠ ℓ})
    (h : (a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val).Perm (D.legs s)) :
    of k κ' (D.fuseSetLegs s v.1 ℓ v.2 (a ++ v :: b)) =
      of k κ' (D.setLegs s (a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val))
        - of k κ' (D.setLegs s (a.map Subtype.val ++ ℓ :: v.1 :: b.map Subtype.val)) := by
  have hT := setLegs_legs_self D h
  have key := of_stu (k := k) (κ := κ') (D.setLegs s _) v.2 hs' hT
  rw [setLegs_fuse D s h v.1 ℓ v.2, setLegs_permLegs_swap D s h] at key
  have e : (a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val).filterMap (D.keepLeg ℓ)
      = a ++ v :: b := by
    rw [List.filterMap_append, List.filterMap_cons, keepLeg_val, List.filterMap_cons,
      keepLeg_self, filterMap_keepLeg_map_val, filterMap_keepLeg_map_val]
  rw [e] at key
  exact key

/-- The diagrams in which `ℓ` is merged into the legs of the end piece `b` of the list `m` of the
other legs at `s` add up to the difference of two diagrams: `ℓ` placed after `m`, and `ℓ` placed
just before `b`. -/
theorem sum_of_fuseSetLegs (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle)
    (D : TangleDiagram S) (ℓ : D.L)
    (m : List {x : D.L // x ≠ ℓ}) (hm : (ℓ :: m.map Subtype.val).Perm (D.legs s))
    (a b : List {x : D.L // x ≠ ℓ}) (hab : a ++ b = m) :
    (b.map fun v => of k κ' (D.fuseSetLegs s v.1 ℓ v.2 m)).sum =
      of k κ' (D.setLegs s (m.map Subtype.val ++ [ℓ]))
        - of k κ' (D.setLegs s (a.map Subtype.val ++ ℓ :: b.map Subtype.val)) := by
  induction b generalizing a with
  | nil =>
    rw [List.append_nil] at hab
    subst hab
    simp
  | cons v b ih =>
    have hab' : (a ++ [v]) ++ b = m := by rw [List.append_assoc]; exact hab
    have hperm : (a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val).Perm (D.legs s) := by
      refine List.Perm.trans ?_ hm
      rw [← hab]
      have e : (a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val)
          = (a.map Subtype.val ++ [v.1]) ++ ℓ :: b.map Subtype.val := by simp
      rw [e]
      refine List.perm_middle.trans ?_
      simp
    have key := of_fuseSetLegs (k := k) hs' D ℓ a b v hperm
    rw [hab] at key
    rw [List.map_cons, List.sum_cons, ih (a ++ [v]) hab', key]
    have e : (a ++ [v]).map Subtype.val ++ ℓ :: b.map Subtype.val
        = a.map Subtype.val ++ v.1 :: ℓ :: b.map Subtype.val := by simp
    rw [e, List.map_cons]
    abel

/-- The sums over the orderings of the diagrams in which the leg `ℓ` at `s` is merged into the
other legs at `s` add up to a sum, over the orderings `m` of these other legs, of differences of
two diagrams: `ℓ` placed after `m` and `ℓ` placed before `m`. -/
theorem sum_orderingSum_fuse (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle)
    (D : TangleDiagram S) (ℓ : D.L) (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) =
        c ((D.legs s).filterMap (D.keepLeg ℓ)).length •
          (((D.legs s).filterMap (D.keepLeg ℓ)).permutations.map fun m =>
            of k κ' (D.setLegs s (m.map Subtype.val ++ [ℓ]))
              - of k κ' (D.setLegs s (ℓ :: m.map Subtype.val))).sum := by
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) =
        c ((D.legs s).filterMap (D.keepLeg ℓ)).length •
          (((D.legs s).filterMap (D.keepLeg ℓ)).permutations.map fun m =>
            if v.1 ∈ D.legs s then of k κ' (D.fuseSetLegs s v.1 ℓ v.2 m) else 0).sum := by
    intro v
    split_ifs
    · rfl
    · rw [List.sum_map_zero, smul_zero]
  rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.smul_sum, finset_sum_list_sum]
  congr 2
  refine List.map_congr_left fun m hm => ?_
  have hmM : m.Perm ((D.legs s).filterMap (D.keepLeg ℓ)) := List.mem_permutations.mp hm
  have hperm : (ℓ :: m.map Subtype.val).Perm (D.legs s) :=
    ((hmM.map _).cons ℓ).trans (cons_filterMap_keepLeg_perm D hℓ (D.legs_nodup s))
  have hnd : m.Nodup :=
    List.Nodup.of_map Subtype.val (List.nodup_cons.mp (hperm.nodup_iff.mpr (D.legs_nodup s))).2
  have hmem : ∀ v : {v : D.L // v ≠ ℓ}, v ∈ m ↔ v.1 ∈ D.legs s := by
    intro v
    rw [← hperm.mem_iff, List.mem_cons, List.mem_map_of_injective Subtype.val_injective]
    simp [v.2]
  rw [← Finset.sum_filter]
  have hfin : Finset.univ.filter (fun v : {v : D.L // v ≠ ℓ} => v.1 ∈ D.legs s) = m.toFinset := by
    ext v
    simp [hmem]
  rw [hfin, List.sum_toFinset _ hnd, sum_of_fuseSetLegs hs' D ℓ m hperm [] m rfl]
  rfl

/-- The same sum in terms of the orderings of the list of the legs at `s` with `ℓ` erased. -/
theorem sum_orderingSum_fuse_erase (hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle)
    (D : TangleDiagram S) (ℓ : D.L) (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) =
        c (D.numLegs s - 1) • (((D.legs s).erase ℓ).permutations.map fun m =>
          of k κ' (D.setLegs s (m ++ [ℓ])) - of k κ' (D.setLegs s (ℓ :: m))).sum := by
  have hval := map_val_filterMap_keepLeg D (q := ℓ) (D.legs_nodup s)
  have hlen : ((D.legs s).filterMap (D.keepLeg ℓ)).length = D.numLegs s - 1 := by
    rw [← List.length_map (f := Subtype.val), hval, List.length_erase_of_mem hℓ]
    rfl
  rw [sum_orderingSum_fuse c hs' D ℓ hℓ, hlen, ← hval, ← List.map_permutations, List.map_map]
  rfl

theorem orderingSum_link_self (hs' : κ' s = SiteKind.circle) (D : TangleDiagram S) (ℓ : D.L)
    (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  rw [sum_orderingSum_fuse c (Or.inr hs') D ℓ hℓ]
  have h2 : ∀ m ∈ ((D.legs s).filterMap (D.keepLeg ℓ)).permutations,
      of k κ' (D.setLegs s (m.map Subtype.val ++ [ℓ]))
        - of k κ' (D.setLegs s (ℓ :: m.map Subtype.val)) = 0 := by
    intro m hm
    have hmM : m.Perm ((D.legs s).filterMap (D.keepLeg ℓ)) := List.mem_permutations.mp hm
    have hperm : (ℓ :: m.map Subtype.val).Perm (D.legs s) :=
      ((hmM.map _).cons ℓ).trans (cons_filterMap_keepLeg_perm D hℓ (D.legs_nodup s))
    rw [sub_eq_zero]
    exact of_iso (Iso.setLegs_rotate D hs' hperm)
  rw [List.map_congr_left h2, List.sum_map_zero, smul_zero]

/-- When all orderings of the legs at `s` give the same class, the sum over the orderings is a
multiple of that class. -/
theorem orderingSum_eq_smul (D : TangleDiagram S) (x : TangleSpace k κ')
    (h : ∀ l : List D.L, l.Perm (D.legs s) → of k κ' (D.setLegs s l) = x) :
    orderingSum κ' s c D = (c (D.numLegs s) * ((D.numLegs s).factorial : k)) • x := by
  unfold orderingSum
  rw [List.map_congr_left fun l hl => h l (List.mem_permutations.mp hl), List.map_const',
    List.sum_replicate, List.length_permutations, mul_smul, Nat.cast_smul_eq_nsmul]
  rfl

/-- At a circle with at most two legs, the sum over the orderings is a multiple of the class of
the diagram. -/
theorem orderingSum_of_numLegs_le_two (hs' : κ' s = SiteKind.circle) (D : TangleDiagram S)
    (hn : D.numLegs s ≤ 2) :
    orderingSum κ' s c D = (c (D.numLegs s) * ((D.numLegs s).factorial : k)) • of k κ' D :=
  orderingSum_eq_smul c D _ fun _ hl =>
    of_iso (Iso.setLegs_of_isRotated D hs' hl (isRotated_of_perm_of_length_le_two hl hn))

section combined

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ κ' : S → SiteKind} {s : S}
  (c : ℕ → k)

omit [DecidableEq S] in
/-- The legs at `s` are free legs of one colour when they are to be placed on an interval (no
link relations) or on a circle. -/
theorem free_of_placed
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)) :
    κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk :=
  hs.elim (fun h => Or.inl h.1) fun h => h.1

theorem orderingSum_iso_of_placed
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D E : TangleDiagram S) (h : Iso κ D E) :
    orderingSum κ' s c E = orderingSum κ' s c D :=
  orderingSum_iso c (free_of_placed hs) hκ D E h

theorem orderingSum_stu_of_placed
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    orderingSum κ' s c (D.fuse p q hpq) =
      orderingSum κ' s c D - orderingSum κ' s c (D.permLegs (Equiv.swap p q)) :=
  orderingSum_stu c (free_of_placed hs) hκ D t l₁ l₂ p q hpq ht hl

/-- The sums over the orderings respect the link relations of the colours with link relations,
the colour `s` included when it is placed on a circle. -/
theorem orderingSum_link_of_placed
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) (t : S) (ℓ : D.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then orderingSum κ' s c (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  by_cases hts : t = s
  · subst hts
    refine orderingSum_link_self c (hs.elim (fun h => ?_) fun h => h.2) D ℓ hℓ
    rw [h.1] at ht
    cases ht
  · exact orderingSum_link_of_ne c hκ D t hts ℓ ht hℓ

end combined

end TangleSpace

end Jacobi

end
