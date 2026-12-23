/-
The sum over all liftings of a Jacobi diagram respects the relations between diagrams.
-/
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Published2.JacobiCabling.LiftSum

/-!
# The sum of the liftings and the relations between Jacobi diagrams

The sum of the liftings of a Jacobi diagram along a partial map of the components of skeletons does
not change when the diagram is replaced by an isomorphic one, and it respects the relations AS, IHX,
STU and the link relations, when every component is of the kind of the one under it.
-/

noncomputable section

namespace Published2.JacobiCabling

open Jacobi TangleSpace TangleDiagram

variable {S T : Type} {f : T → Option S}

/-- The legs under a component are those on the component under it. -/
theorem mem_legsUnder {D : TangleDiagram S} {t : T} {l : D.L} :
    l ∈ legsUnder D f t ↔ ∃ s, f t = some s ∧ l ∈ D.legs s := by
  unfold legsUnder
  cases f t <;> simp

/-- Two legs under one component are on one component. -/
theorem eq_some_of_mem {D : TangleDiagram S} {t : T} {l : D.L} {s : S} (h : l ∈ legsUnder D f t)
    (hl : l ∈ D.legs s) : f t = some s := by
  obtain ⟨s', h₁, h₂⟩ := mem_legsUnder.1 h
  rw [h₁, Option.some.injEq]
  exact by_contra fun hne => D.legs_disjoint _ _ hne h₂ hl

/-- A leg of the diagram with two legs merged is under a component exactly when it is in the
original diagram. -/
theorem mem_legsUnder_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) (t : T)
    (l : {l : D.L // l ≠ q}) : l ∈ legsUnder (D.fuse p q hpq) f t ↔ l.1 ∈ legsUnder D f t :=
  mem_legsUnder.trans (Iff.trans (exists_congr fun s => and_congr_right fun _ =>
    mem_fuse_legs D hpq s l) mem_legsUnder.symm)

variable [DecidableEq T]

/-- Merging two legs of a lifting is lifting the diagram in which they are merged. -/
theorem fuse_lifting (D : TangleDiagram S) (f : T → Option S) (g : D.L → T)
    (hg : ∀ l, l ∈ legsUnder D f (g l)) (p q : D.L) (hpq : p ≠ q)
    (hg' : ∀ l : {l : D.L // l ≠ q}, l ∈ legsUnder (D.fuse p q hpq) f (g l.1)) :
    (lifting D f g hg).fuse p q hpq = lifting (D.fuse p q hpq) f (fun l => g l.1) hg' := by
  have key : ∀ (l : List D.L) (t : T), (l.filter fun l => g l = t).filterMap
      (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none) =
      (l.filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).filter
        fun l => g l.1 = t := by
    intro l t
    rw [List.filterMap_filter, List.filter_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    by_cases ha : a = q
    · simp [ha]
    · by_cases hj : g a = t <;> simp [ha, hj, Option.filter]
  refine mk_legs_congr _ (funext fun t => (key _ t).trans ?_) ..
  refine congrArg (List.filter fun l : {l : D.L // l ≠ q} => decide (g l.1 = t)) ?_
  unfold legsUnder
  cases f t <;> rfl

variable (R : Type*) [CommRing R] (ν : T → SiteKind) {κ : S → SiteKind}

/-- The class of the lifting for a choice of components, and zero when the choice does not lift the
legs. -/
def term (f : T → Option S) (D : TangleDiagram S) (g : D.L → T) : TangleSpace R ν :=
  if h : ∀ l, l ∈ legsUnder D f (g l) then of R ν (lifting D f g h) else 0

theorem term_of {D : TangleDiagram S} {g : D.L → T} (h : ∀ l, l ∈ legsUnder D f (g l)) :
    term R ν f D g = of R ν (lifting D f g h) :=
  dif_pos h

theorem term_of_not {D : TangleDiagram S} {g : D.L → T} (h : ¬ ∀ l, l ∈ legsUnder D f (g l)) :
    term R ν f D g = 0 :=
  dif_neg h

variable [Fintype T]

theorem liftSum_eq_sum_term (D : TangleDiagram S) : liftSum R ν f D = ∑ g, term R ν f D g := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g : D.L → T => ∀ l, l ∈ legsUnder D f (g l)),
    liftSum, Finset.sum_congr rfl fun g _ => (term_of R ν g.2).symm,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {g : D.L → T // ¬ _})) fun g _ =>
      term_of_not R ν g.2, add_zero]

/-- The sum of the liftings respects the relation AS. -/
theorem liftSum_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    liftSum R ν f (D.swapSlots v i j) = -liftSum R ν f D := by
  rw [liftSum, liftSum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun g _ => of_swapSlots (lifting D f g.1 g.2) v hij

/-- The sum of the liftings respects the relation IHX. -/
theorem liftSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    liftSum R ν f D = liftSum R ν f (D.ihxSwap v w 1 hD (by decide)) +
      liftSum R ν f (D.ihxSwap v w 2 hD (by decide)) := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  exact Finset.sum_congr rfl fun g _ => of_ihx (lifting D f g.1 g.2) hD hvw

variable (hf : ∀ t s, f t = some s → ν t = κ s)

include hf

/-- Isomorphic diagrams have the same sum of liftings. -/
theorem liftSum_iso (D E : TangleDiagram S) (h : Iso κ D E) :
    liftSum R ν f E = liftSum R ν f D := by
  obtain ⟨e, g, hgraph, hlegs⟩ := h
  have hmem : ∀ (l : D.L) t, g l ∈ legsUnder E f t ↔ l ∈ legsUnder D f t := fun l t => by
    rw [mem_legsUnder, mem_legsUnder]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [(hlegs s).perm.mem_iff, List.mem_map_of_injective g.injective]
  rw [liftSum_eq_sum_term, liftSum_eq_sum_term,
    ← Equiv.sum_comp (Equiv.arrowCongr g (Equiv.refl T))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlift : (∀ l, l ∈ legsUnder E f (a (g.symm l))) ↔ ∀ l, l ∈ legsUnder D f (a l) := by
    rw [← g.forall_congr_right]
    refine forall_congr' fun l => ?_
    rw [g.symm_apply_apply, hmem]
  by_cases ha : ∀ l, l ∈ legsUnder D f (a l)
  · have ha' := hlift.2 ha
    rw [term_of R ν ha]
    refine (term_of R ν ha').trans (of_iso ⟨e, g, hgraph, fun t => ?_⟩)
    change (ν t).SameLegs ((legsUnder E f t).filter fun l => a (g.symm l) = t)
      (((legsUnder D f t).filter fun l => a l = t).map g)
    unfold legsUnder
    cases h : f t with
    | none => exact SiteKind.SameLegs.refl _ _
    | some s =>
      have h₁ := (hlegs s).filterMap (Option.guard fun l => decide (a (g.symm l) = t))
      rw [List.filterMap_eq_filter, List.filter_map] at h₁
      rw [hf t s h]
      refine h₁.trans (SiteKind.SameLegs.of_eq _ (congrArg (List.map g) ?_))
      exact List.filter_congr fun l _ => by simp
  · rw [term_of_not R ν ha]
    exact term_of_not R ν fun h => ha (hlift.1 h)

omit [Fintype T] in
/-- The relation STU for one choice of components over the legs: the diagram and the one with the
legs `p` and `q` exchanged have liftings that differ by the lifting of the diagram in which these
legs are merged, when they go to the same component, and have the same lifting otherwise. -/
theorem term_sub_term (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (g : D.L → T) :
    term R ν f D g - term R ν f (D.permLegs (Equiv.swap p q)) g =
      if g q = g p then term R ν f (D.fuse p q hpq) fun j => g j.1 else 0 := by
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup s
  have hp : p ∈ D.legs s := by rw [hl]; simp
  have hq : q ∈ D.legs s := by rw [hl]; simp
  have hfix : ∀ x, x ∈ l₁ ∨ x ∈ l₂ → Equiv.swap p q x = x := by
    intro x hx
    obtain ⟨-, h2, hdis⟩ := List.nodup_append.mp hnd
    rw [List.nodup_cons, List.nodup_cons] at h2
    rcases hx with hx | hx
    · exact Equiv.swap_apply_of_ne_of_ne (hdis x hx p (by simp)) (hdis x hx q (by simp))
    · exact Equiv.swap_apply_of_ne_of_ne (fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ hx)))
        (fun e => h2.2.1 (e ▸ hx))
  have hmap : (D.legs s).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
    have h1 : l₁.map (Equiv.swap p q) = l₁ :=
      (List.map_congr_left fun x hx => hfix x (Or.inl hx)).trans (List.map_id' l₁)
    have h2 : l₂.map (Equiv.swap p q) = l₂ :=
      (List.map_congr_left fun x hx => hfix x (Or.inr hx)).trans (List.map_id' l₂)
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, h1, h2]
  have hmap' : ∀ s', s' ≠ s → (D.legs s').map (Equiv.swap p q) = D.legs s' := fun s' hs' =>
    (List.map_congr_left fun x hx => Equiv.swap_apply_of_ne_of_ne
      (fun e : x = p => D.legs_disjoint _ _ hs' hx (e ▸ hp))
      (fun e : x = q => D.legs_disjoint _ _ hs' hx (e ▸ hq))).trans (List.map_id' _)
  have hmem : ∀ (l : D.L) t,
      l ∈ legsUnder (D.permLegs (Equiv.swap p q)) f t ↔ l ∈ legsUnder D f t := by
    refine fun l t => mem_legsUnder.trans (Iff.trans ?_ mem_legsUnder.symm)
    refine exists_congr fun s' => and_congr_right fun _ => ?_
    change l ∈ (D.legs s').map (Equiv.swap p q) ↔ _
    by_cases h : s' = s
    · rw [h, hmap, hl]
      simp only [List.mem_append, List.mem_cons]
      tauto
    · rw [hmap' s' h]
  by_cases hg : ∀ l, l ∈ legsUnder D f (g l)
  · have hg₁ : ∀ l, l ∈ legsUnder (D.permLegs (Equiv.swap p q)) f (g l) := fun l =>
      (hmem l _).2 (hg l)
    have hg₂ : ∀ l : {l : D.L // l ≠ q}, l ∈ legsUnder (D.fuse p q hpq) f (g l.1) := fun l =>
      (mem_legsUnder_fuse D hpq _ l).2 (hg l.1)
    have hgp : f (g p) = some s := eq_some_of_mem (hg p) hp
    have e₁ : term R ν f (D.permLegs (Equiv.swap p q)) g = _ := term_of R ν hg₁
    have e₂ : (term R ν f (D.fuse p q hpq) fun j => g j.1) = _ := term_of R ν hg₂
    have hu : ∀ t, legsUnder (D.permLegs (Equiv.swap p q)) f t =
        (legsUnder D f t).map (Equiv.swap p q) := fun t => by
      unfold legsUnder
      cases f t <;> rfl
    have hD : ∀ t, (lifting D f g hg).legs t = (legsUnder D f t).filter fun l => g l = t :=
      fun _ => rfl
    rw [term_of R ν hg, e₁, e₂]
    split_ifs with hgg
    · have hσ : ∀ x, g (Equiv.swap p q x) = g x := fun x => by
        by_cases hxp : x = p
        · rw [hxp, Equiv.swap_apply_left, hgg]
        · by_cases hxq : x = q
          · rw [hxq, Equiv.swap_apply_right, hgg]
          · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
      have e₃ : lifting (D.permLegs (Equiv.swap p q)) f g hg₁ =
          (lifting D f g hg).permLegs (Equiv.swap p q) := by
        refine mk_legs_congr _ (funext fun t => ?_) ..
        change (legsUnder (D.permLegs (Equiv.swap p q)) f t).filter (fun l : D.L => g l = t) =
          ((legsUnder D f t).filter fun l => g l = t).map (Equiv.swap p q)
        rw [hu, List.filter_map]
        exact congrArg (List.map _) (List.filter_congr fun a _ => by simp [hσ a])
      have e₄ : (lifting D f g hg).fuse p q hpq =
          lifting (D.fuse p q hpq) f (fun j => g j.1) hg₂ :=
        fuse_lifting D f g hg p q hpq hg₂
      have hlegs : (lifting D f g hg).legs (g p) =
          (l₁.filter fun l => g l = g p) ++ p :: q :: (l₂.filter fun l => g l = g p) := by
        rw [hD, legsUnder, hgp, Option.elim_some, hl, List.filter_append,
          List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simpa using hgg)]
      rw [e₃, ← e₄]
      exact (of_stu (lifting D f g hg) hpq (by rwa [hf _ _ hgp]) hlegs).symm
    · have e₃ : lifting (D.permLegs (Equiv.swap p q)) f g hg₁ = lifting D f g hg := by
        refine mk_legs_congr _ (funext fun t => ?_) ..
        change (legsUnder (D.permLegs (Equiv.swap p q)) f t).filter (fun l : D.L => g l = t) =
          (legsUnder D f t).filter fun l => g l = t
        rw [hu, legsUnder]
        cases ht : f t with
        | none => rfl
        | some s' =>
          rw [Option.elim_some]
          by_cases h : s' = s
          · rw [h, hmap, hl, List.filter_append, List.filter_append]
            congr 1
            by_cases hp : g p = t
            · have hq : ¬ g q = t := fun hq => hgg (hq.trans hp.symm)
              simp [hp, hq]
            · by_cases hq : g q = t <;> simp [hp, hq]
          · rw [hmap' s' h]
      rw [e₃, sub_self]
  · have e₁ : term R ν f (D.permLegs (Equiv.swap p q)) g = 0 :=
      term_of_not R ν fun h => hg fun l => (hmem l _).1 (h l)
    rw [term_of_not R ν hg, e₁, sub_self]
    split_ifs with hpq'
    · refine (term_of_not R ν fun h => hg fun l => ?_).symm
      by_cases hlq : l = q
      · rw [hlq, hpq', mem_legsUnder]
        exact ⟨s, eq_some_of_mem ((mem_legsUnder_fuse D hpq _ ⟨p, hpq⟩).1 (h ⟨p, hpq⟩)) hp, hq⟩
      · exact (mem_legsUnder_fuse D hpq _ ⟨l, hlq⟩).1 (h ⟨l, hlq⟩)
    · rfl

/-- The sum of the liftings respects the relation STU. -/
theorem liftSum_stu (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    liftSum R ν f (D.fuse p q hpq) =
      liftSum R ν f D - liftSum R ν f (D.permLegs (Equiv.swap p q)) := by
  rw [liftSum_eq_sum_term, liftSum_eq_sum_term, liftSum_eq_sum_term]
  refine Eq.symm (Eq.trans (Finset.sum_sub_distrib _ _).symm ?_)
  rw [Finset.sum_congr rfl fun g _ => term_sub_term R ν hf D hpq hs hl g]
  refine ((Fintype.sum_equiv
    (Equiv.piSplitAt q fun _ => T : (D.L → T) ≃ T × ({l : D.L // l ≠ q} → T)) _
    (fun x : T × ({l : D.L // l ≠ q} → T) =>
      if x.1 = x.2 ⟨p, hpq⟩ then term R ν f (D.fuse p q hpq) x.2 else 0) (fun g => rfl)).trans ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (g ⟨p, hpq⟩) fun _ => term R ν f (D.fuse p q hpq) g,
    if_pos (Finset.mem_univ _)]

/-- The link relation for one choice of components over the legs other than `ℓ`. -/
theorem sum_term_fuse (D : TangleDiagram S) {s : S} {ℓ : D.L}
    (hs : κ s = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs s) (g : {l : D.L // l ≠ ℓ} → T) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then term R ν f (D.fuse v.1 ℓ v.2) g else 0) = 0 := by
  by_cases hg : ∀ l : {l : D.L // l ≠ ℓ}, l.1 ∈ legsUnder D f (g l)
  · have hg' : ∀ (v : {v : D.L // v ≠ ℓ}) (l : {l : D.L // l ≠ ℓ}),
        l ∈ legsUnder (D.fuse v.1 ℓ v.2) f (g l) := fun v l =>
      (mem_legsUnder_fuse D v.2 _ l).2 (hg l)
    have h₁ : ∀ v : {v : D.L // v ≠ ℓ},
        (if v.1 ∈ D.legs s then term R ν f (D.fuse v.1 ℓ v.2) g else 0) =
          ∑ t, if g v = t then
            (if v.1 ∈ D.legs s then term R ν f (D.fuse v.1 ℓ v.2) g else 0) else 0 := fun v => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun v _ => h₁ v, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : f t = some s
    · let a : D.L → T := fun l => if h : l ≠ ℓ then g ⟨l, h⟩ else t
      have ha : ∀ l : {l : D.L // l ≠ ℓ}, a l.1 = g l := fun l => dif_pos l.2
      have haℓ : a ℓ = t := dif_neg fun h => h rfl
      have hla : ∀ l, l ∈ legsUnder D f (a l) := fun l => by
        by_cases h : l = ℓ
        · rw [h, haℓ, mem_legsUnder]
          exact ⟨s, ht, hℓ⟩
        · exact (ha ⟨l, h⟩).symm ▸ hg ⟨l, h⟩
      have hlegs : ∀ l, l ∈ (lifting D f a hla).legs t ↔ l ∈ D.legs s ∧ a l = t := fun l => by
        refine List.mem_filter.trans (and_congr ?_ decide_eq_true_iff)
        rw [legsUnder, ht, Option.elim_some]
        exact Iff.rfl
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (of_link (k := R) (κ := ν) (lifting D f a hla) (s := t) (ℓ := ℓ) ((hf t s ht).trans hs)
          ((hlegs ℓ).2 ⟨hℓ, haℓ⟩))
      by_cases hv : v.1 ∈ D.legs s ∧ g v = t
      · rw [if_pos hv.2, if_pos hv.1, if_pos ((hlegs v.1).2 ⟨hv.1, (ha v).trans hv.2⟩)]
        refine (term_of R ν (hg' v)).trans (congrArg (of R ν) ?_)
        rw [fuse_lifting D f a hla v.1 ℓ v.2 fun l => by rw [ha]; exact hg' v l]
        congr 1
        exact funext fun l => (ha l).symm
      · rw [if_neg fun h => hv ⟨((hlegs v.1).1 h).1, (ha v).symm.trans ((hlegs v.1).1 h).2⟩]
        split_ifs with h₂ h₃
        · exact absurd ⟨h₃, h₂⟩ hv
        · rfl
        · rfl
    · refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with h₂ h₃
      · exact absurd (h₂ ▸ eq_some_of_mem (hg v) h₃) ht
      · rfl
      · rfl
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs
    · exact term_of_not R ν fun h => hg fun l => (mem_legsUnder_fuse D v.2 _ l).1 (h l)
    · rfl

/-- The sum of the liftings respects the link relations. -/
theorem liftSum_link (D : TangleDiagram S) (s : S) (ℓ : D.L)
    (hs : κ s = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then liftSum R ν f (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have h : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then liftSum R ν f (D.fuse v.1 ℓ v.2) else 0) =
        ∑ g : {l : D.L // l ≠ ℓ} → T,
          if v.1 ∈ D.legs s then term R ν f (D.fuse v.1 ℓ v.2) g else 0 := fun v => by
    split_ifs
    · exact liftSum_eq_sum_term R ν _
    · exact Finset.sum_const_zero.symm
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_comm]
  exact Finset.sum_eq_zero fun g _ => sum_term_fuse R ν hf D hs hℓ g

end Published2.JacobiCabling

end
