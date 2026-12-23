import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.Cabling.LapSort
import Canon.Lemmas.Jacobi.Cabling.STU
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Published3.Jacobi.SheetLift

/-!
# The sum of the liftings of a diagram respects the relations

The sum of the classes of the liftings `Published3.sheetLift` of a Jacobi diagram, over all ways to
put its legs at the component `s` on `n` sheets, depends only on the class of the diagram.
-/

noncomputable section

namespace Published3.SheetLift

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

variable {S : Type} {n : ℕ}

section Lift

variable [DecidableEq S]

theorem legs_self (D : TangleDiagram S) (s : S) (f : D.L → Fin n) :
    (sheetLift D s f).legs s = lapSort f (D.legs s) :=
  setLegs_legs_self D (lapSort_perm f _)

theorem legs_of_ne (D : TangleDiagram S) {s t : S} (f : D.L → Fin n) (h : t ≠ s) :
    (sheetLift D s f).legs t = D.legs t :=
  setLegs_legs_of_ne D _ h

/-- Renaming the legs on one sheet. -/
theorem sheetLift_permLegs (D : TangleDiagram S) (s : S) {f : D.L → Fin n} {σ : Equiv.Perm D.L}
    (h : f ∘ σ = f) : sheetLift (D.permLegs σ) s f = (sheetLift D s f).permLegs σ := by
  have h1 : lapSort f ((D.permLegs σ).legs s) = (lapSort f (D.legs s)).map σ := by
    change lapSort f ((D.legs s).map σ) = _
    rw [lapSort_stu_map, h]
  exact (congrArg ((D.permLegs σ).setLegs s) h1).trans (setLegs_permLegs D s _ _)

/-- Merging two legs. -/
theorem sheetLift_fuse (D : TangleDiagram S) (s : S) (f : D.L → Fin n) {p q : D.L} (hpq : p ≠ q) :
    (sheetLift D s f).fuse p q hpq = sheetLift (D.fuse p q hpq) s fun j => f j.1 := by
  have h2 : lapSort (fun j : {l : D.L // l ≠ q} => f j.1) ((D.legs s).filterMap (D.keepLeg q)) =
      (lapSort f (D.legs s)).filterMap (D.keepLeg q) :=
    lapSort_stu_filterMap f _ (D.keepLeg q) (fun a b hab => by
      unfold keepLeg at hab
      split_ifs at hab with ha
      rw [← Option.some.inj hab]) _
  exact (setLegs_fuse D s (lapSort_perm f _) p q hpq).trans
    (congrArg ((D.fuse p q hpq).setLegs s) h2.symm)

/-- Two neighbours on one sheet, or on another component, are neighbours in the lifting. -/
theorem exists_legs_eq (D : TangleDiagram S) (s t : S) {f : D.L → Fin n} {p q : D.L} (h : f p = f q)
    {l₁ l₂ : List D.L} (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    ∃ A B : List D.L, (sheetLift D s f).legs t = A ++ p :: q :: B := by
  by_cases ht : t = s
  · subst ht
    rw [legs_self, hl]
    exact lapSort_stu_of_eq f h l₁ l₂
  · rw [legs_of_ne D f ht]
    exact ⟨l₁, l₂, hl⟩

/-- The exchange of two neighbouring legs of one component permutes the legs there. -/
theorem map_swap_perm (D : TangleDiagram S) {s t : S} {p q : D.L} {l₁ l₂ : List D.L}
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    ((D.legs s).map (Equiv.swap p q)).Perm (D.legs s) := by
  have hp : p ∈ D.legs t := by simp [hl]
  have hq : q ∈ D.legs t := by simp [hl]
  refine (List.perm_ext_iff_of_nodup ((D.legs_nodup s).map (Equiv.injective _)) (D.legs_nodup s)).2
    fun a => ?_
  rw [List.mem_map_of_involutive (Equiv.swap_apply_self p q)]
  by_cases hs : s = t
  · subst hs
    rcases eq_or_ne a p with rfl | hap
    · simp [hp, hq]
    rcases eq_or_ne a q with rfl | haq
    · simp [hp, hq]
    rw [Equiv.swap_apply_of_ne_of_ne hap haq]
  · rcases eq_or_ne a p with rfl | hap
    · rw [Equiv.swap_apply_left]
      exact iff_of_false (fun h => D.legs_disjoint s t hs h hq) fun h => D.legs_disjoint s t hs h hp
    rcases eq_or_ne a q with rfl | haq
    · rw [Equiv.swap_apply_right]
      exact iff_of_false (fun h => D.legs_disjoint s t hs h hp) fun h => D.legs_disjoint s t hs h hq
    rw [Equiv.swap_apply_of_ne_of_ne hap haq]

/-- Two neighbours on different sheets may be exchanged. -/
theorem sheetLift_permLegs_swap (D : TangleDiagram S) (s : S) {f : D.L → Fin n} {p q : D.L}
    (h : f p ≠ f q) {l₁ l₂ : List D.L} (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    sheetLift (D.permLegs (Equiv.swap p q)) s f = sheetLift D s f := by
  have hp : p ∈ D.legs s := by simp [hl]
  have hq : q ∈ D.legs s := by simp [hl]
  have hswap : ∀ x, x ≠ p → x ≠ q → Equiv.swap p q x = x := fun _ => Equiv.swap_apply_of_ne_of_ne
  refine mk_legs_congr _ (funext fun t => ?_) ..
  change (sheetLift (D.permLegs (Equiv.swap p q)) s f).legs t = (sheetLift D s f).legs t
  by_cases ht : t = s
  · subst ht
    have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup t
    obtain ⟨-, hnd', hdis⟩ := List.nodup_append.mp hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    have hmap : (D.legs t).map (Equiv.swap p q) = l₁ ++ q :: p :: l₂ := by
      have h1 : l₁.map (Equiv.swap p q) = l₁ := map_eq_self fun a ha =>
        hswap a (hdis a ha p (by simp)) (hdis a ha q (by simp))
      have h2 : l₂.map (Equiv.swap p q) = l₂ := map_eq_self fun a ha =>
        hswap a (fun e => hnd'.1 (List.mem_cons_of_mem _ (e ▸ ha))) fun e => hnd'.2.1 (e ▸ ha)
      rw [hl, List.map_append, List.map_cons, List.map_cons, h1, h2, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    refine (legs_self (D.permLegs (Equiv.swap p q)) t f).trans (Eq.trans ?_ (legs_self D t f).symm)
    change lapSort f ((D.legs t).map (Equiv.swap p q)) = lapSort f (D.legs t)
    rw [hmap, hl]
    exact (lapSort_stu_of_ne f h l₁ l₂).symm
  · refine (legs_of_ne (D.permLegs (Equiv.swap p q)) f ht).trans
      (Eq.trans ?_ (legs_of_ne D f ht).symm)
    refine map_eq_self fun a ha => hswap a ?_ ?_
    · rintro rfl
      exact D.legs_disjoint t s ht ha hp
    · rintro rfl
      exact D.legs_disjoint t s ht ha hq

end Lift

theorem mem_sheetChoices [NeZero n] {D : TangleDiagram S} {s : S} {f : D.L → Fin n} :
    f ∈ sheetChoices D s n ↔ ∀ l, l ∉ D.legs s → f l = 0 := by
  simp [sheetChoices]

/-- The lifts of a diagram in which two legs are merged. -/
theorem sum_sheetChoices_fuse [NeZero n] (D : TangleDiagram S) (s : S) {p q : D.L} (hpq : p ≠ q)
    (hs : q ∈ D.legs s → p ∈ D.legs s) (hs' : p ∈ D.legs s → q ∈ D.legs s)
    {M : Type*} [AddCommMonoid M] (F : ({l : D.L // l ≠ q} → Fin n) → M) :
    ∑ g ∈ sheetChoices (D.fuse p q hpq) s n, F g =
      ∑ f ∈ sheetChoices D s n, if f q = f p then F fun j => f j.1 else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g l => if h : l ≠ q then g ⟨l, h⟩ else g ⟨p, hpq⟩)
    (fun f j => f j.1) (fun g hg => ?_) (fun f hf => ?_) (fun g _ => ?_) (fun f hf => ?_)
    fun g _ => ?_
  · rw [mem_sheetChoices] at hg
    rw [Finset.mem_filter, mem_sheetChoices]
    refine ⟨fun l hl => ?_, by simp [hpq]⟩
    by_cases h : l ≠ q
    · rw [dif_pos h]
      exact hg ⟨l, h⟩ fun h' => hl ((mem_fuse_legs D hpq s ⟨l, h⟩).1 h')
    · rw [dif_neg h]
      rw [not_not] at h
      subst h
      exact hg ⟨p, hpq⟩ fun h' => hl (hs' ((mem_fuse_legs D hpq s ⟨p, hpq⟩).1 h'))
  · rw [Finset.mem_filter, mem_sheetChoices] at hf
    rw [mem_sheetChoices]
    exact fun l hl => hf.1 l.1 fun h' => hl ((mem_fuse_legs D hpq s l).2 h')
  · funext j
    exact dif_pos j.2
  · rw [Finset.mem_filter] at hf
    funext l
    by_cases h : l ≠ q
    · exact dif_pos h
    · rw [not_not] at h
      subst h
      simp [hf.2]
  · refine congrArg F (funext fun j => ?_)
    change g j = if h : j.1 ≠ q then g ⟨j.1, h⟩ else g ⟨p, hpq⟩
    rw [dif_pos j.2]
    rfl

variable [DecidableEq S]

variable [NeZero n] {k : Type*} [CommRing k] {κ : S → SiteKind} {s : S}

theorem liftSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    sheetLiftSum k κ s n (D.swapSlots v i j) = - sheetLiftSum k κ s n D := by
  exact (Finset.sum_congr rfl fun f _ => of_swapSlots (sheetLift D s f) v hij).trans
    (Finset.sum_neg_distrib _)

theorem liftSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    sheetLiftSum k κ s n D = sheetLiftSum k κ s n (D.ihxSwap v w 1 hD (by decide)) +
      sheetLiftSum k κ s n (D.ihxSwap v w 2 hD (by decide)) := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  exact Finset.sum_congr rfl fun f _ => of_ihx (sheetLift D s f) hD hvw

theorem liftSum_stu (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    sheetLiftSum k κ s n (D.fuse p q hpq) =
      sheetLiftSum k κ s n D - sheetLiftSum k κ s n (D.permLegs (Equiv.swap p q)) := by
  have hp : p ∈ D.legs t := by simp [hl]
  have hq : q ∈ D.legs t := by simp [hl]
  have hts : ∀ a ∈ D.legs t, a ∈ D.legs s → t = s := fun a h h' =>
    by_contra fun hts => D.legs_disjoint t s hts h h'
  have hchoices : sheetChoices (D.permLegs (Equiv.swap p q)) s n = sheetChoices D s n :=
    Finset.ext fun f => mem_sheetChoices.trans ((forall_congr' fun l =>
      imp_congr_left (not_congr (map_swap_perm D hl).mem_iff)).trans
        (mem_sheetChoices (D := D) (f := f)).symm)
  have h1 : sheetLiftSum k κ s n (D.permLegs (Equiv.swap p q)) =
      ∑ f ∈ sheetChoices D s n, of k κ (sheetLift (D.permLegs (Equiv.swap p q)) s f) := by
    rw [← hchoices]
    rfl
  rw [h1, sheetLiftSum, sheetLiftSum, ← Finset.sum_sub_distrib]
  refine (sum_sheetChoices_fuse D s hpq (fun h => hts q hq h ▸ hp) (fun h => hts p hp h ▸ hq)
    fun g => of k κ (sheetLift (D.fuse p q hpq) s g)).trans (Finset.sum_congr rfl fun f hf => ?_)
  by_cases h : f q = f p
  · have hσ : f ∘ Equiv.swap p q = f := by
      funext x
      rcases eq_or_ne x p with rfl | hxp
      · rw [Function.comp_apply, Equiv.swap_apply_left, h]
      rcases eq_or_ne x q with rfl | hxq
      · rw [Function.comp_apply, Equiv.swap_apply_right, h]
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxp hxq]
    obtain ⟨A, B, hAB⟩ := exists_legs_eq D s t h.symm hl
    exact (if_pos h).trans ((congrArg (of k κ) (sheetLift_fuse D s f hpq).symm).trans
      ((of_stu (sheetLift D s f) hpq ht hAB).trans (congrArg (of k κ (sheetLift D s f) - of k κ ·)
        (sheetLift_permLegs D s hσ).symm)))
  · have hs : t = s := by
      by_contra hs
      rw [mem_sheetChoices] at hf
      exact h ((hf q fun h' => hs (hts q hq h')).trans (hf p fun h' => hs (hts p hp h')).symm)
    subst hs
    rw [if_neg h, sheetLift_permLegs_swap D t (fun h' => h h'.symm) hl, sub_self]

theorem liftSum_link (D : TangleDiagram S) (t : S) (ℓ : D.L) (hts : t ≠ s)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then sheetLiftSum k κ s n (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have hs : ∀ a ∈ D.legs t, a ∉ D.legs s := fun a h h' => D.legs_disjoint t s hts h h'
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then sheetLiftSum k κ s n (D.fuse v.1 ℓ v.2) else 0) =
        ∑ f ∈ sheetChoices D s n, if v.1 ∈ D.legs t then
          of k κ (sheetLift (D.fuse v.1 ℓ v.2) s fun j : {l : D.L // l ≠ ℓ} => f j.1) else 0 := by
    intro v
    by_cases hv : v.1 ∈ D.legs t
    · refine (if_pos hv).trans ((sum_sheetChoices_fuse D s v.2 (fun h => absurd h (hs _ hℓ))
        (fun h => absurd h (hs _ hv)) fun g => of k κ (sheetLift (D.fuse v.1 ℓ v.2) s g)).trans
          (Finset.sum_congr rfl fun f hf => ?_))
      rw [mem_sheetChoices] at hf
      rw [if_pos ((hf _ (hs _ hℓ)).trans (hf _ (hs _ hv)).symm), if_pos hv]
    · rw [if_neg hv]
      exact (Finset.sum_eq_zero fun f _ => if_neg hv).symm
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  have hlegs : (sheetLift D s f).legs t = D.legs t := legs_of_ne D f hts
  refine (Finset.sum_congr rfl fun v _ => ?_).trans
    (of_link (k := k) (sheetLift D s f) ht (hlegs ▸ hℓ : ℓ ∈ (sheetLift D s f).legs t))
  by_cases hv : v.1 ∈ D.legs t
  · exact (if_pos hv).trans ((congrArg (of k κ) (sheetLift_fuse D s f v.2).symm).trans
      (if_pos (hlegs ▸ hv : v.1 ∈ (sheetLift D s f).legs t)).symm)
  · exact (if_neg hv).trans (if_neg (hlegs ▸ hv : v.1 ∉ (sheetLift D s f).legs t)).symm

/-- At a circle, moving the first leg of the list to its end does not change the sum: the leg goes
to the next sheet. -/
theorem sum_setLegs_cons (hs : κ s = SiteKind.circle) (D : TangleDiagram S) {a : D.L}
    {l : List D.L} (h : (a :: l).Perm (D.legs s)) :
    ∑ f ∈ sheetChoices D s n, of k κ (D.setLegs s (lapSort f (a :: l))) =
      ∑ f ∈ sheetChoices D s n, of k κ (D.setLegs s (lapSort f (l ++ [a]))) := by
  have ha : a ∉ l := (List.nodup_cons.mp (h.nodup_iff.mpr (D.legs_nodup s))).1
  have has : a ∈ D.legs s := h.mem_iff.1 (List.mem_cons_self ..)
  let e : (D.L → Fin n) ≃ (D.L → Fin n) :=
    { toFun := fun f => Function.update f a (finRotate n (f a))
      invFun := fun f => Function.update f a ((finRotate n).symm (f a))
      left_inv := fun f => by
        beta_reduce
        rw [Function.update_self, Equiv.symm_apply_apply, Function.update_idem,
          Function.update_eq_self]
      right_inv := fun f => by
        beta_reduce
        rw [Function.update_self, Equiv.apply_symm_apply, Function.update_idem,
          Function.update_eq_self] }
  refine (Finset.sum_equiv e (fun f => ?_) fun f _ => ?_).symm
  · rw [mem_sheetChoices, mem_sheetChoices]
    refine forall_congr' fun l => imp_congr_right fun hl => ?_
    have hla : l ≠ a := fun e => hl (e ▸ has)
    rw [show e f l = f l from Function.update_of_ne hla ..]
  · change _ = of k _ (D.setLegs s (lapSort (Function.update f a (finRotate n (f a))) (a :: l)))
    rcases lapSort_cons_update_finRotate f ha with h1 | ⟨m, h1, h2⟩
    · rw [h1]
    · have hm : (a :: m).Perm (D.legs s) := h1 ▸ (lapSort_perm _ _).trans h
      rw [h1, h2]
      exact of_iso (Iso.setLegs_rotate D hs hm)

theorem sum_setLegs_rotate (hs : κ s = SiteKind.circle) (D : TangleDiagram S) (j : ℕ) :
    ∀ {l : List D.L}, l.Perm (D.legs s) →
      ∑ f ∈ sheetChoices D s n, of k κ (D.setLegs s (lapSort f (l.rotate j))) =
        ∑ f ∈ sheetChoices D s n, of k κ (D.setLegs s (lapSort f l)) := by
  induction j with
  | zero =>
    intro l _
    rw [List.rotate_zero]
  | succ j ih =>
    intro l hl
    cases l with
    | nil => rw [List.rotate_nil]
    | cons a l =>
      rw [List.rotate_cons_succ, ih ((List.perm_append_singleton a l).trans hl)]
      exact (sum_setLegs_cons hs D hl).symm

theorem liftSum_iso (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D E : TangleDiagram S)
    (h : Iso κ D E) : sheetLiftSum k κ s n E = sheetLiftSum k κ s n D := by
  obtain ⟨fV, g, hgraph, hlegs⟩ := h
  obtain ⟨m, hm, hE, hsum⟩ : ∃ m : List D.L, m.Perm (D.legs s) ∧ E.legs s = m.map g ∧
      ∑ f ∈ sheetChoices D s n, of k κ (D.setLegs s (lapSort f m)) = sheetLiftSum k κ s n D := by
    have h := hlegs s
    rcases hs with hs | hs <;> rw [hs] at h
    · exact ⟨D.legs s, List.Perm.refl _, h, rfl⟩
    · obtain ⟨j, hj⟩ := List.IsRotated.symm h
      exact ⟨(D.legs s).rotate j, List.rotate_perm _ _, by rw [List.map_rotate, hj],
        sum_setLegs_rotate hs D j (List.Perm.refl _)⟩
  rw [← hsum, sheetLiftSum]
  refine (Finset.sum_equiv (Equiv.arrowCongr g (Equiv.refl (Fin n)))
    (fun f => ?_) fun f _ => ?_).symm
  · rw [mem_sheetChoices, mem_sheetChoices]
    refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
    · refine H (g.symm l) fun h' => hl ?_
      rw [hE, List.mem_map]
      exact ⟨_, hm.mem_iff.2 h', g.apply_symm_apply l⟩
    · have h1 := H (g l) fun h' => hl (by
        rw [hE, List.mem_map_of_injective g.injective] at h'
        exact hm.mem_iff.1 h')
      simpa using h1
  · refine (of_iso (k := k) (κ := κ) (D := D.setLegs s (lapSort f m))
      (E := sheetLift E s (Equiv.arrowCongr g (Equiv.refl (Fin n)) f))
      ⟨fV, g, hgraph, fun t => ?_⟩).symm
    by_cases ht : t = s
    · subst ht
      have h1 : (sheetLift E t (Equiv.arrowCongr g (Equiv.refl (Fin n)) f)).legs t =
          ((D.setLegs t (lapSort f m)).legs t).map g := by
        rw [legs_self, setLegs_legs_self D ((lapSort_perm f m).trans hm), hE, lapSort_map]
        have hf : (Equiv.arrowCongr g (Equiv.refl (Fin n)) f) ∘ g = f := by
          funext x
          simp
        rw [hf]
      rw [h1]
      rcases hs with hs | hs <;> rw [hs]
      · rfl
      · exact List.IsRotated.refl _
    · rw [legs_of_ne E _ ht, setLegs_legs_of_ne D _ ht]
      exact hlegs t

end Published3.SheetLift
