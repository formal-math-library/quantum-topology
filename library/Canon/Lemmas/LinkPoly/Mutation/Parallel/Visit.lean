/-
Numbers of the exits in the order in which the strands of a glued code visit them.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Normal
import Canon.Lemmas.LinkPoly.MarkingExists

/-!
# The order of the visits

The strands through the circle of a glued code visit the exits of the inside in turn: from an
exit the strand outside leads to an entry, and the arc inside from there to the next exit.  Times
along these cycles number the exits so that rising normal forms of all insides with one pairing
are stacked on the outside with matching over strands.  A numbering of finitely many exits can be
brought into any other order by exchanges of neighbouring numbers that lessen the disorder.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.outerOver`: the over strands outside that agree with the keys.

## Main statements

* `LinkPoly.Mutation.MarkedCode.exitComponent_eq_iff_sameCycle`: one component of a glued code
  is one cycle of exits.
* `LinkPoly.Mutation.MarkedCode.exists_isStacked_visit`: numbers of the exits with which rising
  normal forms are stacked.
* `LinkPoly.Mutation.forall_of_swap_neighbours`: sorting by exchanges of neighbours.
* `LinkPoly.Mutation.MarkedCode.normalCode_congr`: normal forms depend on the order alone.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

/-- Exchanging two neighbouring numbers keeps the order of all other pairs. -/
theorem lt_comp_swap_iff {α : Type*} [DecidableEq α] {s : Finset α} {κ : α → ℕ}
    (hκ : Set.InjOn κ s) {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hnb : ∀ c ∈ s, ¬ (κ a < κ c ∧ κ c < κ b)) (hab : κ a < κ b) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) (hne : ¬ (x = a ∧ y = b)) (hne' : ¬ (x = b ∧ y = a)) :
    κ (Equiv.swap a b x) < κ (Equiv.swap a b y) ↔ κ x < κ y := by
  have hx' : κ x ≤ κ a ∨ κ b ≤ κ x := by have := hnb x hx; omega
  have hy' : κ y ≤ κ a ∨ κ b ≤ κ y := by have := hnb y hy; omega
  have hxa : x ≠ a → κ x ≠ κ a := fun n e => n (hκ hx ha e)
  have hxb : x ≠ b → κ x ≠ κ b := fun n e => n (hκ hx hb e)
  have hya : y ≠ a → κ y ≠ κ a := fun n e => n (hκ hy ha e)
  have hyb : y ≠ b → κ y ≠ κ b := fun n e => n (hκ hy hb e)
  clear hnb hκ
  simp only [Equiv.swap_apply_def]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : y = a <;> by_cases h4 : y = b <;>
    simp_all <;> omega

/-- **Sorting by exchanges of neighbours.**  A property of numberings of a finite set that
depends only on their order, holds of `μ`, and passes to a numbering from the one with two
neighbouring numbers exchanged whenever `μ` orders these two the other way, holds of all
numberings. -/
theorem forall_of_swap_neighbours {α : Type*} [DecidableEq α] (s : Finset α)
    (P : (α → ℕ) → Prop) {μ : α → ℕ} (hμ : Set.InjOn μ s)
    (hcongr : ∀ κ κ' : α → ℕ, Set.InjOn κ s → Set.InjOn κ' s →
      (∀ x ∈ s, ∀ y ∈ s, κ x < κ y ↔ κ' x < κ' y) → P κ → P κ')
    (hbase : P μ)
    (hstep : ∀ κ : α → ℕ, Set.InjOn κ s → ∀ a ∈ s, ∀ b ∈ s, κ a < κ b →
      (∀ c ∈ s, ¬ (κ a < κ c ∧ κ c < κ b)) → μ b < μ a → P (κ ∘ Equiv.swap a b) → P κ)
    (κ : α → ℕ) (hκ : Set.InjOn κ s) : P κ := by
  classical
  let inv : (α → ℕ) → Finset (α × α) := fun κ =>
    (s ×ˢ s).filter fun q => κ q.1 < κ q.2 ∧ μ q.2 < μ q.1
  suffices key : ∀ n, ∀ κ : α → ℕ, Set.InjOn κ s → (inv κ).card = n → P κ from key _ κ hκ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ hκ hn
    rcases (inv κ).eq_empty_or_nonempty with h0 | h0
    · refine hcongr μ κ hμ hκ (fun x hx y hy => ⟨fun h => ?_, fun h => ?_⟩) hbase
      · by_contra hle
        rcases eq_or_lt_of_le (not_lt.1 hle) with e | e
        · rw [hκ hy hx e] at h
          exact lt_irrefl _ h
        · have hm : (y, x) ∈ inv κ := by simp [inv, hx, hy, e, h]
          rw [h0] at hm
          exact Finset.notMem_empty _ hm
      · by_contra hle
        rcases eq_or_lt_of_le (not_lt.1 hle) with e | e
        · rw [hμ hy hx e] at h
          exact lt_irrefl _ h
        · have hm : (x, y) ∈ inv κ := by simp [inv, hx, hy, e, h]
          rw [h0] at hm
          exact Finset.notMem_empty _ hm
    · obtain ⟨⟨a, b⟩, hq, hmin⟩ := (inv κ).exists_min_image (fun q => κ q.2 - κ q.1) h0
      simp only [inv, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨ha, hb⟩, hab, hba⟩ := hq
      have hnb : ∀ c ∈ s, ¬ (κ a < κ c ∧ κ c < κ b) := by
        rintro c hc ⟨h1, h2⟩
        by_cases hca : μ c < μ a
        · have := hmin (a, c) (by simp [inv, ha, hc, h1, hca])
          dsimp only at this
          omega
        · have := hmin (c, b) (by simp [inv, hc, hb, h2]; omega)
          dsimp only at this
          omega
      have hmaps : ∀ x ∈ s, Equiv.swap a b x ∈ s := fun x hx => by
        rw [Equiv.swap_apply_def]
        split_ifs
        exacts [hb, ha, hx]
      have hκ' : Set.InjOn (κ ∘ Equiv.swap a b) s := fun x hx y hy e =>
        (Equiv.swap a b).injective (hκ (hmaps x hx) (hmaps y hy) e)
      refine hstep κ hκ a ha b hb hab hnb hba (ih _ ?_ _ hκ' rfl)
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
        ⟨(a, b), by simp [inv, ha, hb, hab, hba], by simp [inv]; omega⟩)
      rintro ⟨x, y⟩ hxy
      simp only [inv, Finset.mem_filter, Finset.mem_product, Function.comp_apply] at hxy ⊢
      obtain ⟨⟨hx, hy⟩, hlt, hμlt⟩ := hxy
      refine ⟨⟨hx, hy⟩, (lt_comp_swap_iff hκ ha hb hnb hab hx hy ?_ ?_).1 hlt, hμlt⟩
      · rintro ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
        omega
      · rintro ⟨rfl, rfl⟩
        omega

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T U : MarkedCode N}

variable (U) in
/-- The over strands outside that agree with the keys, all blocks beginning at the entry. -/
noncomputable def outerOver (κ : ZMod N → ℕ) (f' : U.flip.code.Dart → ℕ) (c : U.code.Crossing) :
    Bool :=
  decide (U.outerKey κ (fun _ => 0) f' (U.reflectDart (c, 1)) <
    U.outerKey κ (fun _ => 0) f' (U.reflectDart (c, 0)))

/-- The keys outside do not depend on the over strands. -/
theorem outerKey_setOver (b : Bool) (o : U.code.Crossing → Bool) (κ : ZMod N → ℕ)
    (s : ZMod N → ZMod 4) (f' : U.flip.code.Dart → ℕ) (x : U.flip.code.Dart) :
    (U.setOver b o).outerKey κ s f' x = U.outerKey κ s f' x := by
  unfold outerKey
  refine if_congr ?_ ?_ rfl
  · exact Iff.rfl
  · have e1 : (U.setOver b o).flip.exitPoint x = U.flip.exitPoint x := rfl
    have e2 : (U.setOver b o).flip.toExit x = U.flip.toExit x := rfl
    rw [e1, e2]

/-- The cycles of exits of a permutation that follows the strands outside and the arcs inside
are the components of the glued code. -/
theorem exitComponent_eq_iff_sameCycle (h : T.Matches U)
    (σ : Equiv.Perm {q : ZMod N // T.dir q = false})
    (hσ : ∀ p, T.dir p = true → ∀ x : {q : ZMod N // T.dir q = false},
      x.1 = U.flip.exitPoint (U.mark p, 0) → (σ x).1 = T.exitPoint (T.mark p, 0))
    (q q' : {q : ZMod N // T.dir q = false}) :
    exitComponent (T := T) (U := U) h q.1 = exitComponent (T := T) (U := U) h q'.1 ↔
      σ.SameCycle q q' := by
  have hstep : ∀ x, exitComponent (T := T) (U := U) h x.1 =
      exitComponent (T := T) (U := U) h (σ x).1 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := (exitPoint_bijOn (T := U.flip)).surjOn
      (show x.1 ∈ {q | U.flip.dir q = false} from (dir_flip_eq h x.1).trans x.2)
    have hp' : T.dir p = true := (dir_flip_eq h p).symm.trans hp
    have e1 := componentOf_glueOuter h (region_mark_two (U := U) p)
      (by rw [reflectDart_mark_two]; exact onArc_mark (T := U.flip) p)
    have e2 := componentOf_glue_mark h p
    have e3 := componentOf_glueInner h (region_mark_zero (T := T) p) (onArc_mark p)
    simp only [reflectDart_mark_two] at e1
    rw [hσ p hp' x hpx.symm, ← hpx]
    exact e1.symm.trans (e2.symm.trans e3)
  constructor
  · intro e
    have e' := (outerSetoid_iff h ⟨(U.mark q.1, 2), region_mark_two _⟩
      ⟨(U.mark q'.1, 2), region_mark_two _⟩).1 e
    have hdir : ∀ z : {d : U.code.Dart // U.region d = some false},
        U.flip.OnArc (U.reflectDart z.1) →
        T.dir (U.flip.exitPoint (U.reflectDart z.1)) = false := fun z hz =>
      (dir_flip_eq h _).symm.trans
        (exitPoint_spec (T := U.flip) (flip_of_region_false z.2).1 hz).1
    let F : {d : U.code.Dart // U.region d = some false} →
        Option (Quotient (Equiv.Perm.SameCycle.setoid σ)) := fun z =>
      if hz : U.flip.OnArc (U.reflectDart z.1) then
        some (Quotient.mk _ ⟨_, hdir z hz⟩) else none
    have hF : ∀ u v, outerSetoid T U u v → F u = F v := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with e | ⟨hu, e⟩ | ⟨p, p', hpq, eu, ev⟩
        · obtain ⟨v, hv⟩ := v
          obtain rfl : v = U.code.edge u.1 := e
          obtain ⟨hr, -, he⟩ := flip_of_region_false u.2
          by_cases ha : U.flip.OnArc (U.reflectDart u.1)
          · have ha' : U.flip.OnArc (U.reflectDart (U.code.edge u.1)) :=
              he ▸ (onArc_edge (T := U.flip) _).2 ha
            simp only [F, dif_pos ha, dif_pos ha', Option.some.injEq]
            exact congrArg _ (Subtype.ext ((exitPoint_edge (T := U.flip) hr ha).symm.trans
              (congrArg U.flip.exitPoint he)))
          · have ha' : ¬ U.flip.OnArc (U.reflectDart (U.code.edge u.1)) := fun k =>
              ha ((onArc_edge (T := U.flip) _).1 (he.symm ▸ k))
            simp only [F, dif_neg ha, dif_neg ha']
        · obtain ⟨v, hv⟩ := v
          obtain rfl : v = U.code.opp u.1 := e
          by_cases ha : U.flip.OnArc (U.reflectDart u.1)
          · have ha' : U.flip.OnArc (U.reflectDart (U.code.opp u.1)) := by
              rw [reflectDart_opp]; exact (onArc_opp (T := U.flip) _).2 ha
            simp only [F, dif_pos ha, dif_pos ha', Option.some.injEq]
            exact congrArg _ (Subtype.ext ((toExit_opp (T := U.flip) _).2.symm.trans
              (congrArg U.flip.exitPoint (reflectDart_opp (T := U) u.1).symm)))
          · have ha' : ¬ U.flip.OnArc (U.reflectDart (U.code.opp u.1)) := by
              rw [reflectDart_opp]; exact fun k => ha ((onArc_opp (T := U.flip) _).1 k)
            simp only [F, dif_neg ha, dif_neg ha']
        · obtain ⟨u, hu⟩ := u
          obtain ⟨v, hv⟩ := v
          subst eu ev
          have hm : ∀ r, U.flip.OnArc (U.reflectDart (U.mark r, 2)) := fun r => by
            rw [reflectDart_mark_two]; exact onArc_mark (T := U.flip) r
          simp only [F, dif_pos (hm p), dif_pos (hm p'), Option.some.injEq]
          cases hp : T.dir p
          · obtain rfl : p = p' := (toExit_mark hp).2.symm.trans hpq
            rfl
          · have hx : T.dir p' = false :=
              hpq ▸ (exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)).1
            refine Quotient.sound (show σ.SameCycle _ _ from ?_)
            have e1 : σ ⟨_, hdir ⟨_, hu⟩ (hm p)⟩ = ⟨p', hx⟩ :=
              Subtype.ext ((hσ p hp _ (congrArg U.flip.exitPoint (reflectDart_mark_two p))).trans hpq)
            rw [show (⟨U.flip.exitPoint (U.reflectDart (U.mark p', 2)), hdir ⟨_, hv⟩ (hm p')⟩ :
              {q : ZMod N // T.dir q = false}) = ⟨p', hx⟩ from
                Subtype.ext ((congrArg U.flip.exitPoint (reflectDart_mark_two p')).trans
                  (toExit_flip_mark h hx).2), ← e1]
            exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl σ _)
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    have hm : ∀ r, U.flip.OnArc (U.reflectDart (U.mark r, 2)) := fun r => by
      rw [reflectDart_mark_two]; exact onArc_mark (T := U.flip) r
    have key := hF _ _ e'
    simp only [F, dif_pos (hm q.1), dif_pos (hm q'.1), Option.some.injEq] at key
    have hq : ∀ r : {q : ZMod N // T.dir q = false},
        (⟨U.flip.exitPoint (U.reflectDart (U.mark r.1, 2)),
          hdir ⟨_, region_mark_two r.1⟩ (hm r.1)⟩ : {q : ZMod N // T.dir q = false}) = r :=
      fun r => Subtype.ext ((congrArg U.flip.exitPoint (reflectDart_mark_two r.1)).trans
        (toExit_flip_mark h r.2).2)
    rw [hq, hq] at key
    exact Quotient.exact key
  · intro hs
    obtain ⟨k, -, rfl⟩ := hs.exists_pow_eq'
    clear hs
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)

/-- Which exits lie on one component depends on the pairings alone. -/
theorem exitComponent_eq_iff_of_pairing (h : T.Matches U) {T₂ : MarkedCode N} (h₂ : T₂.Matches U)
    (hpair : ∀ p, T₂.exitPoint (T₂.mark p, 0) = T.exitPoint (T.mark p, 0)) (q q' : ZMod N) :
    exitComponent (T := T₂) (U := U) h₂ q = exitComponent (T := T₂) (U := U) h₂ q' ↔
      exitComponent (T := T) (U := U) h q = exitComponent (T := T) (U := U) h q' := by
  have e : outerSetoid T₂ U = outerSetoid T U := by
    unfold outerSetoid OuterStep
    simp only [hpair]
  refine (outerSetoid_iff h₂ ⟨_, region_mark_two q⟩ ⟨_, region_mark_two q'⟩).trans ?_
  rw [e]
  exact (outerSetoid_iff h ⟨_, region_mark_two q⟩ ⟨_, region_mark_two q'⟩).symm

/-- Which exits lie on one component does not depend on the over strands. -/
theorem exitComponent_setOver_iff (h : T.Matches U) (b b' : Bool) (o : T.code.Crossing → Bool)
    (o' : U.code.Crossing → Bool) (h' : (T.setOver b o).Matches (U.setOver b' o'))
    (q q' : ZMod N) :
    exitComponent (T := T.setOver b o) (U := U.setOver b' o') h' q =
        exitComponent (T := T.setOver b o) (U := U.setOver b' o') h' q' ↔
      exitComponent (T := T) (U := U) h q = exitComponent (T := T) (U := U) h q' := by
  refine (outerSetoid_iff (T := T.setOver b o) (U := U.setOver b' o') h'
    ⟨_, region_mark_two q⟩ ⟨_, region_mark_two q'⟩).trans ?_
  refine Iff.trans ?_ (outerSetoid_iff h ⟨_, region_mark_two q⟩ ⟨_, region_mark_two q'⟩).symm
  exact Iff.rfl

/-- **Numbers in the order of the visits.**  For an inside and an outside there are numbers of
the exits such that all rising normal forms of insides with that pairing are stacked on the
outside with the over strands that agree with them. -/
theorem exists_isStacked_visit (h : T.Matches U) {f' : U.flip.code.Dart → ℕ}
    (hf' : IsStacking U.flip.code f') :
    ∃ κ : ZMod N → ℕ, (∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') ∧
      ∀ T₂ : MarkedCode N, ∀ hdir : ∀ p, T₂.dir p = T.dir p,
      (∀ p, T₂.exitPoint (T₂.mark p, 0) = T.exitPoint (T.mark p, 0)) →
      ∀ f : T₂.code.Dart → ℕ, IsStacking T₂.code f →
        IsStacked (T := T₂.normalCode κ (fun _ => false) f)
          (U := U.setOver false (U.outerOver κ f')) (fun p => (hdir p).trans (h p)) κ
          (T₂.blockStart fun _ => false) (T₂.place fun _ => false) f f' := by
  classical
  have hTU : {p | U.flip.dir p = true} = {p | T.dir p = true} := by
    ext p
    simp only [Set.mem_ofPred_eq, dir_flip_eq h]
  have hTU' : {q | U.flip.dir q = false} = {q | T.dir q = false} := by
    ext p
    simp only [Set.mem_ofPred_eq, dir_flip_eq h]
  have bU : Set.BijOn (fun p => U.flip.exitPoint (U.mark p, 0)) {p | T.dir p = true}
      {q | T.dir q = false} := by
    have := exitPoint_bijOn (T := U.flip)
    rwa [hTU, hTU'] at this
  let eU := bU.equiv _
  let eT := (exitPoint_bijOn (T := T)).equiv _
  let σ : Equiv.Perm {q : ZMod N // T.dir q = false} := eU.symm.trans eT
  have hσ : ∀ p, T.dir p = true → ∀ x : {q : ZMod N // T.dir q = false},
      x.1 = U.flip.exitPoint (U.mark p, 0) → (σ x).1 = T.exitPoint (T.mark p, 0) := by
    intro p hp x hx
    have e : eU.symm x = ⟨p, hp⟩ := eU.symm_apply_eq.2 (Subtype.ext hx)
    show (eT (eU.symm x)).1 = _
    rw [e]
    rfl
  let base : {q : ZMod N // T.dir q = false} → {q : ZMod N // T.dir q = false} :=
    fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out
  obtain ⟨t, ht, hrise, hsep, -⟩ := exists_cycle_times_of_base σ base
    (fun x => Equiv.Perm.SameCycle.symm
      (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) x))
    (fun x y hxy => congrArg Quotient.out
      (Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) hxy))
    (fun x => x.1.val) (fun x y e => Subtype.ext (ZMod.val_injective N e))
  let κ : ZMod N → ℕ := fun q => if hq : T.dir q = false then t ⟨q, hq⟩ else 0
  have hκt : ∀ q (hq : T.dir q = false), κ q = t ⟨q, hq⟩ := fun q hq => dif_pos hq
  have hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' :=
    fun q q' hq hq' e => congrArg Subtype.val
      (ht ((hκt q hq).symm.trans (e.trans (hκt q' hq'))))
  refine ⟨κ, hκ, fun T₂ hdir hpair f hf => ?_⟩
  let o := U.outerOver κ f'
  have h₂ : T₂.Matches (U.setOver false o) := fun p => (hdir p).trans (h p)
  have hd' : ∀ q, T₂.dir q = false → T.dir q = false := fun q hq => (hdir q).symm.trans hq
  have hσ₂ : ∀ p, T₂.dir p = true →
      ∀ x : {q : ZMod N // T.dir q = false},
      x.1 = U.flip.exitPoint (U.mark p, 0) → (σ x).1 = T₂.exitPoint (T₂.mark p, 0) :=
    fun p hp x hx => (hσ p ((hdir p).symm.trans hp) x hx).trans (hpair p).symm
  have hcyc : ∀ q q' (hq : T.dir q = false) (hq' : T.dir q' = false),
      exitComponent (T := T₂.normalCode κ (fun _ => false) f) (U := U.setOver false o) h₂ q =
        exitComponent (T := T₂.normalCode κ (fun _ => false) f) (U := U.setOver false o) h₂ q' ↔
      σ.SameCycle ⟨q, hq⟩ ⟨q', hq'⟩ := fun q q' hq hq' =>
    ((exitComponent_setOver_iff (T := T₂) (U := U) (fun p => (hdir p).trans (h p)) _ _ _ _ h₂
      q q').trans (exitComponent_eq_iff_of_pairing h _ hpair q q')).trans
      (exitComponent_eq_iff_sameCycle h σ hσ ⟨q, hq⟩ ⟨q', hq'⟩)
  refine isStacked_normalCode (T := T₂) (U := U.setOver false o) h₂
    (fun q q' hq hq' => hκ q q' (hd' q hq) (hd' q' hq')) hf
    ⟨hf'.opp, hf'.injective, hf'.unimodal, hf'.separated⟩ (fun p hp => ?_)
    (fun q₁ q₂ q' h₁ h₂' h₃ e12 h' hlt => ?_) (fun c hc => ?_)
  · have hb : T.dir (U.flip.exitPoint (U.mark p, 0)) = false :=
      bU.mapsTo ((hdir p).symm.trans hp)
    have ha := (exitPoint_spec (region_mark_zero (T := T₂) p) (onArc_mark p)).1
    show T₂.exitPoint (T₂.mark p, 0) = U.flip.exitPoint (U.mark p, 0) ∨
      κ (U.flip.exitPoint (U.mark p, 0)) < κ (T₂.exitPoint (T₂.mark p, 0)) ∨ _
    have e : σ ⟨_, hb⟩ = ⟨_, hd' _ ha⟩ := Subtype.ext (hσ₂ p hp ⟨_, hb⟩ rfl)
    rcases hrise ⟨_, hb⟩ with l | l
    · rw [e] at l
      exact Or.inr (Or.inl (by rwa [hκt _ hb, hκt _ (hd' _ ha)]))
    · refine Or.inr (Or.inr fun q hq hc => ?_)
      have hs := (hcyc q _ (hd' q hq) (hd' _ ha)).1 hc
      rw [← e] at hs
      have l' := (l ⟨q, hd' q hq⟩ ((Equiv.Perm.sameCycle_apply_right.1 hs).symm)).1
      rw [e] at l'
      rwa [hκt _ (hd' _ ha), hκt _ (hd' q hq)]
  · have s12 := (hcyc q₂ q₁ (hd' _ h₂') (hd' _ h₁)).1 e12
    have s13 : ¬ σ.SameCycle ⟨q₁, hd' _ h₁⟩ ⟨q', hd' _ h₃⟩ := fun s =>
      h' ((hcyc q' q₁ (hd' _ h₃) (hd' _ h₁)).2 s.symm)
    rw [hκt _ (hd' _ h₁), hκt _ (hd' _ h₃)] at hlt
    rw [hκt _ (hd' _ h₂'), hκt _ (hd' _ h₃)]
    exact hsep _ _ s13 hlt _ _ s12.symm (Equiv.Perm.SameCycle.refl σ _)
  · rw [outerKey_setOver, outerKey_setOver, oddOver_setOver U hc]
    exact decide_eq_decide.2 Iff.rfl

/-- Prescriptions that agree on the side give one code. -/
theorem setOver_congr {b : Bool} {o o' : T.code.Crossing → Bool}
    (e : ∀ c, T.OnSide b c → o c = o' c) : T.setOver b o = T.setOver b o' := by
  refine T.withOver_congr (funext fun d => ?_) _ _ _ _
  unfold overOf
  split_ifs with hd
  · rw [e _ hd]
  · rfl

/-- Numbers of the exits with one order give one prescription inside. -/
theorem keyOver_congr {κ κ' : ZMod N → ℕ}
    (hord : ∀ q q', T.dir q = false → T.dir q' = false → (κ q < κ q' ↔ κ' q < κ' q'))
    (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ) {c : T.code.Crossing} (hc : T.OnSide true c) :
    T.keyOver κ s g f c = T.keyOver κ' s g f c := by
  have hk : ∀ i : ZMod 4, ∀ κ : ZMod N → ℕ, T.innerKey κ s g f (c, i) =
      if T.OnArc (c, i) then
        stackKey 1 (κ (T.exitPoint (c, i))) ((1 : ZMod 4) - s (T.exitPoint (c, i))).val (g (c, i))
      else stackKey 2 0 0 (f (c, i)) := fun i κ => by
    by_cases ha : T.OnArc (c, i)
    · rw [if_pos ha, innerKey_onSide (d := (c, i)) hc ha]
    · rw [if_neg ha, innerKey_free (by rw [T.region_of_onSide (d := (c, i)) hc]; simp) ha]
  unfold keyOver
  rw [decide_eq_decide, hk, hk, hk, hk]
  by_cases h1 : T.OnArc (c, 1) <;> by_cases h0 : T.OnArc (c, 0) <;>
    simp only [if_pos, if_neg, h1, h0, not_false_iff, stackKey_lt_iff, lt_irrefl, true_and,
      false_or] <;> try omega
  have q1 := (exitPoint_spec (T.region_of_onSide (d := (c, 1)) hc) h1).1
  have q0 := (exitPoint_spec (T.region_of_onSide (d := (c, 0)) hc) h0).1
  have := hord _ _ q1 q0
  have := hord _ _ q0 q1
  omega

/-- **Normal forms depend only on the order of the numbers.** -/
theorem normalCode_congr {κ κ' : ZMod N → ℕ}
    (hord : ∀ q q', T.dir q = false → T.dir q' = false → (κ q < κ q' ↔ κ' q < κ' q'))
    (φ : ZMod N → Bool) (f : T.code.Dart → ℕ) : T.normalCode κ φ f = T.normalCode κ' φ f :=
  setOver_congr fun _ hc => keyOver_congr hord _ _ f hc

end MarkedCode

end Mutation

end LinkPoly
