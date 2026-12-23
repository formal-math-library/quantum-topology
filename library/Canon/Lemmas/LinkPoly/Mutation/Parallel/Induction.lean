/-
Normal forms with one pairing and one order agree on all outsides.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Falling
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Intersection

/-!
# Normal forms with one pairing agree

By induction on the crossings inside and then outside, normal forms with one pairing and one
order of the exits agree on every outside: for the order of the visits they do, and exchanges of
neighbours keep this.  An exchange of two neighbours whose chords are not interlaced does not
change the functional, so only the type of the order matters.

## Main statements

* `LinkPoly.Mutation.MarkedCode.smallAgree`: normal forms with one pairing agree.
* `LinkPoly.Mutation.MarkedCode.value_normalCode_eq_of_interlaced`: normal forms of one code with
  one order on interlaced chords have one functional.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

variable {N : ℕ} [NeZero N]

/-- Chords without common ends that are not interlaced have intersection number zero. -/
theorem chordSign_eq_zero_of_not_interlaced {p q p' q' : ZMod N} (hpp : p' ≠ p) (hpq : p' ≠ q)
    (hqp : q' ≠ p) (hqq : q' ≠ q) (h : ¬ Interlaced p q p' q') : chordSign p q p' q' = 0 := by
  rw [chordSign_eq_zero_iff, val_sub_eq_ite, val_sub_eq_ite, val_sub_eq_ite]
  have h1 : p'.val ≠ p.val := fun e => hpp (ZMod.val_injective N e)
  have h2 : p'.val ≠ q.val := fun e => hpq (ZMod.val_injective N e)
  have h3 : q'.val ≠ p.val := fun e => hqp (ZMod.val_injective N e)
  have h4 : q'.val ≠ q.val := fun e => hqq (ZMod.val_injective N e)
  have := p.val_lt
  have := q.val_lt
  have := p'.val_lt
  have := q'.val_lt
  simp only [Interlaced, Between, not_not] at h
  split_ifs <;> omega

namespace MarkedCode

variable {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {z δ : R} {T T' U : MarkedCode N}
  {n : ℕ} {dir : ZMod N → Bool} {σ : ZMod N → ZMod N} {κ μ : ZMod N → ℕ}

/-- **Agreement on every outside**, if the normal forms with fewer crossings agree. -/
theorem normalAgree_of_smallAgree (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n) (hκ : ∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q')
    (U : MarkedCode N) : NormalAgree a z δ n dir σ κ U := by
  induction hm : U.code.numCrossings using Nat.strong_induction_on generalizing U κ with
  | _ m ih =>
    subst hm
    intro T T' f f' hT hT' hp hp' hf hf'
    by_cases hmatch : T.Matches U
    swap
    · have hmatch' : ¬ T'.Matches U := fun h =>
        hmatch fun p => ((hp.dir_eq p).trans (hp'.dir_eq p).symm).trans (h p)
      have e1 : value a z δ (T.normalCode κ (fun _ => false) f) U = 0 := dif_neg hmatch
      have e2 : value a z δ (T'.normalCode κ (fun _ => false) f') U = 0 := dif_neg hmatch'
      unfold AgreeAt
      rw [e1, e2, mul_zero, mul_zero]
    · obtain ⟨μ, hμ, hbase⟩ := exists_normalAgree_visit (n := n) hδ hp hmatch fun o c hc κ' hκ' =>
        ih _ (by
          have := numCrossings_smoothed_add_one (U.setOver false o).diagram c
          change ((U.setOver false o).smoothAt c hc.1).code.numCrossings + 1 =
            U.code.numCrossings at this
          omega) hκ' _ rfl
      let s := Finset.univ.filter fun q : ZMod N => dir q = false
      have hs : ∀ {q}, q ∈ s ↔ dir q = false := fun {q} => by simp [s]
      have hinj : ∀ ν : ZMod N → ℕ, Set.InjOn ν s →
          ∀ q q', dir q = false → dir q' = false → ν q = ν q' → q = q' :=
        fun ν hν q q' hq hq' e => hν (hs.2 hq) (hs.2 hq') e
      refine forall_of_swap_neighbours s (fun ν => NormalAgree a z δ n dir σ ν U)
        (fun q hq q' hq' e => hμ q q' (hs.1 hq) (hs.1 hq') e)
        (fun ν ν' _ _ hord h => h.congr fun q q' hq hq' => hord q (hs.2 hq) q' (hs.2 hq'))
        hbase (fun ν hν u hu w hw huw hnb _ hprev => ?_) κ
        (fun q hq q' hq' e => hκ q q' (hs.1 hq) (hs.1 hq') e) T T' f f' hT hT' hp hp' hf hf'
      exact normalAgree_of_falling hδ hδ0 hn (hinj ν hν) fun X X' g g' hX hX' hq hq' hg hg' =>
        hprev.agreeAt_falling_swap hδ hδ0 hn (hinj ν hν) (hs.1 hu) (hs.1 hw) huw
          (fun x hx => hnb x (hs.2 hx)) hX hX' hq hq' hg hg'

/-- **Normal forms with one pairing and one order agree.** -/
theorem smallAgree (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0) :
    ∀ n, SmallAgree N a z δ n
  | 0 => fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun _ _ _ T T' f f' hT hT' hp hp' hκ hf hf' U =>
    normalAgree_of_smallAgree hδ hδ0 (smallAgree hδ hδ0 n) hκ U T T' f f' (by omega) (by omega)
      hp hp' hf hf'

/-- **The functional of a normal form depends on the type of the order alone.**  Numbers of the
exits that order the exits of interlaced chords alike give one functional. -/
theorem value_normalCode_eq_of_interlaced (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hμ : ∀ q q', T.dir q = false → T.dir q' = false → μ q = μ q' → q = q')
    (hord : ∀ p p', T.dir p = true → T.dir p' = true →
      Interlaced p (T.exitPoint (T.mark p, 0)) p' (T.exitPoint (T.mark p', 0)) →
      (κ (T.exitPoint (T.mark p, 0)) < κ (T.exitPoint (T.mark p', 0)) ↔
        μ (T.exitPoint (T.mark p, 0)) < μ (T.exitPoint (T.mark p', 0))))
    {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) (U : MarkedCode N) :
    value a z δ (T.normalCode κ (fun _ => false) f) U =
      value a z δ (T.normalCode μ (fun _ => false) f) U := by
  let σ : ZMod N → ZMod N := fun p => T.exitPoint (T.mark p, 0)
  let s := Finset.univ.filter fun q : ZMod N => T.dir q = false
  have hs : ∀ {q}, q ∈ s ↔ T.dir q = false := fun {q} => by simp [s]
  have hinj : ∀ ν : ZMod N → ℕ, Set.InjOn ν s →
      ∀ q q', T.dir q = false → T.dir q' = false → ν q = ν q' → q = q' :=
    fun ν hν q q' hq hq' e => hν (hs.2 hq) (hs.2 hq') e
  have hp : T.HasPairing T.dir σ := ⟨fun _ => rfl, fun _ => rfl⟩
  refine forall_of_swap_neighbours s (fun ν => (∀ p p', T.dir p = true → T.dir p' = true →
      Interlaced p (σ p) p' (σ p') → (ν (σ p) < ν (σ p') ↔ μ (σ p) < μ (σ p'))) →
      value a z δ (T.normalCode ν (fun _ => false) f) U =
        value a z δ (T.normalCode μ (fun _ => false) f) U)
    (fun q hq q' hq' e => hμ q q' (hs.1 hq) (hs.1 hq') e) ?_ (fun _ => rfl) ?_ κ
    (fun q hq q' hq' e => hκ q q' (hs.1 hq) (hs.1 hq') e) hord
  · intro ν ν' _ _ e h h'
    have hout : ∀ p, T.dir p = true → σ p ∈ s := fun p _ =>
      hs.2 (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
    rw [← normalCode_congr (T := T) (κ := ν) (κ' := ν') fun q q' hq hq' =>
      e q (hs.2 hq) q' (hs.2 hq')]
    exact h fun p p' h1 h2 hi =>
      (e _ (hout p h1) _ (hout p' h2)).trans (h' p p' h1 h2 hi)
  intro ν hν u hu w hw huw hnb hμwu ih hord'
  obtain ⟨p, hpd, hpu⟩ := (exitPoint_bijOn (T := T)).surjOn (hs.1 hu)
  obtain ⟨p', hpd', hpw⟩ := (exitPoint_bijOn (T := T)).surjOn (hs.1 hw)
  have hne : u ≠ w := fun e => by rw [e] at huw; exact lt_irrefl _ huw
  have hpp : p ≠ p' := fun e => hne (hpu.symm.trans (e ▸ hpw))
  have hni : ¬ Interlaced p u p' w := fun hi => by
    have := hord' p p' hpd hpd' (by rwa [show σ p = u from hpu, show σ p' = w from hpw])
    rw [show σ p = u from hpu, show σ p' = w from hpw] at this
    exact absurd (this.1 huw) (by omega)
  have hdir : ∀ {x y}, T.dir x = true → T.dir y = false → y ≠ x := fun hx hy e => by
    rw [e, hx] at hy; cases hy
  have hs0 : chordSign p u p' w = 0 := chordSign_eq_zero_of_not_interlaced hpp.symm
    (hdir hpd' (hs.1 hu)).symm (hdir hpd (hs.1 hw)) hne.symm hni
  let ν' := ν ∘ Equiv.swap u w
  have hmaps : ∀ x ∈ s, Equiv.swap u w x ∈ s := fun x hx => by
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [hw, hu, hx]
  have hν' : Set.InjOn ν' s := fun x hx y hy e =>
    (Equiv.swap u w).injective (hν (hmaps x hx) (hmaps y hy) e)
  have hnb' : ∀ x, T.dir x = false → ¬ (ν u < ν x ∧ ν x < ν w) := fun x hx => hnb x (hs.2 hx)
  have hκν := hinj ν hν
  have hn := smallAgree (N := N) hδ hδ0 T.code.numCrossings
  have hself : ∀ (ρ : ZMod N → ℕ), Set.InjOn ρ s → ∀ φ,
      value a z δ (T.normalCode ρ (fun _ => false) f) U =
        value a z δ (T.normalCode ρ φ f) U := fun ρ hρ φ => by
    have e : AgreeAt a z δ U (T.normalCode ρ φ f) (T.normalCode ρ (fun _ => false) f) :=
      (normalAgree_of_smallAgree hδ hδ0 hn (hinj ρ hρ) U).agreeAt_falling hδ hδ0 hn
        (hinj ρ hρ) le_rfl hp hf
    unfold AgreeAt at e
    rw [freeCount_setOver, freeCount_setOver] at e
    exact (mul_left_cancel₀ (pow_ne_zero _ hδ0) e).symm
  rw [hself ν hν fun x => decide (x = w),
    value_falling_swap hδ hδ0 hn le_rfl hκν hpd hpd' hpu hpw huw hnb' hs0 hf U,
    ← hself ν' hν']
  refine ih fun q q' hq hq' hi => ?_
  rw [← hord' q q' hq hq' hi]
  have hσ : ∀ {r}, T.dir r = true → σ r ∈ s := fun {r} _ =>
    hs.2 (exitPoint_spec (region_mark_zero r) (onArc_mark r)).1
  refine lt_comp_swap_iff hν hu hw hnb huw (hσ hq) (hσ hq') ?_ ?_
  · rintro ⟨e1, e2⟩
    exact hni (by
      rwa [exitPoint_injOn hq hpd (e1.trans hpu.symm), exitPoint_injOn hq' hpd' (e2.trans hpw.symm),
        show σ p = u from hpu, show σ p' = w from hpw] at hi)
  · rintro ⟨e1, e2⟩
    refine hni ?_
    rw [exitPoint_injOn hq hpd' (e1.trans hpw.symm), exitPoint_injOn hq' hpd (e2.trans hpu.symm),
      show σ p = u from hpu, show σ p' = w from hpw] at hi
    have h1 : p'.val ≠ p.val := fun e => hpp.symm (ZMod.val_injective N e)
    have h2 : p'.val ≠ u.val := fun e => hdir hpd' (hs.1 hu) (ZMod.val_injective N e).symm
    have h3 : w.val ≠ p.val := fun e => hdir hpd (hs.1 hw) (ZMod.val_injective N e)
    have h4 : w.val ≠ u.val := fun e => hne.symm (ZMod.val_injective N e)
    simp only [Interlaced, Between] at hi ⊢
    omega

end MarkedCode

end Mutation

end LinkPoly
