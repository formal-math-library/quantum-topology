/-
State sums of a diagram with a symmetry of prime order.
-/
import Canon.LinkPoly.Jones
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.LinkPoly.JonesPeriodic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# State sums of periodic diagrams

A diagram `D` covers a diagram `D'` cyclically of order `p` if a permutation of its darts is
respected by the arcs and crossings and has the darts of `D'` as orbits, each of `p` elements.  For
a prime `p` the states that are not symmetric cancel modulo `p` in orbits of `p` states, and each
circle of a state of `D'` lifts to one circle or to `p` circles.

* `StateCircles.natCard_quotient_add_fixed`: the circles upstairs, with `p - 1` times the fixed
  ones, are `p` times the circles downstairs.
* `Diagram.PD.CyclicCover`: the data of the covering.
* `Diagram.PD.CyclicCover.writhe_eq`: the writhe is multiplied by `p`.
* `Diagram.PD.CyclicCover.bracketAt_eq_pow`, `Diagram.PD.CyclicCover.jonesAt_eq_pow`: where `p`
  vanishes and `δ ^ m = 1`, the state sums are `p`th powers, if the circle counts agree modulo `m`.
-/

namespace StateCircles

/-- A function that a map keeps is kept by its iterates. -/
theorem apply_iterate {X Y : Type*} {π : X → Y} {σ : X → X} (h : ∀ d, π (σ d) = π d) (k : ℕ)
    (d : X) : π (σ^[k] d) = π d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h, ih]

variable {H H' : Type*} [Finite H] [Finite H'] {α τ : H → H} {α' τ' : H' → H'} {σ : H → H}
  {π : H → H'} {p : ℕ}

/-- The circles of a cyclic covering of prime order, with `p - 1` times those fixed by the
symmetry, are `p` times the circles downstairs. -/
theorem natCard_quotient_add_fixed (hp : p.Prime) (hσα : ∀ d, σ (α d) = α (σ d))
    (hστ : ∀ d, σ (τ d) = τ (σ d)) (hσp : ∀ d, σ^[p] d = d) (hπα : ∀ d, π (α d) = α' (π d))
    (hπτ : ∀ d, π (τ d) = τ' (π d)) (hsurj : Function.Surjective π) (hπσ : ∀ d, π (σ d) = π d)
    (hfib : ∀ d e, π d = π e → ∃ k, σ^[k] d = e) :
    numCircles α τ + (p - 1) *
        Nat.card {q : Quotient (circleSetoid α τ) // ∃ d, ⟦d⟧ = q ∧ ⟦σ d⟧ = q} =
      p * numCircles α' τ' := by
  classical
  let S := circleSetoid α τ
  let S' := circleSetoid α' τ'
  have hσS : ∀ d e, S d e → S (σ d) (σ e) := fun d e h => by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (hσα x))
      · exact .rel _ _ (.inr (hστ x))
    | refl x => exact S.refl' _
    | symm x y _ ih => exact S.symm' ih
    | trans x y z _ _ ih ih' => exact S.trans' ih ih'
  have hπS : ∀ d e, S d e → S' (π d) (π e) := fun d e h => by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (hπα x))
      · exact .rel _ _ (.inr (hπτ x))
    | refl x => exact S'.refl' _
    | symm x y _ ih => exact S'.symm' ih
    | trans x y z _ _ ih ih' => exact S'.trans' ih ih'
  have hlift : ∀ x y, S' x y → ∀ e, π e = y → ∃ d, π d = x ∧ S d e := by
    intro x y h
    have key : (∀ e, π e = y → ∃ d, π d = x ∧ S d e) ∧
        ∀ e, π e = x → ∃ d, π d = y ∧ S e d := by
      induction h with
      | rel x y h =>
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · obtain ⟨d₀, rfl⟩ := hsurj x
          rcases h with rfl | rfl
          · obtain ⟨k, hk⟩ := hfib (α d₀) e ((hπα d₀).trans he.symm)
            refine ⟨σ^[k] d₀, ?_, ?_⟩
            · exact apply_iterate hπσ k d₀
            · rw [← hk, (Function.Commute.iterate_left (f := σ) (g := α) hσα k) d₀]
              exact .rel _ _ (.inl rfl)
          · obtain ⟨k, hk⟩ := hfib (τ d₀) e ((hπτ d₀).trans he.symm)
            refine ⟨σ^[k] d₀, ?_, ?_⟩
            · exact apply_iterate hπσ k d₀
            · rw [← hk, (Function.Commute.iterate_left (f := σ) (g := τ) hστ k) d₀]
              exact .rel _ _ (.inr rfl)
        · subst he
          rcases h with rfl | rfl
          · exact ⟨α e, hπα e, .rel _ _ (.inl rfl)⟩
          · exact ⟨τ e, hπτ e, .rel _ _ (.inr rfl)⟩
      | refl x => exact ⟨fun e he => ⟨e, he, S.refl' _⟩, fun e he => ⟨e, he, S.refl' _⟩⟩
      | symm x y _ ih =>
        exact ⟨fun e he => (ih.2 e he).imp fun d h => ⟨h.1, S.symm' h.2⟩,
          fun e he => (ih.1 e he).imp fun d h => ⟨h.1, S.symm' h.2⟩⟩
      | trans x y z _ _ ih ih' =>
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · obtain ⟨d, hd, hde⟩ := ih'.1 e he
          obtain ⟨c, hc, hcd⟩ := ih.1 d hd
          exact ⟨c, hc, S.trans' hcd hde⟩
        · obtain ⟨d, hd, hde⟩ := ih.2 e he
          obtain ⟨c, hc, hcd⟩ := ih'.2 d hd
          exact ⟨c, hc, S.trans' hde hcd⟩
    exact key.1
  let t : Quotient S → Quotient S := Quotient.map σ hσS
  let f : Quotient S → Quotient S' := Quotient.map π hπS
  have htk : ∀ (k : ℕ) (d : H), t^[k] ⟦d⟧ = ⟦σ^[k] d⟧ := fun k d =>
    (Function.Semiconj.iterate_right (f := Quotient.mk S) (ga := σ) (gb := t) (fun _ => rfl) k
      d).symm
  let Fix := {q : Quotient S // t q = q}
  have hFix : Nat.card {q : Quotient S // ∃ d, ⟦d⟧ = q ∧ ⟦σ d⟧ = q} = Nat.card Fix := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    constructor
    · rintro ⟨d, rfl, h⟩
      exact h
    · intro h
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective q
      exact ⟨d, rfl, h⟩
  rw [hFix]
  have := Fintype.ofFinite (Quotient S)
  have := Fintype.ofFinite (Quotient S')
  have hfibre : ∀ q' : Quotient S', ∀ q₀, f q₀ = q' →
      (Finset.univ.filter fun q => f q = q') =
        (Finset.range (Function.minimalPeriod t q₀)).image fun k => t^[k] q₀ := by
    intro q' q₀ h₀
    obtain ⟨d₀, rfl⟩ := Quotient.mk_surjective q₀
    have hper : Function.IsPeriodicPt t p ⟦d₀⟧ := (htk p d₀).trans (by rw [hσp])
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hq
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨e, he, hes⟩ := hlift (π d₀) (π d) (Quotient.exact (h₀.trans hq.symm)) d rfl
      obtain ⟨k, rfl⟩ := hfib d₀ e he.symm
      refine ⟨k % Function.minimalPeriod t ⟦d₀⟧,
        Nat.mod_lt _ (hper.minimalPeriod_pos hp.pos), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, htk]
      exact Quotient.sound hes
    · rintro ⟨k, -, rfl⟩
      rw [htk, ← h₀]
      exact congrArg (Quotient.mk S') (apply_iterate hπσ k d₀)
  have hsum : ∀ q' : Quotient S', (Finset.univ.filter fun q => f q = q').card +
      (p - 1) * (Finset.univ.filter fun q => f q = q' ∧ t q = q).card = p := by
    intro q'
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q'
    obtain ⟨d₀, rfl⟩ := hsurj x
    have h := hfibre (⟦π d₀⟧ : Quotient S') ⟦d₀⟧ rfl
    have hper : Function.IsPeriodicPt t p ⟦d₀⟧ := (htk p d₀).trans (by rw [hσp])
    rw [← Finset.filter_filter, h, Finset.card_image_of_injOn]
    · rcases hp.eq_one_or_self_of_dvd _ hper.minimalPeriod_dvd with hm | hm
      · have hfix : t ⟦d₀⟧ = ⟦d₀⟧ := Function.minimalPeriod_eq_one_iff_isFixedPt.1 hm
        rw [hm, Finset.range_one, Finset.image_singleton, Finset.filter_singleton,
          if_pos (by exact hfix), Finset.card_singleton, Finset.card_singleton]
        have := hp.one_le
        omega
      · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, Finset.card_range, hm, mul_zero,
          add_zero]
        intro q hq hq'
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        have hfixed : t ⟦d₀⟧ = ⟦d₀⟧ := by
          have hback : t^[p - k % p] (t^[k % p] ⟦d₀⟧) = ⟦d₀⟧ := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt k hp.pos).le]
            exact hper
          rw [← hm, Function.iterate_mod_minimalPeriod_eq, hm] at hback
          conv_lhs => rw [← hback]
          rw [← Function.iterate_succ_apply' t, Function.iterate_succ_apply, hq', hback]
        rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfixed] at hm
        exact hp.ne_one hm.symm
    · intro a ha b hb hab
      exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha)
        (Finset.mem_range.1 hb) hab
  have h1 : numCircles α τ = ∑ q' : Quotient S', (Finset.univ.filter fun q => f q = q').card := by
    rw [numCircles, Nat.card_eq_fintype_card]
    exact Finset.card_eq_sum_card_fiberwise fun q _ => Finset.mem_univ (f q)
  have h2 : Nat.card Fix =
      ∑ q' : Quotient S', (Finset.univ.filter fun q => f q = q' ∧ t q = q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := f) fun q _ => Finset.mem_univ (f q)]
    simp only [Finset.filter_filter, and_comm]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun q _ => hsum q,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, numCircles,
    Nat.card_eq_fintype_card]

end StateCircles

namespace Diagram

namespace PD

/-- The diagram `D` is a cyclic covering of order `p` of `D'`: a permutation of its darts respects
arcs, crossings and over-passages, and its orbits, which have `p` elements, are the darts of `D'`;
of the components of `D'` without crossings `fixedLoops` have one component of `D` above them and
the others have `p`. -/
structure CyclicCover (D D' : PD) (p : ℕ) where
  /-- The symmetry. -/
  deck : D.Dart → D.Dart
  /-- The projection. -/
  proj : D.Dart → D'.Dart
  deck_iterate_eq_iff : ∀ k d, deck^[k] d = d ↔ p ∣ k
  deck_edge : ∀ d, deck (D.edge d) = D.edge (deck d)
  deck_rot : ∀ d, deck (D.rot d) = D.rot (deck d)
  proj_edge : ∀ d, proj (D.edge d) = D'.edge (proj d)
  proj_rot : ∀ d, proj (D.rot d) = D'.rot (proj d)
  proj_isOver : ∀ d, D'.isOver (proj d) = D.isOver d
  proj_surjective : Function.Surjective proj
  proj_deck : ∀ d, proj (deck d) = proj d
  exists_iterate : ∀ d e, proj d = proj e → ∃ k, deck^[k] d = e
  /-- The number of invariant components without crossings. -/
  fixedLoops : ℕ
  fixedLoops_le : fixedLoops ≤ D'.loops
  loops_add : D.loops + (p - 1) * fixedLoops = p * D'.loops

namespace CyclicCover

variable {D D' : PD} {p : ℕ} (C : CyclicCover D D' p)

/-- The crossing of `D'` over which a crossing lies. -/
def crossing (c : D.Crossing) : D'.Crossing := (C.proj (c, 0)).1

/-- The crossing to which the symmetry sends a crossing. -/
def deckCrossing (c : D.Crossing) : D.Crossing := (C.deck (c, 0)).1

/-- The `p`-th power of the symmetry is the identity. -/
theorem deck_iterate (d : D.Dart) : C.deck^[p] d = d := (C.deck_iterate_eq_iff p d).2 dvd_rfl

/-- The symmetry moves every dart, unless its order is one. -/
theorem deck_ne (hp : p ≠ 1) (d : D.Dart) : C.deck d ≠ d := fun h =>
  hp (Nat.dvd_one.1 ((C.deck_iterate_eq_iff 1 d).1 h))

/-- The projection turns each crossing rigidly. -/
theorem proj_eq (c : D.Crossing) (i : ZMod 4) :
    C.proj (c, i) = (C.crossing c, (C.proj (c, 0)).2 + i) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod 4) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
  induction n with
  | zero => simp [crossing]
  | succ n ih =>
    have h := C.proj_rot (c, (n : ZMod 4))
    rw [ih] at h
    simpa [rot, add_assoc] using h

/-- The deck map turns each crossing rigidly. -/
theorem deck_eq (c : D.Crossing) (i : ZMod 4) :
    C.deck (c, i) = (C.deckCrossing c, (C.deck (c, 0)).2 + i) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod 4) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
  induction n with
  | zero => simp [deckCrossing]
  | succ n ih =>
    have h := C.deck_rot (c, (n : ZMod 4))
    rw [ih] at h
    simpa [rot, add_assoc] using h

/-- The projected dart lies at the projected crossing. -/
theorem proj_fst (d : D.Dart) : (C.proj d).1 = C.crossing d.1 := by rw [C.proj_eq]

/-- The moved dart lies at the moved crossing. -/
theorem deck_fst (d : D.Dart) : (C.deck d).1 = C.deckCrossing d.1 := by rw [C.deck_eq]

/-- The deck map keeps the projection of crossings. -/
theorem crossing_deckCrossing (c : D.Crossing) : C.crossing (C.deckCrossing c) = C.crossing c := by
  rw [deckCrossing, ← C.proj_fst, C.proj_deck]
  rfl

/-- Iterated deck maps move crossings by the iterates. -/
theorem deck_iterate_fst (k : ℕ) (d : D.Dart) :
    (C.deck^[k] d).1 = C.deckCrossing^[k] d.1 :=
  Function.Semiconj.iterate_right (f := Prod.fst) C.deck_fst k d

/-- The deck map on crossings has `p`-th power one. -/
theorem deckCrossing_iterate (c : D.Crossing) : C.deckCrossing^[p] c = c := by
  rw [← C.deck_iterate_fst p (c, 0), C.deck_iterate]

/-- Crossings with one projection are moved to each other. -/
theorem exists_crossing_iterate {c e : D.Crossing} (h : C.crossing c = C.crossing e) :
    ∃ k, C.deckCrossing^[k] c = e := by
  obtain ⟨k, hk⟩ := C.exists_iterate (c, (C.proj (e, 0)).2 - (C.proj (c, 0)).2) (e, 0) <| by
    rw [C.proj_eq, C.proj_eq e, h]
    simp
  exact ⟨k, (C.deck_iterate_fst k _).symm.trans (congrArg Prod.fst hk)⟩

/-- Every crossing below has one above. -/
theorem crossing_surjective : Function.Surjective C.crossing := fun c' => by
  obtain ⟨d, hd⟩ := C.proj_surjective (c', 0)
  exact ⟨d.1, by rw [← C.proj_fst, hd]⟩

/-- The deck map fixes no crossing, unless its order is one. -/
theorem deckCrossing_ne (hp : p ≠ 1) (c : D.Crossing) : C.deckCrossing c ≠ c := by
  intro h
  have hd := C.deck_eq c 0
  rw [h, add_zero] at hd
  have h2 := congrArg Prod.snd ((congrArg C.proj hd).symm.trans (C.proj_deck (c, 0)))
  rw [C.proj_eq] at h2
  refine C.deck_ne hp (c, 0) (hd.trans ?_)
  rw [show (C.deck (c, 0)).2 = 0 by simpa using h2]

/-- Every crossing below has `p` crossings above. -/
theorem card_crossing_fibre (hp : p.Prime) (c' : D'.Crossing) :
    (Finset.univ.filter fun c => C.crossing c = c').card = p := by
  obtain ⟨c₀, rfl⟩ := C.crossing_surjective c'
  have hper : Function.IsPeriodicPt C.deckCrossing p c₀ := C.deckCrossing_iterate c₀
  have hm : Function.minimalPeriod C.deckCrossing c₀ = p :=
    (hp.eq_one_or_self_of_dvd _ hper.minimalPeriod_dvd).resolve_left fun h =>
      C.deckCrossing_ne hp.ne_one c₀ (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
  have h : (Finset.univ.filter fun c => C.crossing c = C.crossing c₀) =
      (Finset.range p).image fun k => C.deckCrossing^[k] c₀ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      obtain ⟨k, rfl⟩ := C.exists_crossing_iterate hc.symm
      exact ⟨k % p, Nat.mod_lt _ hp.pos, hper.iterate_mod_apply k⟩
    · rintro ⟨k, -, rfl⟩
      exact StateCircles.apply_iterate C.crossing_deckCrossing k c₀
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact Function.iterate_injOn_Iio_minimalPeriod (hm.symm ▸ Finset.mem_range.1 ha)
    (hm.symm ▸ Finset.mem_range.1 hb) hab

/-- A sum over the crossings of a function read downstairs is `p` times the sum downstairs. -/
theorem sum_crossing {M : Type*} [AddCommMonoid M] (hp : p.Prime) (f : D'.Crossing → M) :
    ∑ c, f (C.crossing c) = p • ∑ c', f c' := by
  rw [← Finset.sum_fiberwise (g := C.crossing), Finset.smul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_congr rfl fun c hc => congrArg f (Finset.mem_filter.1 hc).2, Finset.sum_const,
    C.card_crossing_fibre hp]

/-- Counting above is `p` times counting below. -/
theorem card_filter_crossing (hp : p.Prime) (P : D'.Crossing → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c => P (C.crossing c)).card = p * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter, C.sum_crossing hp fun c' => if P c' then 1 else 0,
    smul_eq_mul]

include C in
/-- The cover has `p` times as many crossings. -/
theorem numCrossings_eq (hp : p.Prime) : D.numCrossings = p * D'.numCrossings := by
  have h := C.card_filter_crossing hp (fun _ => True)
  simpa using h

/-- The projection respects symmetric smoothings. -/
theorem proj_smooth (s : D'.State) (d : D.Dart) :
    C.proj (D.smooth (s ∘ C.crossing) d) = D'.smooth s (C.proj d) := by
  obtain ⟨c, i⟩ := d
  unfold smooth
  rw [C.proj_isOver, C.proj_fst, Function.comp_apply]
  split <;> rw [C.proj_eq, C.proj_eq c i]
  · rw [add_assoc]
  · rw [add_sub_assoc]

/-- The deck map respects symmetric smoothings. -/
theorem deck_smooth (s : D'.State) (d : D.Dart) :
    C.deck (D.smooth (s ∘ C.crossing) d) = D.smooth (s ∘ C.crossing) (C.deck d) := by
  obtain ⟨c, i⟩ := d
  have h : D.isOver (C.deck (c, i)) = D.isOver (c, i) := by
    rw [← C.proj_isOver, C.proj_deck, C.proj_isOver]
  unfold smooth
  rw [h, C.deck_fst, Function.comp_apply, Function.comp_apply, C.crossing_deckCrossing]
  split <;> rw [C.deck_eq, C.deck_eq c i]
  · rw [add_assoc]
  · rw [add_sub_assoc]

/-- The number of circles of the lift of a state that the symmetry keeps. -/
noncomputable def fixedCircles (s : D'.State) : ℕ :=
  Nat.card {q : Quotient (StateCircles.circleSetoid D.edge (D.smooth (s ∘ C.crossing))) //
    ∃ d, ⟦d⟧ = q ∧ ⟦C.deck d⟧ = q} + C.fixedLoops

/-- The circles of a lifted state, with `p - 1` times the invariant ones, are `p` times the
circles of the state. -/
theorem numCircles_add_fixedCircles (hp : p.Prime) (s : D'.State) :
    D.numCircles (s ∘ C.crossing) + (p - 1) * C.fixedCircles s = p * D'.numCircles s := by
  have h := StateCircles.natCard_quotient_add_fixed hp C.deck_edge (C.deck_smooth s)
    C.deck_iterate C.proj_edge (C.proj_smooth s) C.proj_surjective C.proj_deck C.exists_iterate
  rw [numCircles_eq, numCircles_eq, fixedCircles, mul_add, mul_add, ← h, ← C.loops_add]
  ring

/-- Modulo `p - 1` a lifted state has as many circles as `p` times the state. -/
theorem numCircles_modEq (hp : p.Prime) (s : D'.State) :
    D.numCircles (s ∘ C.crossing) ≡ p * D'.numCircles s [MOD p - 1] := by
  rw [← C.numCircles_add_fixedCircles hp s]
  exact (Nat.modEq_iff_dvd' le_self_add).2 ⟨C.fixedCircles s, by omega⟩

/-- Where an odd number of circles of a lifted state is invariant, the congruence holds modulo
`2 (p - 1)` for the numbers of circles less one. -/
theorem numCircles_sub_one_modEq (hp : p.Prime) (s : D'.State) (h : Odd (C.fixedCircles s))
    (hD : 1 ≤ D.numCircles (s ∘ C.crossing)) :
    D.numCircles (s ∘ C.crossing) - 1 ≡ p * (D'.numCircles s - 1) [MOD 2 * (p - 1)] := by
  obtain ⟨a, ha⟩ := h
  have key := C.numCircles_add_fixedCircles hp s
  have hp1 := hp.one_le
  have hb : (p - 1) * (2 * a + 1) = 2 * (p - 1) * a + (p - 1) := by ring
  rw [ha, hb] at key
  have hd : p * (D'.numCircles s - 1) = D.numCircles (s ∘ C.crossing) - 1 + 2 * (p - 1) * a := by
    rw [Nat.mul_sub, mul_one, ← key]
    omega
  rw [hd]
  exact (Nat.modEq_iff_dvd' le_self_add).2 ⟨a, Nat.add_sub_cancel_left _ _⟩

/-- The local writhe upstairs is that of the crossing below. -/
theorem sign_eq (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out (C.proj d) = o.out d)
    (c : D.Crossing) : D.sign o c = D'.sign o' (C.crossing c) := by
  have h : D.sign o c = 1 ↔ D'.sign o' (C.crossing c) = 1 := by
    rw [sign_eq_one_iff, sign_eq_one_iff]
    have hs : ∀ i, o.out (D.smooth (fun _ => false) (c, i)) =
        o'.out (D'.smooth (fun _ => false) (C.proj (c, i))) := fun i => by
      rw [← ho]
      exact congrArg o'.out (C.proj_smooth (fun _ => false) (c, i))
    have hout : ∀ i, o.out (c, i) = o'.out (C.proj (c, i)) := fun i => (ho _).symm
    obtain ⟨k, hk⟩ : ∃ k, ∀ i, C.proj (c, i) = (C.crossing c, k + i) := ⟨_, C.proj_eq c⟩
    simp only [hs, hout, hk]
    refine ⟨fun h i => ?_, fun h i => h _⟩
    simpa using h (i - k)
  unfold sign at *
  split_ifs at * <;> simp_all

/-- The writhe is multiplied by `p`. -/
theorem writhe_eq (hp : p.Prime) (o : D.Orientation) (o' : D'.Orientation)
    (ho : ∀ d, o'.out (C.proj d) = o.out d) : D.writhe o = p * D'.writhe o' := by
  simp only [writhe, C.sign_eq o o' ho, C.sum_crossing hp (D'.sign o'), nsmul_eq_mul]

/-- The deck map on crossings is bijective. -/
theorem deckCrossing_bijective (hp : p.Prime) : Function.Bijective C.deckCrossing :=
  Finite.injective_iff_bijective.1 fun a c h => by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have e : ∀ x, C.deckCrossing^[k] (C.deckCrossing x) = x := fun x => by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hk, C.deckCrossing_iterate]
    rw [← e a, ← e c, h]

/-- In a ring in which `p` vanishes, an invariant function of the states sums to its sum over the
lifted states. -/
theorem sum_state {R : Type*} [CommRing R] (hp : p.Prime) (hR : (p : R) = 0) (f : D.State → R)
    (hf : ∀ s, f (s ∘ C.deckCrossing) = f s) : ∑ s, f s = ∑ s', f (s' ∘ C.crossing) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let σ := Equiv.ofBijective _ (C.deckCrossing_bijective hp)
  let τ : Equiv.Perm D.State :=
    ⟨fun s => s ∘ σ, fun s => s ∘ σ.symm, fun s => by funext c; simp,
      fun s => by funext c; simp⟩
  have hτk : ∀ k s, (τ ^ k) s = s ∘ C.deckCrossing^[k] := fun k => by
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ]
      rfl
  have hτ : τ ^ p = 1 := Equiv.ext fun s => (hτk p s).trans
    (funext fun c => congrArg s (C.deckCrossing_iterate c))
  rw [Finset.sum_eq_sum_fixed hR hτ f hf]
  symm
  refine Finset.sum_bij (fun s' _ => s' ∘ C.crossing) (fun s' _ => ?_) ?_ (fun s hs => ?_)
    fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      funext fun c => congrArg s' (C.crossing_deckCrossing c)⟩
  · exact fun a _ b _ hab => C.crossing_surjective.injective_comp_right hab
  · have hs' : ∀ c, s (C.deckCrossing c) = s c := congrFun (Finset.mem_filter.1 hs).2
    refine ⟨fun c' => s (C.crossing_surjective c').choose, Finset.mem_univ _,
      funext fun c => ?_⟩
    obtain ⟨k, hk⟩ := C.exists_crossing_iterate
      (C.crossing_surjective (C.crossing c)).choose_spec.symm
    show s _ = s c
    rw [← hk]
    exact StateCircles.apply_iterate hs' k c

/-- Moved states have as many circles. -/
theorem numCircles_comp_deckCrossing (hp : p.Prime) (s : D.State) :
    D.numCircles (s ∘ C.deckCrossing) = D.numCircles s := by
  have hbij : Function.Bijective C.deck := Function.bijective_iff_has_inverse.2
    ⟨C.deck^[p - 1], fun d => by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le,
        C.deck_iterate], fun d => by
      rw [← Function.iterate_succ_apply' C.deck, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hp.one_le, C.deck_iterate]⟩
  let e := Equiv.ofBijective C.deck hbij
  have hsm : ∀ d, C.deck (D.smooth (s ∘ C.deckCrossing) d) = D.smooth s (C.deck d) := by
    rintro ⟨c, i⟩
    have h : D.isOver (C.deck (c, i)) = D.isOver (c, i) := by
      rw [← C.proj_isOver, C.proj_deck, C.proj_isOver]
    unfold smooth
    rw [h, C.deck_fst, Function.comp_apply]
    split <;> rw [C.deck_eq, C.deck_eq c i]
    · rw [add_assoc]
    · rw [add_sub_assoc]
  rw [numCircles_eq, numCircles_eq, StateCircles.numCircles, StateCircles.numCircles]
  congr 1
  refine Nat.card_congr (Quotient.congr e fun x y => ?_)
  constructor <;> intro h
  · induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (C.deck_edge x))
      · exact .rel _ _ (.inr (hsm x))
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  · suffices ∀ u v, StateCircles.circleSetoid D.edge (D.smooth s) u v →
        StateCircles.circleSetoid D.edge (D.smooth (s ∘ C.deckCrossing)) (e.symm u) (e.symm v) by
      simpa using this _ _ h
    intro u v h
    induction h with
    | rel x y h =>
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Equiv.symm_apply_apply]
      refine .rel _ _ ?_
      rcases h with rfl | rfl
      · exact .inl (e.symm_apply_eq.2 (C.deck_edge x).symm)
      · exact .inr (e.symm_apply_eq.2 (hsm x).symm)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Moved states have as many crossings of each kind. -/
theorem card_filter_comp_deckCrossing (hp : p.Prime) (s : D.State) (b : Bool) :
    (Finset.univ.filter fun c => (s ∘ C.deckCrossing) c = b).card =
      (Finset.univ.filter fun c => s c = b).card :=
  Finset.card_equiv (Equiv.ofBijective _ (C.deckCrossing_bijective hp)) fun c => by simp

section Sums

variable {R : Type*} [CommRing R]

/-- A power of a sum with exponent a prime that vanishes in the ring. -/
theorem pow_sum {ι : Type*} [Fintype ι] (hp : p.Prime) (hR : (p : R) = 0) (f : ι → R) :
    (∑ i, f i) ^ p = ∑ i, f i ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨hp⟩
  have := (CharP.charP_iff_prime_eq_zero hp).2 hR
  exact sum_pow_char p _ f

/-- Powers of a root of unity depend on the exponent modulo its order. -/
theorem pow_congr {δ : R} {m a b : ℕ} (hδ : δ ^ m = 1) (h : a ≡ b [MOD m]) : δ ^ a = δ ^ b := by
  rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, pow_add, pow_add, pow_mul, pow_mul, hδ,
    one_pow, one_pow, h]

/-- Where `p` vanishes and `δ ^ m = 1`, the bracket of `D` is the `p`th power of the bracket of
`D'`, if the circle counts of the lifted states agree modulo `m`. -/
theorem bracketAt_eq_pow (hp : p.Prime) (hR : (p : R) = 0) (A : Rˣ) {m : ℕ}
    (hδ : (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m = 1)
    (hm : ∀ s, D.numCircles (s ∘ C.crossing) ≡ p * D'.numCircles s [MOD m]) :
    LinkPoly.bracketAt A D = LinkPoly.bracketAt A D' ^ p := by
  simp only [LinkPoly.bracketAt, pow_sum hp hR]
  rw [C.sum_state hp hR _ fun s => by
    rw [C.card_filter_comp_deckCrossing hp, C.card_filter_comp_deckCrossing hp,
      C.numCircles_comp_deckCrossing hp]]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, C.card_filter_crossing hp fun c' => s c' = false,
    C.card_filter_crossing hp fun c' => s c' = true, mul_pow, ← pow_mul, mul_comm p]
  rw [pow_congr hδ (hm s)]
  ring

/-- Where `p` vanishes and `δ ^ m = 1`, the Jones sum of `D` is the `p`th power of that of
`D'`, if the circle counts less one of the lifted states agree modulo `m`. -/
theorem jonesAt_eq_pow (hp : p.Prime) (hR : (p : R) = 0) (x : Rˣ) (o : D.Orientation)
    (o' : D'.Orientation) (ho : ∀ d, o'.out (C.proj d) = o.out d) {m : ℕ}
    (hδ : (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ m = 1)
    (hm : ∀ s, D.numCircles (s ∘ C.crossing) - 1 ≡ p * (D'.numCircles s - 1) [MOD m]) :
    LinkPoly.jonesAt x D o = LinkPoly.jonesAt x D' o' ^ p := by
  simp only [LinkPoly.jonesAt, C.sign_eq o o' ho, C.numCrossings_eq hp,
    C.card_filter_crossing hp fun c' => D'.sign o' c' = 1,
    C.card_filter_crossing hp fun c' => D'.sign o' c' = -1, mul_pow, pow_sum hp hR]
  rw [C.sum_state hp hR _ fun s => by
    rw [C.card_filter_comp_deckCrossing hp, C.numCircles_comp_deckCrossing hp]]
  simp only [← pow_mul]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, C.card_filter_crossing hp fun c' => s c' = true]
  rw [pow_congr hδ (hm s), mul_comm p]
  ring

end Sums

end CyclicCover

end PD

end Diagram
