/-
The single chords of a cabled diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Jacobi.Strands.Collision.StrandPull

/-!
# The single chords of a cabled diagram

A chord with both ends on one strand lifts to the chords with both ends on one copy of the strand,
and twice to the chord between two copies.

## Main result

* `Jacobi.Strands.chordCount_strandPull`
-/

noncomputable section

namespace Jacobi.Strands

open TangleSpace TangleDiagram

variable {k : Type*} [CommRing k] {S X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The legs on a strand of the lifted diagram are those assigned to it. -/
theorem numLegs_liftStrands {f : X → Option S} {D : TangleDiagram S} {g : D.L → X}
    (h : IsLift f D g) (x : X) :
    (liftStrands f D g h).numLegs x = (Finset.univ.filter fun l => g l = x).card := by
  have key : ∀ ls : List D.L, ls.Nodup → (∀ l, l ∈ ls ↔ g l = x) →
      ls.length = (Finset.univ.filter fun l => g l = x).card := fun ls hn hl => by
    rw [← List.toFinset_card_of_nodup hn]
    exact congrArg _ (Finset.ext fun l => by simp [hl])
  refine key _ ((liftStrands f D g h).legs_nodup x) fun l =>
    List.mem_filter.trans ⟨fun hl => by simpa using hl.2, fun hl => ⟨?_, by simpa using hl⟩⟩
  obtain ⟨s, hs⟩ := D.legs_cover l
  rw [← hl, h s l hs]
  exact hs

variable [DecidableEq S] [Fintype S]

/-- **The chords on the copies of a strand.** -/
theorem chordCount_strandPull {f : X → Option S} {a b : X} {s : S} (ha : f a = some s)
    (hb : f b = some s) (x : TangleSpace k fun _ : S => SiteKind.interval) :
    chordCount k _ a b (strandPull k f x) = (if a = b then 1 else 2) * chordCount k _ s s x := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
  | hsmul c x hx => rw [map_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | hof D =>
    have hterm : ∀ g : D.L → X, chordCount k _ a b (liftTerm k f D g) =
        if IsLift f D g ∧ Fintype.card D.V = 0 ∧
          (fun x => (Finset.univ.filter fun l => g l = x).card) = chordFeet a b then 1 else 0 := by
      intro g
      by_cases hg : IsLift f D g
      · rw [liftTerm_of hg, chordCount_of, ← funext (numLegs_liftStrands hg)]
        exact if_congr (iff_and_self.2 fun _ => hg).symm.symm rfl rfl
      · rw [liftTerm_of_not hg, map_zero, if_neg fun h => hg h.1]
    rw [strandPull_of, map_sum, Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_boole,
      chordCount_of]
    by_cases hV : Fintype.card D.V = 0
    swap
    · simp [hV]
    simp only [hV, true_and]
    have hf : ∀ t, (if f a = some t then 1 else 0) + (if f b = some t then 1 else 0) =
        chordFeet s s t := fun t => by simp [ha, hb, chordFeet, eq_comm]
    by_cases hD : D.numLegs = chordFeet s s
    · rw [if_pos hD, mul_one]
      have h2 : (D.legs s).length = 2 := (congrFun hD s).trans (by simp [chordFeet])
      obtain ⟨l₁, l₂, hl⟩ := List.length_eq_two.1 h2
      have hne : l₁ ≠ l₂ := by
        have := D.legs_nodup s
        rw [hl] at this
        simpa using this
      have hmem : ∀ t, ∀ l ∈ D.legs t, t = s := fun t l ht => by
        have hpos : 0 < D.numLegs t := List.length_pos_of_mem ht
        rw [hD] at hpos
        by_contra h
        simp [chordFeet, h] at hpos
      have hall : ∀ l, l = l₁ ∨ l = l₂ := fun l => by
        obtain ⟨t, ht⟩ := D.legs_cover l
        obtain rfl := hmem t l ht
        simpa [hl] using ht
      have huniv : (Finset.univ : Finset D.L) = {l₁, l₂} := by
        ext l
        simpa using hall l
      have hcard : ∀ g : D.L → X, (fun x => (Finset.univ.filter fun l => g l = x).card) =
          chordFeet (g l₁) (g l₂) := fun g => funext fun x => by
        rw [huniv, Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : g l₁ = x <;> by_cases h2 : g l₂ = x <;>
          simp [chordFeet, eq_comm (a := x), h1, h2, hne]
      let G : X → X → D.L → X := fun x y l => if l = l₁ then x else y
      have h1 : ∀ x y, G x y l₁ = x := fun x y => if_pos rfl
      have h2 : ∀ x y, G x y l₂ = y := fun x y => if_neg hne.symm
      have hset : (Finset.univ.filter fun g : D.L → X => IsLift f D g ∧
          (fun x => (Finset.univ.filter fun l => g l = x).card) = chordFeet a b) =
            {G a b, G b a} := by
        ext g
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ g), hcard,
          FiniteTypeFoundations.QTangleDecomposition.chordFeet_eq_iff, Finset.mem_insert,
          Finset.mem_singleton]
        have hG : ∀ x y, g l₁ = x → g l₂ = y → g = G x y := fun x y e1 e2 => funext fun l => by
          rcases hall l with rfl | rfl
          exacts [e1.trans (h1 x y).symm, e2.trans (h2 x y).symm]
        have hlift : ∀ x y, f x = some s → f y = some s → IsLift f D (G x y) :=
          fun x y hx hy t l ht => by
            rw [hmem t l ht]
            rcases hall l with rfl | rfl
            exacts [(congrArg f (h1 x y)).trans hx, (congrArg f (h2 x y)).trans hy]
        constructor
        · rintro ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
          exacts [Or.inl (hG _ _ e1 e2), Or.inr (hG _ _ e1 e2)]
        · rintro (rfl | rfl)
          exacts [⟨hlift a b ha hb, Or.inl ⟨h1 _ _, h2 _ _⟩⟩,
            ⟨hlift b a hb ha, Or.inr ⟨h1 _ _, h2 _ _⟩⟩]
      rw [hset]
      split_ifs with hab
      · subst hab
        simp
      · rw [Finset.card_pair fun e => hab ((h1 a b).symm.trans ((congrFun e l₁).trans (h1 b a)))]
        norm_num
    · rw [if_neg hD, mul_zero, Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
      rintro g - ⟨hg, hc⟩
      refine hD (funext fun t => ?_)
      have hn : D.numLegs t = (Finset.univ.filter fun l => f (g l) = some t).card := by
        rw [numLegs, ← List.toFinset_card_of_nodup (D.legs_nodup t)]
        refine congrArg _ (Finset.ext fun l => ?_)
        rw [List.mem_toFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ l)]
        refine ⟨hg t l, fun h => ?_⟩
        obtain ⟨u, hu⟩ := D.legs_cover l
        rwa [← Option.some.inj ((hg u l hu).symm.trans h)]
      rw [← hf, hn, Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := g)
        fun l _ => Finset.mem_coe.2 (Finset.mem_univ _)]
      have hx : ∀ x, ((Finset.univ.filter fun l => f (g l) = some t).filter fun l => g l = x).card =
          if f x = some t then (if x = a then 1 else 0) + (if x = b then 1 else 0) else 0 := by
        intro x
        rw [Finset.filter_filter]
        by_cases h : f x = some t
        · rw [if_pos h]
          refine Eq.trans (congrArg _ (Finset.filter_congr fun l _ => ?_)) (congrFun hc x)
          exact and_iff_right_of_imp fun e => e.symm ▸ h
        · rw [if_neg h, Finset.filter_false_of_mem, Finset.card_empty]
          rintro l - ⟨e, rfl⟩
          exact h e
      rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.sum_filter, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Jacobi.Strands

end
