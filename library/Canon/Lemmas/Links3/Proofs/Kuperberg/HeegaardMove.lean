/-
The moves of Heegaard diagrams on numbered crossing codes.
-/
import Canon.Lemmas.Links3.Kuperberg.BasePoint
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.BigonPlanar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Handle
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The moves of Heegaard diagrams

The values of crossing codes are shown to be invariant under moves of codes whose crossings are
numbered.  These moves keep the base points of the circles, and another property of the values says
that they do not depend on the base points.  The official moves are the moves of the proofs between
the codes with suitable base points.  The proofs ask that the crossings of the larger code are the
old and the new ones, each once; in the official moves this follows, because every crossing is on
one circle of each family.

## Main results

* `Published3.Links.HeegaardMoves.isBigon_iff`: the isotopy that creates a bigon.
* `Published3.Links.HeegaardMoves.isSlide_iff`: the circle slide.
* `Published3.Links.HeegaardMoves.stabilise_addHandle`: the stabilisation.
-/

namespace Published3.Links.HeegaardMoves

open CrossingCodes Published3.CrossingCode

variable {g g' n n₁ m : ℕ} {X Y Z : Type*}

/-- An insertion adds the inserted crossings to the others. -/
theorem flatten_perm {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} (h : IsInsertion e w i L L') :
    (List.ofFn L').flatten.Perm ((List.ofFn L).flatten.map e ++ w) := by
  classical
  obtain ⟨⟨l, hl, hi⟩, hk⟩ := h
  refine List.perm_iff_count.2 fun y => ?_
  have hc : ∀ k, (L' k).count y = ((L k).map e).count y + if k = i then w.count y else 0 := by
    intro k
    split_ifs with hki
    · rw [hki, hi.perm.count_eq, List.count_append, (hl.map e).perm.count_eq]
    · rw [(hk k hki).perm.count_eq, add_zero]
  rw [List.count_append, List.map_flatten, List.count_flatten, List.count_flatten, List.map_map,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp [hc, Finset.sum_add_distrib]

/-- The crossings after an insertion are the old ones and the inserted ones, each once. -/
theorem bijective_elim {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} (h : IsInsertion e w i L L') (hL : ∀ x, ∃ k, x ∈ L k)
    (hL' : ∀ y, ∃ k, y ∈ L' k) (hn : (List.ofFn L').flatten.Nodup) {f : Z → Y}
    (hf : w.Nodup → Function.Injective f) (hw : ∀ y, y ∈ w ↔ y ∈ Set.range f) :
    Function.Bijective (Sum.elim e f) := by
  have hX : ∀ x, x ∈ (List.ofFn L).flatten := by simpa using hL
  have hY : ∀ y, y ∈ (List.ofFn L').flatten := by simpa using hL'
  have hp := flatten_perm h
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 (hp.nodup_iff.1 hn)
  refine ⟨Function.Injective.sumElim
    (fun x y hxy => List.inj_on_of_nodup_map h1 (hX x) (hX y) hxy) (hf h2)
    fun x z => h3 _ (List.mem_map_of_mem (hX x)) _ ((hw _).2 ⟨z, rfl⟩), fun y => ?_⟩
  rcases List.mem_append.1 (hp.mem_iff.1 (hY y)) with hy | hy
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨z, rfl⟩ := (hw y).1 hy
    exact ⟨Sum.inr z, rfl⟩

/-- An insertion at one place of a list is one up to rotation. -/
theorem isInsertion_of_eq {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} {a b : List X} (hL : L i = a ++ b)
    (hL' : L' i = a.map e ++ (w ++ b.map e)) (hk : ∀ k, k ≠ i → L' k = (L k).map e) :
    IsInsertion e w i L L' := by
  refine ⟨⟨b ++ a, hL ▸ List.isRotated_append, ?_⟩, fun k hki => hk k hki ▸ List.IsRotated.refl _⟩
  rw [hL', List.map_append, List.append_assoc, ← List.append_assoc]
  exact List.isRotated_append

/-- The lists of an insertion after suitable rotations. -/
theorem exists_lists {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} (h : IsInsertion e w i L L') :
    ∃ (M : Fin m → List X) (M' : Fin m → List Y), (∀ k, (L k).IsRotated (M k)) ∧
      (∀ k, (L' k).IsRotated (M' k)) ∧ M' i = (M i).map e ++ w ∧
        (∀ k, k ≠ i → M k = L k) ∧ ∀ k, k ≠ i → M' k = (M k).map e := by
  obtain ⟨⟨l, hl, hi⟩, hk⟩ := h
  refine ⟨Function.update L i l, Function.update (fun k => (L k).map e) i (l.map e ++ w),
    fun k => ?_, fun k => ?_, by simp, fun k hki => by simp [hki], fun k hki => by simp [hki]⟩
  · by_cases hki : k = i
    · subst hki
      simpa using hl
    · simp [hki, List.IsRotated.refl]
  · by_cases hki : k = i
    · subst hki
      simpa using hi
    · simpa [hki] using hk k hki

/-- The two codes are those of the same circles with other base points. -/
def IsTurned (c c' : Canon.CrossingCode g g' n) : Prop :=
  (∀ i, (c.lower i).IsRotated (c'.lower i)) ∧ (∀ j, (c.upper j).IsRotated (c'.upper j)) ∧
    c'.isPositive = c.isPositive

variable {c c' : Canon.CrossingCode g g' n} {c₁ c₁' : Canon.CrossingCode g g' n₁}

/-- A simple code stays simple with other base points. -/
theorem IsTurned.isSimple (h : IsTurned c c') (hc : c.IsSimple) : c'.IsSimple := by
  refine ⟨fun i => (h.2.1 i).nodup_iff.1 (hc.nodup_upper i),
    fun i => (h.1 i).nodup_iff.1 (hc.nodup_lower i), fun p => ?_, fun p => ?_⟩
  · simpa only [(h.2.1 _).mem_iff] using hc.existsUnique_upper p
  · simpa only [(h.1 _).mem_iff] using hc.existsUnique_lower p

/-- The official codes have other base points as well. -/
theorem IsTurned.ofSimple (h : IsTurned c c') (hc : c.IsSimple) (hc' : c'.IsSimple) :
    (ofSimple c' hc').IsTurned (ofSimple c hc) :=
  ⟨fun i => (h.1 i).symm, fun j => (h.2.1 j).symm, funext fun p => by
    change (bif c.isPositive p then (1 : ℤˣ) else -1) = bif c'.isPositive p then 1 else -1
    rw [h.2.2]⟩

/-- **The isotopies that create a bigon agree**, up to the base points. -/
theorem isBigon_iff (h : c.IsSimple) (h₁ : c₁.IsSimple) :
    (ofSimple c h).IsBigon (ofSimple c₁ h₁) ↔
      ∃ c' c₁', IsTurned c c' ∧ IsTurned c₁ c₁' ∧ c'.IsBigon c₁' := by
  have hs : ∀ a b : Bool, ((bif a then (1 : ℤˣ) else -1) = bif b then 1 else -1) ↔ a = b := by
    decide
  have hn : ∀ a b : Bool, ((bif a then (1 : ℤˣ) else -1) = -bif b then 1 else -1) ↔ a = !b := by
    decide
  constructor
  · rintro ⟨e, p, q, j, i, hl, hu, hσ, hpq⟩
    have hb : ∀ r s : Fin n₁, ([r, s] : List (Fin n₁)).Perm [p, q] →
        Function.Bijective (Sum.elim e ![r, s]) := fun r s hrs =>
      bijective_elim hl (ofSimple c h).exists_lower (ofSimple c₁ h₁).exists_lower
        (ofSimple c₁ h₁).nodup_lower (fun hw => by
          have hne : r ≠ s := by simpa using hrs.nodup_iff.2 hw
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [eq_comm]) fun y => by
        rw [← hrs.mem_iff]
        simp [eq_comm, or_comm]
    obtain ⟨M, M', hM, hM', hj, -, hjk⟩ := exists_lists hl
    rcases hu with hu | hu <;> obtain ⟨N, N', hN, hN', hi, -, hik⟩ := exists_lists hu
    · exact ⟨⟨N, M, c.isPositive⟩, ⟨N', M', c₁.isPositive⟩, ⟨hM, hN, rfl⟩, ⟨hM', hN', rfl⟩, e, p, q,
        i, j, N i, [], M j, [], hb p q (List.Perm.refl _), (List.append_nil _).symm,
        (List.append_nil _).symm, hi, Or.inl hj, hik, hjk, fun x => (hs _ _).1 (hσ x),
        (hn _ _).1 hpq⟩
    · exact ⟨⟨N, M, c.isPositive⟩, ⟨N', M', c₁.isPositive⟩, ⟨hM, hN, rfl⟩, ⟨hM', hN', rfl⟩, e, q, p,
        i, j, N i, [], M j, [], hb q p (List.Perm.swap _ _ _), (List.append_nil _).symm,
        (List.append_nil _).symm, hi, Or.inr hj, hik, hjk, fun x => (hs _ _).1 (hσ x), by
          have := (hn _ _).1 hpq
          rw [this, Bool.not_not]⟩
  · rintro ⟨c', c₁', hc, hc₁, hb⟩
    have h' := hc.isSimple h
    have h₁' := hc₁.isSimple h₁
    refine isBigon_of_isTurned (C := ofSimple c' h') (D := ofSimple c₁' h₁') ?_
      (hc.ofSimple h h') (hc₁.ofSimple h₁ h₁')
    obtain ⟨old, p, q, i, j, u, v, u', v', -, hi, hj, hi₁, hj₁ | hj₁, hu, hl, hσ, hpq⟩ := hb
    · exact ⟨old, p, q, j, i, isInsertion_of_eq hj hj₁ hl, Or.inl (isInsertion_of_eq hi hi₁ hu),
        fun x => (hs _ _).2 (hσ x), (hn _ _).2 hpq⟩
    · exact ⟨old, q, p, j, i, isInsertion_of_eq hj hj₁ hl, Or.inr (isInsertion_of_eq hi hi₁ hu),
        fun x => (hs _ _).2 (hσ x), (hn _ _).2 (by rw [hpq, Bool.not_not])⟩

/-- The slides of a lower circle agree, up to the base points. -/
theorem isLowerSlide_iff (h : c.IsSimple) (h₁ : c₁.IsSimple) :
    (ofSimple c h).IsLowerSlide (ofSimple c₁ h₁) ↔
      ∃ c' c₁', IsTurned c c' ∧ IsTurned c₁ c₁' ∧ c'.IsSlide c₁' := by
  have hs : ∀ a b : Bool, ((bif a then (1 : ℤˣ) else -1) = bif b then 1 else -1) ↔ a = b := by
    decide
  have hb : ∀ t : ℤˣ, ∃ b : Bool, t = bif b then 1 else -1 := by decide
  have ht : ∀ a b r : Bool, ((bif a then (1 : ℤˣ) else -1) =
      (bif !r then 1 else -1) * bif b then 1 else -1) ↔ a = (b ^^ r) := by decide
  have hrev : ∀ (r : Bool) (l : List (Fin n)),
      (if (bif !r then (1 : ℤˣ) else -1) = 1 then l else l.reverse) =
        bif r then l.reverse else l := by
    rintro (_ | _) l <;> rfl
  have hcopy : ∀ (s : Fin n → Bool) (e mate : Fin n → Fin n₁) (l : List (Fin n)) (left : Bool)
      (x : Fin n), Canon.CrossingCode.withCopy e mate s l left x =
        if x ∈ l then if (bif s x then (1 : ℤˣ) else -1) = bif left then 1 else -1 then
          [e x, mate x] else [mate x, e x] else [e x] := by
    intro s e mate l left x
    change (if x ∈ l then _ else _) = if x ∈ l then _ else _
    cases left <;> cases s x <;> rfl
  constructor
  · rintro ⟨e, mate, r, j, s, t, l, hrj, hlj, hl, hu, hσ, hm⟩
    obtain ⟨left, rfl⟩ := hb s
    obtain ⟨rev, rfl⟩ := (Bool.involutive_not.surjective.exists).1 (hb t)
    rw [hrev] at hl
    have hmem : ∀ x, x ∈ (bif rev then l.reverse else l) ↔ x ∈ l := by
      cases rev <;> simp
    have hlj' : (c.lower j).IsRotated l := hlj
    have hbij := bijective_elim hl (ofSimple c h).exists_lower (ofSimple c₁ h₁).exists_lower
      (ofSimple c₁ h₁).nodup_lower (f := fun p : {p // p ∈ l} => mate p)
      (fun hw p q hpq => Subtype.ext
        (List.inj_on_of_nodup_map hw ((hmem p).2 p.2) ((hmem q).2 q.2) hpq))
      fun y => List.mem_map.trans (by simp [hmem])
    have hj : ∀ k, (c.lower k).IsRotated (Function.update c.lower j l k) := fun k => by
      by_cases hk : k = j
      · subst hk
        simpa using hlj'
      · simp [hk, List.IsRotated.refl]
    obtain ⟨M, M', hM, hM', hr, hMk, hrk⟩ := exists_lists
      (isInsertion_of_isRotated hl hj fun _ => List.IsRotated.refl _)
    have hMj : M j = l := (hMk j hrj.symm).trans (Function.update_self _ _ _)
    refine ⟨⟨c.upper, M, c.isPositive⟩, ⟨fun k => (c.upper k).flatMap
      (Canon.CrossingCode.withCopy e mate c.isPositive (M j) left), M', c₁.isPositive⟩,
      ⟨fun k => (hj k).trans (hM k), fun _ => List.IsRotated.refl _, rfl⟩, ⟨hM', fun k => ?_, rfl⟩,
      r, j, left, rev, e, mate, M r, [], hrj, ?_, (List.append_nil _).symm, fun k => rfl, ?_, hrk,
      fun x => (hs _ _).1 (hσ x), fun x hx => (ht _ _ _).1 (hm x (hlj'.mem_iff.2 (hMj ▸ hx)))⟩
    · have : ∀ x, (x ∈ (ofSimple c h).lower j) = (x ∈ M j) := fun x =>
        propext (hMj ▸ hlj'.mem_iff)
      have hk := hu k
      simp only [this] at hk
      have h2 := funext (hcopy c.isPositive e mate (M j) left)
      exact h2 ▸ hk
    · subst hMj
      exact hbij
    · subst hMj
      exact hr.trans (congrArg _ (List.append_nil _).symm)
  · rintro ⟨c', c₁', hc, hc₁, hsl⟩
    have h' := hc.isSimple h
    have h₁' := hc₁.isSimple h₁
    refine isLowerSlide_of_isTurned (C := ofSimple c' h') (D := ofSimple c₁' h₁') ?_
      (hc.ofSimple h h') (hc₁.ofSimple h₁ h₁')
    obtain ⟨r, j, left, rev, e, mate, u, v, hrj, -, hr, hu, hr₁, hl, hσ, hm⟩ := hsl
    refine ⟨e, mate, r, j, bif left then 1 else -1, bif !rev then 1 else -1, c'.lower j, hrj,
      List.IsRotated.refl _, isInsertion_of_eq hr (by rw [hrev]; exact hr₁) hl, fun k => ?_,
      fun x => (hs _ _).2 (hσ x), fun x hx => (ht _ _ _).2 (hm x hx)⟩
    have := hu k
    rw [funext (hcopy c'.isPositive e mate (c'.lower j) left)] at this
    exact this ▸ List.IsRotated.refl _

/-- **The slides agree**, up to the base points.  In the proofs a slide of upper circles is one of
lower circles after the families are exchanged. -/
theorem isSlide_iff (h : c.IsSimple) (h₁ : c₁.IsSimple) :
    (ofSimple c h).IsSlide (ofSimple c₁ h₁) ↔ ∃ c' c₁', IsTurned c c' ∧ IsTurned c₁ c₁' ∧
      (c'.IsSlide c₁' ∨ c'.swap.IsSlide c₁'.swap) := by
  refine (or_congr (isLowerSlide_iff h h₁) (isLowerSlide_iff h.swap h₁.swap)).trans
    ⟨?_, ?_⟩
  · rintro (⟨c', c₁', hc, hc₁, hs⟩ | ⟨c', c₁', hc, hc₁, hs⟩)
    · exact ⟨c', c₁', hc, hc₁, Or.inl hs⟩
    · exact ⟨c'.swap, c₁'.swap, ⟨hc.2.1, hc.1, hc.2.2⟩, ⟨hc₁.2.1, hc₁.1, hc₁.2.2⟩, Or.inr hs⟩
  · rintro ⟨c', c₁', hc, hc₁, hs | hs⟩
    · exact Or.inl ⟨c', c₁', hc, hc₁, hs⟩
    · exact Or.inr ⟨c'.swap, c₁'.swap, ⟨hc.2.1, hc.1, hc.2.2⟩, ⟨hc₁.2.1, hc₁.1, hc₁.2.2⟩, hs⟩

/-- **The stabilisations agree** on simple codes, up to the name of the new crossing. -/
theorem stabilise_addHandle (h : c.IsSimple) (σ : Bool) :
    (∀ i, ((ofSimple c h).stabilise (bif σ then 1 else -1)).lower i =
      ((ofSimple (c.addHandle σ) (h.addHandle σ)).lower i).map finSuccEquivLast) ∧
    (∀ i, ((ofSimple c h).stabilise (bif σ then 1 else -1)).upper i =
      ((ofSimple (c.addHandle σ) (h.addHandle σ)).upper i).map finSuccEquivLast) ∧
    ∀ p, ((ofSimple c h).stabilise (bif σ then 1 else -1)).sign (finSuccEquivLast p) =
      (ofSimple (c.addHandle σ) (h.addHandle σ)).sign p := by
  have hmap : ∀ l : List (Fin n), l.map some = (l.map Fin.castSucc).map finSuccEquivLast := by
    intro l
    simp [Function.comp_def]
  refine ⟨fun i => ?_, fun i => ?_, fun p => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg (fun x => [x]) finSuccEquivLast_last.symm
    · exact hmap _
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg (fun x => [x]) finSuccEquivLast_last.symm
    · exact hmap _
  · refine Fin.lastCases ?_ (fun p => ?_) p <;>
    simp [ofSimple, stabilise, Canon.CrossingCode.addHandle]

end Published3.Links.HeegaardMoves
