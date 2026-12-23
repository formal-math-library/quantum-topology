import Canon.Lemmas.Links2.Proofs.ChordDiagram.SkeletonModule
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.BlockMove
import Canon.Published2.SkeletonChord.Unframed

/-!
# Unframed chord diagrams on a skeleton

For the unframed chord diagrams on a skeleton the proofs set a diagram to zero if it has a chord
that no other chord crosses: both ends or no end of every other chord lie between its ends. The
official relations set to zero only the diagrams with a chord whose ends are neighbours. Modulo the
four-term relations this makes no difference, since the end of a chord may be moved past all the
chords that have both ends between the two ends of this chord. So the spaces are the same, for every
skeleton and every commutative ring.

## Main results

* `Published2.Links.TangleChord.hasIsolatedChord_iff`: the official isolated chords are the pairs of
  neighbouring equal letters.
* `Published2.Links.TangleChord.map_oneTermSubmodule`: the one-term relations agree modulo the
  four-term relations.
* `Published2.Links.TangleChord.unframedEquiv`: the spaces of unframed diagrams are isomorphic, with
  the same classes of diagrams (`unframedEquiv_ofDiagram`) and the same projection from the framed
  diagrams (`unframedEquiv_ofFramed`).
-/

noncomputable section

namespace Published2.Links.TangleChord

open Canon.FiniteType (ChordWord FramedChordSpace ChordSpace)
open _root_.JacobiDiagram (HalfEdge)

variable {T : TangleSkeleton} {n : ℕ}

/-- A cyclic word with two neighbouring equal letters, cut open. -/
theorem eq_or_eq_of_isRotated {α : Type*} {l u s : List α} {a : α} (h : l ~r u ++ a :: a :: s) :
    (∃ x y, l = x ++ a :: a :: y) ∨ ∃ m, l = a :: (m ++ [a]) := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.1 h.symm
  rw [List.rotate_eq_drop_append_take hk]
  have h := List.take_append_drop k (u ++ a :: a :: s)
  generalize (u ++ a :: a :: s).take k = p at h ⊢
  generalize (u ++ a :: a :: s).drop k = q at h ⊢
  obtain ⟨z, rfl, rfl⟩ | ⟨z, rfl, hz⟩ := List.append_eq_append_iff.1 h
  · exact .inl ⟨z, s ++ p, by simp⟩
  · rcases z with - | ⟨b, - | ⟨b', z⟩⟩
    · obtain rfl : a :: a :: s = q := hz
      exact .inl ⟨[], s ++ u, by simp⟩
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hz
      exact .inr ⟨s ++ u, by simp⟩
    · obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 hz
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h'
      exact .inl ⟨q ++ u, z, by simp⟩

/-- Two numbers in an increasing list without a number between them are neighbours. -/
theorem exists_eq_append {L : List ℕ} (hL : L.Pairwise (· < ·)) {t t' : ℕ} (ht : t ∈ L)
    (ht' : t' ∈ L) (htt : t < t') (h : ∀ s ∈ L, t < s → ¬s < t') :
    ∃ l₁ l₂, L = l₁ ++ t :: t' :: l₂ := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ht
  rw [List.pairwise_append, List.pairwise_cons] at hL
  have hr : t' ∈ r := (List.mem_append.1 ht').elim
    (fun h' => absurd (hL.2.2 t' h' t List.mem_cons_self) htt.not_gt)
    fun h' => (List.mem_cons.1 h').resolve_left htt.ne'
  cases r with
  | nil => cases hr
  | cons x r =>
    obtain rfl | hr := List.mem_cons.1 hr
    · exact ⟨l, r, rfl⟩
    · exact absurd ((List.pairwise_cons.1 hL.2.1.2).1 _ hr)
        (h x (by simp) (hL.2.1.1 x List.mem_cons_self))

/-- Two numbers in an increasing list without a smaller or larger one are at its ends. -/
theorem exists_eq_cons_append {L : List ℕ} (hL : L.Pairwise (· < ·)) {t t' : ℕ} (ht : t ∈ L)
    (ht' : t' ∈ L) (htt : t < t') (h : ∀ s ∈ L, ¬(s < t ∨ t' < s)) :
    ∃ m, L = t :: (m ++ [t']) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ht
  rw [List.pairwise_append, List.pairwise_cons] at hL
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    h x (by simp [hx]) (.inl (hL.2.2 x hx t List.mem_cons_self))
  obtain ⟨m, q, rfl⟩ := List.append_of_mem ((List.mem_cons.1 ht').resolve_left htt.ne')
  obtain rfl : q = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    h x (by simp [hx]) (.inr ((List.pairwise_cons.1 (List.pairwise_append.1 hL.2.1.2).2.1).1 x hx))
  exact ⟨m, rfl⟩

/-- A chord diagram has an isolated chord exactly if its words have two neighbouring equal
letters. -/
theorem hasIsolatedChord_iff {w : ChordWord (bare T) (Fin n)} {D : JacobiDiagram T Empty}
    {ℓ : HalfEdge T Empty → Option (Fin n)} (h : IsLabelling w D ℓ) :
    D.HasIsolatedChord ↔ ∃ c u a s, (bare T).SameOrder c (w.word c) (u ++ a :: a :: s) := by
  constructor
  · rintro ⟨c, t, t', htt, hp, hcase⟩
    have ht : .foot c t ∈ D.ends := by
      by_contra ht
      rw [(D.pair_eq_self _).2 ht] at hp
      exact htt.ne (foot_injective c hp)
    have ht' : .foot c t' ∈ D.ends := hp ▸ pair_mem ht
    obtain ⟨a, ha⟩ := h.exists_eq_some ht
    have ha' : ℓ (.foot c t') = some a := by rw [← hp, h.label_pair _ ht, ha]
    have hsome : ∀ l : List ℕ, (∀ x ∈ l, x ∈ line D c) →
        ∃ u : List (Fin n), u.map some = l.map fun t => ℓ (.foot c t) := fun l hl =>
      exists_map_some fun x hx => h.exists_eq_some (mem_line.1 (hl x hx))
    have hinj := List.map_injective_iff.2 (Option.some_injective (Fin n))
    rcases hcase with hno | ⟨hc, hno⟩
    · obtain ⟨l₁, l₂, hl⟩ := exists_eq_append (pairwise_line D c) (mem_line.2 ht) (mem_line.2 ht')
        htt fun s hs h₁ h₂ => hno s h₁ h₂ (mem_line.1 hs)
      obtain ⟨u, hu⟩ := hsome l₁ fun x hx => by simp [hl, hx]
      obtain ⟨s, hs⟩ := hsome l₂ fun x hx => by simp [hl, hx]
      exact ⟨c, u, a, s, .of_eq (hinj (by simp [h.word_eq, hl, hu, hs, ha, ha']))⟩
    · obtain ⟨m, hl⟩ := exists_eq_cons_append (pairwise_line D c) (mem_line.2 ht) (mem_line.2 ht')
        htt fun s hs h' => hno s h' (mem_line.1 hs)
      obtain ⟨u, hu⟩ := hsome m fun x hx => by simp [hl, hx]
      have hw : w.word c = a :: (u ++ [a]) := hinj (by simp [h.word_eq, hl, hu, ha, ha'])
      cases c with
      | inr c => cases hc
      | inl c =>
        have h' : w.word (.inl c) ~r u ++ [a, a] := ⟨1, by rw [hw]; simp⟩
        exact ⟨.inl c, u, a, [], h'⟩
  · rintro ⟨c, u, a, s, hw⟩
    have hcase : (∃ x y, w.word c = x ++ a :: a :: y) ∨
        c.isLeft = true ∧ ∃ m, w.word c = a :: (m ++ [a]) := by
      cases c with
      | inl c => exact (eq_or_eq_of_isRotated hw).imp id fun h => ⟨rfl, h⟩
      | inr c => exact .inl ⟨u, s, hw⟩
    have hpair : ∀ {t t'}, t ∈ line D c → t' ∈ line D c → t < t' → ℓ (.foot c t) = some a →
        ℓ (.foot c t') = some a → D.pair (.foot c t) = .foot c t' := fun ht ht' htt ha ha' =>
      ((h.eq_or_eq_pair (mem_line.1 ht) (mem_line.1 ht') (ha.trans ha'.symm)).resolve_left
        fun e => htt.ne' (foot_injective c e)).symm
    have hL := pairwise_line D c
    rcases hcase with ⟨x, y, hxy⟩ | ⟨hc, m, hm⟩
    · have hl := (h.word_eq c).symm.trans (congrArg (List.map some) hxy)
      obtain ⟨l, r, hr, -, hr'⟩ := List.map_eq_append_iff.1 (hl.trans List.map_append)
      obtain ⟨t, r, rfl, ht, hr'⟩ := List.map_eq_cons_iff.1 hr'
      obtain ⟨t', r, rfl, ht', -⟩ := List.map_eq_cons_iff.1 hr'
      simp only [hr, List.pairwise_append, List.pairwise_cons, List.mem_cons,
        forall_eq_or_imp] at hL
      obtain ⟨-, ⟨⟨htt, -⟩, h₂, -⟩, h₁⟩ := hL
      refine ⟨c, t, t', htt, hpair (by simp [hr]) (by simp [hr]) htt ht ht',
        .inl fun s hs hs' he => ?_⟩
      have := mem_line.2 he
      rw [hr] at this
      simp only [List.mem_append, List.mem_cons] at this
      rcases this with h | rfl | rfl | h
      · exact hs.not_gt (h₁ s h).1
      · exact lt_irrefl _ hs
      · exact lt_irrefl _ hs'
      · exact hs'.not_gt (h₂ s h)
    · have hl := (h.word_eq c).symm.trans (congrArg (List.map some) hm)
      obtain ⟨t, r, hr, ht, hr'⟩ := List.map_eq_cons_iff.1 hl
      obtain ⟨l, r, rfl, -, hr'⟩ := List.map_eq_append_iff.1 (hr'.trans List.map_append)
      obtain ⟨t', r, rfl, ht', hr'⟩ := List.map_eq_cons_iff.1 hr'
      obtain rfl := List.map_eq_nil_iff.1 hr'
      simp only [hr, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq] at hL
      obtain ⟨h₁, -, -, h₂⟩ := hL
      have htt := h₁ t' (.inr rfl)
      refine ⟨c, t, t', htt, hpair (by simp [hr]) (by simp [hr]) htt ht ht',
        .inr ⟨hc, fun s hs he => ?_⟩⟩
      have := mem_line.2 he
      rw [hr] at this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | h | rfl
      · omega
      · have := h₁ s (.inl h)
        have := h₂ s h
        omega
      · omega

variable (R : Type*) [CommRing R]

/-- Modulo the four-term relations a chord that no other chord crosses has neighbouring ends: one of
its ends may be moved past the chords between them. -/
theorem exists_ofDiagram_eq {w : ChordWord (bare T) (Fin n)} {a : Fin n} (h : w.IsIsolated a) :
    ∃ v : ChordWord (bare T) (Fin n), (∃ c u s, v.word c = u ++ a :: a :: s) ∧
      FramedChordSpace.ofDiagram R (.mk w) = FramedChordSpace.ofDiagram R (.mk v) := by
  obtain ⟨c, u, b, s, hw, hb⟩ := h
  have hcount : ∀ l, (w.word c).Perm l → ∀ x, ∑ d, (Function.update w.word c l d).count x = 2 :=
    fun l hl x => by
      rw [← w.count_eq_two x]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d = c
      · subst hd
        rw [Function.update_self, hl.count_eq]
      · rw [Function.update_of_ne hd]
  have h₁ : (w.word c).Perm (u ++ a :: (b ++ a :: s)) := by simpa using hw.perm
  have h₂ : (w.word c).Perm (u ++ (b ++ a :: a :: s)) :=
    h₁.trans (List.Perm.append_left u List.perm_middle.symm)
  have ha : a ∉ b := fun ha => by
    have := hb a ha
    have := Finset.single_le_sum (f := fun d => (w.word d).count a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
    rw [w.count_eq_two, h₁.count_eq] at this
    simp at this
    omega
  refine ⟨⟨_, hcount _ h₂⟩, ⟨c, u ++ b, s, by simp⟩, ?_⟩
  rw [← ChordWord.classOf_word_fin, ← ChordWord.classOf_word_fin,
    ← ChordWord.classOf_cons_block w.word c u b (a :: s) a (Fintype.card_fin n) hb ha (hcount _ h₁)]
  refine ChordWord.classOf_congr_order fun d => ?_
  by_cases hd : d = c
  · subst hd
    simpa using hw
  · rw [Function.update_of_ne hd]

/-- Modulo the four-term relations a diagram with an isolated chord in the sense of the proofs is an
official diagram with an isolated chord. -/
theorem exists_framedEquiv_eq {D : Canon.FiniteType.ChordDiagram (bare T) n}
    (hD : D.HasIsolatedChord) : ∃ E : T.ChordGenerator n, E.1.HasIsolatedChord ∧
      framedEquiv T n R (.ofDiagram R D) = Submodule.Quotient.mk (.single E 1) := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨a, ha⟩ := hD
  obtain ⟨v, ⟨c, u, s, hv⟩, h⟩ := exists_ofDiagram_eq R ha
  obtain ⟨E, ℓ, hE⟩ := exists_isLabelling_diagram v
  refine ⟨E, (hasIsolatedChord_iff hE).2 ⟨c, u, a, s, .of_eq hv⟩, ?_⟩
  rw [h, ← (Equiv.symm_apply_eq _).2 (diagramEquiv_mk hE).symm, framedEquiv_ofDiagram]

/-- A diagram with an isolated chord in the sense of the proofs is zero in the official space of
unframed diagrams. -/
theorem ofFramed_framedEquiv_eq_zero {D : Canon.FiniteType.ChordDiagram (bare T) n}
    (hD : D.HasIsolatedChord) :
    SkeletonChord.ofFramed R T n (framedEquiv T n R (.ofDiagram R D)) = 0 := by
  obtain ⟨E, hE, h⟩ := exists_framedEquiv_eq R hD
  rw [h]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_right (Submodule.subset_span ⟨E, hE, rfl⟩))

/-- A diagram with an isolated chord in the official sense has one in the sense of the proofs. -/
theorem hasIsolatedChord_symm {D : T.ChordGenerator n} (hD : D.1.HasIsolatedChord) :
    ((diagramEquiv T n).symm (Quotient.mk _ D)).HasIsolatedChord := by
  obtain ⟨w, ℓ, h⟩ := exists_isLabelling_word D
  obtain ⟨c, u, a, s, hw⟩ := (hasIsolatedChord_iff h).1 hD
  rw [(Equiv.symm_apply_eq _).2 (diagramEquiv_mk h).symm]
  exact ⟨a, c, u, [], s, by simpa using hw, by simp⟩

/-- The official relations of the unframed diagrams hold in the space of the proofs. -/
theorem unframedRelations_le_ker : T.chordRelations R n ⊔ SkeletonChord.oneTerm R T n ≤
    LinearMap.ker (ChordSpace.ofFramed R ∘ₗ
      Finsupp.linearCombination R (framedClass (T := T) (n := n) R)) := by
  refine sup_le (chordRelations_le_ker.trans (LinearMap.ker_le_ker_comp _ _))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul]
  exact ChordSpace.satisfiesOneTerm_ofDiagram R _ (hasIsolatedChord_symm hD)

/-- The relations of the unframed diagrams of the proofs hold in the official space. -/
theorem satisfiesFourTerm_ofFramed : Canon.FiniteType.SatisfiesFourTerm
    fun D => SkeletonChord.ofFramed R T n (framedEquiv T n R (.ofDiagram R D)) := fun F => by
  simpa only [map_sum, map_sub, map_zero] using
    congrArg (fun x => SkeletonChord.ofFramed R T n (framedEquiv T n R x))
      (FramedChordSpace.satisfiesFourTerm_ofDiagram R F)

/-- The official class of a combination of unframed diagrams of the proofs. -/
def toUnframed : ChordSpace R (bare T) n →ₗ[R] SkeletonChord.UnframedSpace R T n :=
  ChordSpace.lift _ (satisfiesFourTerm_ofFramed R) fun _ => ofFramed_framedEquiv_eq_zero R

/-- The class of an official combination of unframed diagrams in the space of the proofs. -/
def ofUnframed : SkeletonChord.UnframedSpace R T n →ₗ[R] ChordSpace R (bare T) n :=
  Submodule.liftQ _ _ (unframedRelations_le_ker R)

/-- The class of a diagram is the class of every official diagram that shows the same words. -/
theorem toUnframed_ofDiagram (D : T.ChordGenerator n) : toUnframed R
    (ChordSpace.ofDiagram R ((diagramEquiv T n).symm (Quotient.mk _ D))) =
      SkeletonChord.ofDiagram R D := by
  refine (ChordSpace.lift_ofDiagram _ (satisfiesFourTerm_ofFramed R) _ _).trans ?_
  rw [framedEquiv_ofDiagram]
  rfl

/-- The class of an official diagram is the class of the diagram with the same words. -/
theorem ofUnframed_ofDiagram (D : T.ChordGenerator n) : ofUnframed R
    (SkeletonChord.ofDiagram R D) =
      ChordSpace.ofDiagram R ((diagramEquiv T n).symm (Quotient.mk _ D)) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
  rfl

variable (T n)

/-- **The unframed chord diagrams with `n` chords on the circles and arcs of an official skeleton
are the official ones**, over every commutative ring. -/
def unframedEquiv : ChordSpace R (bare T) n ≃ₗ[R] SkeletonChord.UnframedSpace R T n :=
  .ofLinearMap (toUnframed R) (ofUnframed R)
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun D => LinearMap.ext_ring <|
      (congrArg _ (ofUnframed_ofDiagram R D)).trans (toUnframed_ofDiagram R D))
    (ChordSpace.linearMap_ext fun D => by
      obtain ⟨E, rfl⟩ := exists_symm_eq D
      exact (congrArg _ (toUnframed_ofDiagram R E)).trans (ofUnframed_ofDiagram R E))

variable {T n}

/-- **The class of a diagram** is the class of every official diagram that shows the same words. -/
theorem unframedEquiv_ofDiagram (D : T.ChordGenerator n) : unframedEquiv T n R
    (ChordSpace.ofDiagram R ((diagramEquiv T n).symm (Quotient.mk _ D))) =
      SkeletonChord.ofDiagram R D :=
  toUnframed_ofDiagram R D

/-- **Forgetting the framing** means the same in both versions. -/
theorem unframedEquiv_ofFramed (x : FramedChordSpace R (bare T) n) :
    unframedEquiv T n R (ChordSpace.ofFramed R x) =
      SkeletonChord.ofFramed R T n (framedEquiv T n R x) :=
  LinearMap.congr_fun (f := toUnframed R ∘ₗ ChordSpace.ofFramed R)
    (g := SkeletonChord.ofFramed R T n ∘ₗ (framedEquiv T n R).toLinearMap)
    (FramedChordSpace.linearMap_ext fun D => ChordSpace.lift_ofDiagram _
      (satisfiesFourTerm_ofFramed R) (fun _ => ofFramed_framedEquiv_eq_zero R) D) x

/-- **The one-term relations** agree modulo the four-term relations: the proofs set every diagram to
zero that has a chord which no other chord crosses, the official relations those with a chord whose
ends are neighbours. -/
theorem map_oneTermSubmodule :
    ((Canon.FiniteType.oneTermSubmodule R (bare T) n).map
      (Canon.FiniteType.fourTermSubmodule R (bare T) n).mkQ).map (framedEquiv T n R).toLinearMap =
      (SkeletonChord.oneTerm R T n).map (T.chordRelations R n).mkQ := by
  simp only [Canon.FiniteType.oneTermSubmodule, SkeletonChord.oneTerm,
    TangleSkeleton.oneTermRelations, Submodule.map_span]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨_, ⟨D, hD, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨E, hE, h⟩ := exists_framedEquiv_eq R hD
    exact ⟨_, ⟨E, hE, rfl⟩, h.symm⟩
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨_, hasIsolatedChord_symm hE, rfl⟩, rfl⟩, framedEquiv_ofDiagram R E⟩

end Published2.Links.TangleChord

end
