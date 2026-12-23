/-
Nets of hubs.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Joins
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Spherical
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.States
import Mathlib.Logic.Relation

/-!
# Nets of hubs

The vertices of a triangulated sphere are hubs, joined by the edges.  Two hubs with a common edge
can be replaced by one, in which the two ends of this edge come next to each other.  Whatever edges
are chosen, the hub that remains in the end has the same states.

## Main definitions

* `FurtherNotions.RTDefect.Hub.JoinStep`: two hubs of a net are joined.

## Main results

* `FurtherNotions.RTDefect.Hub.nonempty_linearEquiv_of_joinStep`: the states of the last hub do not
  depend on the order of the joins.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect.Hub

variable {V : Type*} {B : Type u} [Category.{v} B] [MonoidalCategory B] {W : Type w}

/-- Hubs are the same wherever one starts to read them. -/
def turnedSetoid (θ : 𝟭 B ≅ 𝟭 B) (D : Type*) (A : W → B) : Setoid (Hub D A) :=
  ⟨IsTurned θ, IsTurned.refl, IsTurned.symm, IsTurned.trans⟩

variable {θ : 𝟭 B ≅ 𝟭 B} {A : W → B}

/-- The ends of the edges around a hub. -/
def cycle {D : Type*} : Quotient (turnedSetoid θ D A) → Cycle D :=
  Quotient.lift (fun F => (F.ends : Cycle D)) fun _ _ ⟨l, l', h, h', _⟩ => by
    rw [Cycle.coe_eq_coe, h, h']
    exact List.isRotated_append

section Cuts

/-- The end `x` comes last in `l`, or the other end of its edge comes first in `l'`. -/
def IsCut (x : V × V) (l l' : List (V × V)) : Prop :=
  x ∈ l.getLast? ∨ x.swap ∈ l'.head?

variable {x y : V × V} {l l' L : List (V × V)}

theorem IsCut.append (h : IsCut x l l') (m m' : List (V × V)) : IsCut x (m ++ l) (l' ++ m') := by
  refine h.imp (fun h => ?_) fun h => ?_
  · rwa [List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at h)]
  · rwa [List.head?_append_of_ne_nil _ (by rintro rfl; simp at h)]

theorem IsCut.exists_append (h : IsCut x L L) (hy : y ∈ L ∨ y.swap ∈ L) (hxy : x ≠ y) :
    ∃ l l', L = l ++ l' ∧ IsCut y l l' ∧ IsCut x l' l := by
  rcases hy with hy | hy
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
    refine ⟨s ++ [y], t, by simp, .inl (by simp), h.imp (fun h => ?_) fun h => ?_⟩
    · cases t with
      | nil => exact absurd (by simpa using h) hxy.symm
      | cons a t => simpa using h
    · cases s with
      | nil => simpa using h
      | cons a s => simpa using h
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
    refine ⟨s, y.swap :: t, rfl, .inr (by simp), h.imp (fun h => ?_) fun h => ?_⟩
    · simpa using h
    · cases s with
      | nil => exact absurd (by simpa using h) hxy.symm
      | cons a s => simpa using h

theorem IsCut.mem_or (h : IsCut x l l') : x ∈ l ∨ x.swap ∈ l' :=
  h.imp List.mem_of_getLast? List.mem_of_head?

theorem IsCut.notMem (hl : IsCut x l l) (hl' : IsCut x l' l') (hn : (l ++ l').Nodup) :
    (x ∈ l → x.swap ∉ l) ∧ (x ∈ l' → x.swap ∉ l') := by
  have hd := List.disjoint_of_nodup_append hn
  exact ⟨fun h h' => hl'.mem_or.elim (hd h) (hd h'), fun h h' => hl.mem_or.elim (hd · h) (hd · h')⟩

/-- An edge leads from the end of one of the lists `l` and `l'` to the beginning of the other one:
the end `x` comes last in one of them, and the other end of its edge comes first in the other. -/
def IsSeam (x : V × V) (l l' : List (V × V)) : Prop :=
  x ∈ l.getLast? ∧ x.swap ∈ l'.head? ∨ x ∈ l'.getLast? ∧ x.swap ∈ l.head?

theorem IsSeam.symm (h : IsSeam x l l') : IsSeam x l' l := Or.symm h

theorem IsSeam.isCut (h : IsSeam x l l') : IsCut x l l ∧ IsCut x l' l' :=
  h.elim (fun h => ⟨.inl h.1, .inr h.2⟩) fun h => ⟨.inr h.2, .inl h.1⟩

theorem IsCut.isSeam (hl : IsCut x l l) (hl' : IsCut x l' l') (hn : (l ++ l').Nodup) :
    IsSeam x l l' := by
  have hd := List.disjoint_of_nodup_append hn
  rcases hl with hl | hl <;> rcases hl' with hl' | hl'
  · exact (hd (List.mem_of_getLast? hl) (List.mem_of_getLast? hl')).elim
  · exact .inl ⟨hl, hl'⟩
  · exact .inr ⟨hl', hl⟩
  · exact (hd (List.mem_of_head? hl) (List.mem_of_head? hl')).elim

end Cuts

section Joined

variable {F F' G G' : Hub (V × V) A} {x y : V × V} {l l' : List (V × V)}
  {a b c d d' : Quotient (turnedSetoid θ (V × V) A)}

theorem IsCut.mem (h : IsCut x (l ++ l') (l ++ l')) (hl : l ≠ []) (hl' : l' ≠ []) :
    x ∈ l' ∨ x.swap ∈ l :=
  h.imp (fun h => List.mem_of_getLast? (by rwa [List.getLast?_append_of_ne_nil _ hl'] at h))
    fun h => List.mem_of_head? (by rwa [List.head?_append_of_ne_nil _ hl] at h)

/-- The place where a hub is cut determines it. -/
theorem IsTurned.of_isCut (h : IsTurned θ F G) (hn : F.ends.Nodup) (hF : IsCut x F.ends F.ends)
    (hG : IsCut x G.ends G.ends) (hx : x ∈ F.ends → x.swap ∉ F.ends) :
    IsTurnedBy θ [] F.ends F G := by
  obtain ⟨l, l', h₁, h₂, e, he, he'⟩ := h
  by_cases hl : l = []
  · subst hl
    exact ⟨rfl, h₂.trans (congrArg (· ++ []) h₁.symm), e, h₁ ▸ he, he'⟩
  by_cases hl' : l' = []
  · subst hl'
    refine .of_iso (h₁.trans ((List.append_nil _).trans h₂.symm)) (turnIso θ F.obj ≪≫ e)
      fun x hx i => ?_
    rw [he' x (by simpa [h₁] using hx), conjAct_trans]
  rw [h₁] at hF hn hx
  rw [h₂] at hG
  have hd := List.disjoint_of_nodup_append hn
  rcases hF.mem hl hl' with h | h <;> rcases hG.mem hl' hl with h' | h'
  · exact (hd h' h).elim
  · exact (hx (List.mem_append_right _ h) (List.mem_append_right _ h')).elim
  · exact (hx (List.mem_append_left _ h') (List.mem_append_left _ h)).elim
  · exact (hd h h').elim

theorem IsTurned.perm (h : IsTurned θ F G) : F.ends.Perm G.ends := by
  obtain ⟨l, l', h₁, h₂, -⟩ := h
  rw [h₁, h₂]
  exact List.perm_append_comm

/-- Two places where a hub is cut. -/
theorem IsTurned.exists_isCut (h : IsTurned θ F G) (hn : F.ends.Nodup)
    (hF : IsCut x F.ends F.ends) (hG : IsCut y G.ends G.ends) (hxy : x ≠ y)
    (hy : y ∈ F.ends → y.swap ∉ F.ends) :
    ∃ l l', IsTurnedBy θ l l' F G ∧ IsCut y l l' ∧ IsCut x l' l := by
  obtain ⟨l, l', hl, h₁, h₂⟩ := hF.exists_append
    (hG.mem_or.imp h.perm.mem_iff.2 h.perm.mem_iff.2) hxy
  obtain ⟨F', hF'⟩ := exists_isTurnedBy θ hl hn
  have hp := (IsTurned.perm ⟨_, _, hF'⟩).symm
  refine ⟨l, l', hF'.trans_iso ((IsTurned.trans (.symm ⟨_, _, hF'⟩) h).of_isCut (hp.nodup_iff.2 hn)
    ?_ hG fun h h' => hy (hp.mem_iff.1 h) (hp.mem_iff.1 h')), h₁, h₂⟩
  rw [hF'.2.1]
  exact h₁.append l' l

variable [BraidedCategory B]

/-- The hub `d` consists of `a` and `b`, which are joined at the edge with the ends `x` and
`x.swap`: one of the two hubs is read up to `x` and the other one from `x.swap` on. -/
def Joined (x : V × V) (a b d : Quotient (turnedSetoid θ (V × V) A)) : Prop :=
  ∃ F G : Hub (V × V) A, IsSeam x F.ends G.ends ∧ Quotient.mk _ F = a ∧ Quotient.mk _ G = b ∧
    Quotient.mk _ (F.join G) = d

/-- The ends of edges around a hub. -/
abbrev endSet (a : Quotient (turnedSetoid θ (V × V) A)) : Multiset (V × V) :=
  (cycle a).toMultiset

theorem Joined.unique (h : Joined x a b d) (h' : Joined x a b d')
    (hn : (endSet a + endSet b).Nodup) : d = d' := by
  obtain ⟨F, G, hx, rfl, rfl, rfl⟩ := h
  obtain ⟨F', G', hx', e, e', rfl⟩ := h'
  obtain ⟨hF, hG⟩ := hx.isCut
  obtain ⟨hF', hG'⟩ := hx'.isCut
  have hn : (F.ends ++ G.ends).Nodup := hn
  obtain ⟨h₁, h₂⟩ := hF.notMem hG hn
  exact Quotient.sound ⟨_, _, .join
    ((Quotient.exact e.symm).of_isCut hn.of_append_left hF hF' h₁)
    ((Quotient.exact e'.symm).of_isCut hn.of_append_right hG hG' h₂)⟩

theorem Joined.symm (hθ : IsTwist θ) (h : Joined x a b d) (hn : (endSet a + endSet b).Nodup) :
    Joined x b a d := by
  obtain ⟨F, G, hx, rfl, rfl, rfl⟩ := h
  exact ⟨G, F, hx.symm, rfl, rfl, Quotient.sound (.symm ⟨_, _, isTurnedBy_join_comm hθ
    (List.disjoint_of_nodup_append hn)⟩)⟩

/-- If two hubs are joined to a third one at two places, it does not matter which comes first. -/
theorem Joined.exists_joined (hθ : IsTwist θ) (h : Joined x a b d) (h' : Joined y a c d')
    (hn : (endSet a + (endSet b + endSet c)).Nodup) :
    ∃ e, Joined y d c e ∧ Joined x d' b e := by
  obtain ⟨F, G, hFG, rfl, rfl, rfl⟩ := h
  obtain ⟨F', H, hFH, e, rfl, rfl⟩ := h'
  obtain ⟨hF, hG⟩ := hFG.isCut
  obtain ⟨hF', hH⟩ := hFH.isCut
  have hn : (F.ends ++ (G.ends ++ H.ends)).Nodup := hn
  have hFH : (F.ends ++ H.ends).Nodup :=
    hn.sublist ((List.sublist_append_right G.ends H.ends).append_left F.ends)
  have e := Quotient.exact e.symm
  have hFH' : (F'.ends ++ H.ends).Nodup := ((e.perm.append_right H.ends).nodup_iff).1 hFH
  have hxy : x ≠ y := by
    rintro rfl
    have h₁ := List.disjoint_of_nodup_append hn
    have h₂ := List.disjoint_of_nodup_append hn.of_append_right
    rcases hG.mem_or with hG | hG <;> rcases hH.mem_or with hH | hH
    · exact h₂ hG hH
    · exact hF.mem_or.elim (h₁ · (List.mem_append_left _ hG)) (h₁ · (List.mem_append_right _ hH))
    · exact hF.mem_or.elim (h₁ · (List.mem_append_right _ hH)) (h₁ · (List.mem_append_left _ hG))
    · exact h₂ hG hH
  obtain ⟨l, l', hl, hy, hx⟩ := e.exists_isCut hn.of_append_left hF hF' hxy fun h h' =>
    (hF'.notMem hH hFH').1 (e.perm.mem_iff.1 h) (e.perm.mem_iff.1 h')
  obtain ⟨K, hK⟩ := exists_isTurnedBy θ (F := F.join G) (l := l) (l' := l' ++ G.ends)
    ((congrArg (· ++ G.ends) hl.1).trans (List.append_assoc _ _ _))
      (hn.sublist ((List.sublist_append_left _ _).append_left _))
  obtain ⟨K', hK'⟩ := exists_isTurnedBy θ (F := F'.join H) (l := l') (l' := l ++ H.ends)
    ((congrArg (· ++ H.ends) hl.2.1).trans (List.append_assoc _ _ _)) hFH'
  have hp : (F.join G).ends.Perm K.ends := IsTurned.perm ⟨_, _, hK⟩
  have hp' : (F'.join H).ends.Perm K'.ends := IsTurned.perm ⟨_, _, hK'⟩
  refine ⟨Quotient.mk _ (K.join H), ⟨K, H, IsCut.isSeam ?_ hH ?_, Quotient.sound (.symm ⟨_, _, hK⟩),
    rfl, rfl⟩, ⟨K', G, IsCut.isSeam ?_ hG ?_, Quotient.sound (.symm ⟨_, _, hK'⟩), rfl,
      Quotient.sound (.symm (isTurned_join_join hθ hl hK hK' hn))⟩⟩
  · rw [hK.2.1]
    simpa using hy.append (l' ++ G.ends) (G.ends ++ l)
  · refine (hp.append_right H.ends).nodup_iff.1 ?_
    rwa [← List.append_assoc] at hn
  · rw [hK'.2.1]
    simpa using hx.append (l ++ H.ends) (H.ends ++ l')
  · refine (hp'.append_right G.ends).nodup_iff.1 ?_
    refine (List.Perm.nodup_iff ?_).1 hn
    exact (e.perm.append List.perm_append_comm).trans (.of_eq (List.append_assoc _ _ _).symm)

/-- Two hubs can be joined at a common edge. -/
theorem exists_joined (hx : x ∈ cycle a) (hx' : x.swap ∈ cycle b)
    (hn : (endSet a + endSet b).Nodup) : ∃ d, Joined x a b d := by
  induction a using Quotient.inductionOn with | h F =>
  induction b using Quotient.inductionOn with | h G =>
  have hn : (F.ends ++ G.ends).Nodup := hn
  obtain ⟨s, t, h⟩ := List.append_of_mem (show x ∈ F.ends from hx)
  obtain ⟨s', t', h'⟩ := List.append_of_mem (show x.swap ∈ G.ends from hx')
  obtain ⟨F', hF⟩ :=
    exists_isTurnedBy θ (l := s ++ [x]) (l' := t) (by rw [h]; simp) hn.of_append_left
  obtain ⟨G', hG⟩ := exists_isTurnedBy θ h' hn.of_append_right
  refine ⟨_, F', G', .inl ⟨?_, ?_⟩, Quotient.sound (.symm ⟨_, _, hF⟩),
    Quotient.sound (.symm ⟨_, _, hG⟩), rfl⟩
  · rw [hF.2.1, ← List.append_assoc]
    simp
  · rw [hG.2.1]
    simp

end Joined

section Nets

variable [BraidedCategory B] {x : V × V} {a b c d d' : Quotient (turnedSetoid θ (V × V) A)}
  {N N' R : Multiset (Quotient (turnedSetoid θ (V × V) A))}

variable (θ) in
/-- Two hubs of a net are joined at an edge between them. -/
inductive JoinStep : Multiset (Quotient (turnedSetoid θ (V × V) A)) →
    Multiset (Quotient (turnedSetoid θ (V × V) A)) → Prop
  | intro (F G : Hub (V × V) A) (x : V × V) (R : Multiset (Quotient (turnedSetoid θ (V × V) A)))
      (hF : F.ends.getLast? = some x) (hG : G.ends.head? = some x.swap) :
      JoinStep (Quotient.mk _ F ::ₘ Quotient.mk _ G ::ₘ R) (Quotient.mk _ (F.join G) ::ₘ R)

theorem JoinStep.card (h : JoinStep θ N N') : N.card = N'.card + 1 := by
  obtain ⟨F, G, x, R, -, -⟩ := h
  simp

theorem JoinStep.ne_zero (h : JoinStep θ N N') : N' ≠ 0 := by
  obtain ⟨F, G, x, R, -, -⟩ := h
  exact Multiset.cons_ne_zero

theorem JoinStep.ne_singleton (h : JoinStep θ N N') : N ≠ {a} := by
  rintro rfl
  exact h.ne_zero (Multiset.card_eq_zero.1 (by simpa using h.card.symm))

theorem eq_of_reflTransGen (h : Relation.ReflTransGen (JoinStep θ) {a} {b}) : a = b := by
  rcases h.cases_head with e | ⟨_, h, -⟩
  · exact Multiset.singleton_inj.1 e
  · exact (h.ne_singleton rfl).elim

theorem JoinStep.exists_joined (h : JoinStep θ N N') :
    ∃ x a b d R, Joined x a b d ∧ N = a ::ₘ b ::ₘ R ∧ N' = d ::ₘ R := by
  obtain ⟨F, G, x, R, hF, hG⟩ := h
  exact ⟨x, _, _, _, R, ⟨F, G, .inl ⟨hF, hG⟩, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem Joined.joinStep (hθ : IsTwist θ) (h : Joined x a b d) (hn : (endSet a + endSet b).Nodup)
    (R : Multiset (Quotient (turnedSetoid θ (V × V) A))) :
    JoinStep θ (a ::ₘ b ::ₘ R) (d ::ₘ R) := by
  obtain ⟨F, G, ⟨hF, hG⟩ | ⟨hG, hF⟩, rfl, rfl, rfl⟩ := h
  · exact .intro F G x R hF hG
  · have hd := List.disjoint_of_nodup_append (show (F.ends ++ G.ends).Nodup from hn)
    rw [Multiset.cons_swap, show Quotient.mk (turnedSetoid θ (V × V) A) (F.join G) =
      Quotient.mk _ (G.join F) from Quotient.sound ⟨_, _, isTurnedBy_join_comm hθ hd⟩]
    exact .intro G F x R hG hF

theorem JoinStep.isSpherical (h : JoinStep θ N N') (hN : IsSpherical (N.map cycle)) :
    IsSpherical (N'.map cycle) := by
  obtain ⟨F, G, x, R, hF, hG⟩ := h
  rw [Multiset.map_cons] at hN ⊢
  rw [Multiset.map_cons] at hN
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hF
  obtain ⟨l', hl'⟩ := List.head?_eq_some_iff.1 hG
  exact hN.join (congrArg _ hl) (congrArg _ hl') (congrArg _ (congrArg₂ _ hl hl'))

omit [BraidedCategory B] in
theorem nodup_of_isSpherical (h : IsSpherical ((a ::ₘ b ::ₘ R).map cycle)) :
    (endSet a + (endSet b + (R.map cycle).bind Cycle.toMultiset)).Nodup := by
  have hn := h.nodup
  rwa [Multiset.map_cons, Multiset.map_cons, Multiset.cons_bind, Multiset.cons_bind] at hn

omit [BraidedCategory B] in
theorem nodup_add_of_isSpherical (h : IsSpherical ((a ::ₘ b ::ₘ R).map cycle)) :
    (endSet a + endSet b).Nodup :=
  Multiset.nodup_of_le (add_le_add_right (Multiset.le_add_right _ _) _) (nodup_of_isSpherical h)

/-- Two parts of a spherical net can be joined. -/
theorem exists_joined_of_isSpherical (h : IsSpherical ((N + N').map cycle)) (hN : N ≠ 0)
    (hN' : N' ≠ 0) : ∃ a ∈ N, ∃ b ∈ N', ∃ x d, Joined x a b d := by
  rw [Multiset.map_add] at h
  obtain ⟨c, hc, x, hx, c', hc', hx'⟩ := h.exists_swap_mem (by simpa using hN) (by simpa using hN')
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc'
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨d, hd⟩ := exists_joined hx hx' (nodup_add_of_isSpherical (R := M + M') (by
    rw [← Multiset.map_add] at h
    rwa [Multiset.cons_add, Multiset.add_cons] at h))
  exact ⟨a, ha, b, hb, x, d, hd⟩

/-- The hubs of a spherical net can be joined to one. -/
theorem exists_reflTransGen (hθ : IsTwist θ) (hN : IsSpherical (N.map cycle)) (h : N ≠ 0) :
    ∃ F, Relation.ReflTransGen (JoinStep θ) N {Quotient.mk _ F} := by
  induction hn : N.card generalizing N with
  | zero => exact absurd (Multiset.card_eq_zero.1 hn) h
  | succ n ih =>
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ha
    by_cases hR : R = 0
    · subst hR
      induction a using Quotient.inductionOn with | h F =>
      exact ⟨F, .refl⟩
    obtain ⟨_, ha', b, hb, x, d, hd⟩ := exists_joined_of_isSpherical (N := {a}) (N' := R)
      (by rwa [Multiset.singleton_add]) (Multiset.singleton_ne_zero _) hR
    rw [Multiset.mem_singleton.1 ha'] at hd
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hb
    have hs := hd.joinStep hθ (nodup_add_of_isSpherical hN) R'
    obtain ⟨F, hF⟩ := ih (hs.isSpherical hN) (Multiset.cons_ne_zero) (by simpa using hn)
    exact ⟨F, .head hs hF⟩

/-- Joins at three hubs. -/
theorem exists_joinStep (hθ : IsTwist θ) {y : V × V} (h : Joined x a b d) (h' : Joined y a c d')
    (hN : IsSpherical ((a ::ₘ b ::ₘ c ::ₘ R).map cycle)) :
    ∃ N, JoinStep θ (d ::ₘ c ::ₘ R) N ∧ JoinStep θ (d' ::ₘ b ::ₘ R) N := by
  have hN' : IsSpherical ((a ::ₘ c ::ₘ b ::ₘ R).map cycle) := by rwa [Multiset.cons_swap c b]
  have hn := nodup_of_isSpherical hN
  rw [Multiset.map_cons, Multiset.cons_bind] at hn
  obtain ⟨e, he, he'⟩ := h.exists_joined hθ h' (Multiset.nodup_of_le
    (add_le_add_right (add_le_add_right (Multiset.le_add_right _ _) _) _) hn)
  exact ⟨e ::ₘ R, he.joinStep hθ (nodup_add_of_isSpherical
    ((h.joinStep hθ (nodup_add_of_isSpherical hN) _).isSpherical hN)) R,
    he'.joinStep hθ (nodup_add_of_isSpherical
      ((h'.joinStep hθ (nodup_add_of_isSpherical hN') _).isSpherical hN')) R⟩

/-- Two joins of a spherical net can be continued to the same net, unless they are joins of the same
two hubs. -/
theorem JoinStep.cases (hθ : IsTwist θ) {N₁ N₂ : Multiset (Quotient (turnedSetoid θ (V × V) A))}
    (h₁ : JoinStep θ N N₁) (h₂ : JoinStep θ N N₂) (hN : IsSpherical (N.map cycle)) :
    (∃ N', JoinStep θ N₁ N' ∧ JoinStep θ N₂ N') ∨ ∃ x y a b d d' R, Joined x a b d ∧
      Joined y a b d' ∧ N = a ::ₘ b ::ₘ R ∧ N₁ = d ::ₘ R ∧ N₂ = d' ::ₘ R := by
  obtain ⟨x, a, b, d, R, h, rfl, rfl⟩ := h₁.exists_joined
  obtain ⟨y, a', b', d', R', h', e, rfl⟩ := h₂.exists_joined
  have hn := nodup_add_of_isSpherical hN
  have hn' := nodup_add_of_isSpherical (e ▸ hN)
  rcases Multiset.cons_eq_cons.1 e with ⟨rfl, e₁⟩ | ⟨-, C, e₁, e₂⟩
  · rcases Multiset.cons_eq_cons.1 e₁ with ⟨rfl, rfl⟩ | ⟨-, C, rfl, rfl⟩
    · exact .inr ⟨x, y, a, b, d, d', R, h, h', rfl, rfl, rfl⟩
    · exact .inl (exists_joinStep hθ h h' hN)
  rcases Multiset.cons_eq_cons.1 e₁ with ⟨rfl, rfl⟩ | ⟨-, C, rfl, rfl⟩
  · rcases Multiset.cons_eq_cons.1 e₂ with ⟨rfl, rfl⟩ | ⟨-, C, rfl, rfl⟩
    · exact .inr ⟨x, y, b', b, d, d', R', h, h'.symm hθ hn', rfl, rfl, rfl⟩
    · exact .inl (exists_joinStep hθ (h.symm hθ hn) h' (by rwa [Multiset.cons_swap]))
  rcases Multiset.cons_eq_cons.1 e₂ with ⟨rfl, rfl⟩ | ⟨-, C', rfl, e₃⟩
  · exact .inl (exists_joinStep hθ h (h'.symm hθ hn') hN)
  rcases Multiset.cons_eq_cons.1 e₃ with ⟨rfl, rfl⟩ | ⟨-, C', rfl, rfl⟩
  · exact .inl (exists_joinStep hθ (h.symm hθ hn) (h'.symm hθ hn') (by rwa [Multiset.cons_swap]))
  · refine .inl ⟨d ::ₘ d' ::ₘ C', ?_, ?_⟩
    · rw [Multiset.cons_swap d a', Multiset.cons_swap d b', Multiset.cons_swap d d']
      exact h'.joinStep hθ hn' (d ::ₘ C')
    · rw [Multiset.cons_swap d' a, Multiset.cons_swap d' b]
      exact h.joinStep hθ hn (d' ::ₘ C')

omit [BraidedCategory B] in
/-- Two edges between the two vertices of a map on a sphere separate the others. -/
theorem swap_mem_of_isCut {y : V × V} {l l' m m' : List (V × V)}
    (h : IsSpherical {(((l ++ l') ++ (m ++ m') : List (V × V)) : Cycle (V × V))})
    (hy : IsCut y l l') (hy' : IsCut y m m') {z : V × V} (hz : z ∈ l' ++ m) : z.swap ∈ l' ++ m := by
  have hn := h.nodup
  rw [Multiset.singleton_bind] at hn
  have hd : (l ++ l').Disjoint (m ++ m') := List.disjoint_of_nodup_append hn
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · exact (hd (List.mem_append_left _ (List.mem_of_getLast? hy))
      (List.mem_append_left _ (List.mem_of_getLast? hy'))).elim
  · obtain ⟨l₀, rfl⟩ := List.getLast?_eq_some_iff.1 hy
    obtain ⟨m₀, rfl⟩ := List.head?_eq_some_iff.1 hy'
    exact IsSpherical.swap_mem_between (l := l₀) (x := y) (l₂ := m₀) (by simpa using h) hz
  · obtain ⟨l₀, rfl⟩ := List.head?_eq_some_iff.1 hy
    obtain ⟨m₀, rfl⟩ := List.getLast?_eq_some_iff.1 hy'
    have key : ∀ z ∈ l₀ ++ m₀, z.swap ∈ l₀ ++ m₀ := fun z hz =>
      IsSpherical.swap_mem_between (l := l) (x := y.swap) (l₂ := m') (by simpa using h) hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz key ⊢
    rcases hz with (rfl | hz) | hz | rfl
    · simp
    · exact (key z (.inl hz)).imp .inr .inl
    · exact (key z (.inr hz)).imp .inr .inl
    · simp
  · exact (hd (List.mem_append_right _ (List.mem_of_head? hy))
      (List.mem_append_right _ (List.mem_of_head? hy'))).elim

end Nets

section States

variable [BraidedCategory B] (k : Type*) [CommRing k] [Preadditive B] [Linear k B]
  [MonoidalPreadditive B] [MonoidalLinear k B] [RightRigidCategory B] {σ : V × V → ℤˣ}
  {m : W → V × V → V × V → Prop} {N : Multiset (Quotient (turnedSetoid θ (V × V) A))}
  {F G : Hub (V × V) A}

/-- The last two hubs can be joined at any edge between them. -/
theorem nonempty_linearEquiv_of_joined (hθ : IsRibbon θ)
    (hm : ∀ i x y, m i x y → m i y x ∧ y = x.swap ∧ σ y = -σ x) {x y : V × V}
    {a b : Quotient (turnedSetoid θ (V × V) A)} (hN : IsSpherical ((a ::ₘ b ::ₘ 0).map cycle))
    (hF : Joined x a b (Quotient.mk _ F)) (hG : Joined y a b (Quotient.mk _ G)) :
    Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) := by
  have hm' := fun i x y h => (⟨(hm i x y h).1, (hm i x y h).2.2⟩ : m i y x ∧ σ y = -σ x)
  have hn := nodup_add_of_isSpherical hN
  by_cases hxy : x = y
  · subst hxy
    exact nonempty_linearEquiv_of_isTurned hθ.1 hm' (Quotient.exact (hF.unique hG hn))
  have hN' := (hF.joinStep hθ.1 hn 0).isSpherical hN
  obtain ⟨F₁, G₁, h₁, rfl, rfl, e₁⟩ := hF
  obtain ⟨F₂, G₂, h₂, e₂, e₃, e₄⟩ := hG
  obtain ⟨hF₁, hG₁⟩ := h₁.isCut
  obtain ⟨hF₂, hG₂⟩ := h₂.isCut
  have hn : (F₁.ends ++ G₁.ends).Nodup := hn
  have e₂ := Quotient.exact e₂.symm
  have e₃ := Quotient.exact e₃.symm
  obtain ⟨h₁, h₂⟩ := hF₂.notMem hG₂ ((e₂.perm.append e₃.perm).nodup_iff.1 hn)
  obtain ⟨l, l', hl, hyl, -⟩ := e₂.exists_isCut hn.of_append_left hF₁ hF₂ hxy
    (by rwa [e₂.perm.mem_iff, e₂.perm.mem_iff])
  obtain ⟨r, r', hr, hyr, -⟩ := e₃.exists_isCut hn.of_append_right hG₁ hG₂ hxy
    (by rwa [e₃.perm.mem_iff, e₃.perm.mem_iff])
  have hs : IsSpherical {(((l ++ l') ++ (r ++ r') : List (V × V)) : Cycle (V × V))} := by
    rw [← hl.1, ← hr.1]
    rw [← e₁] at hN'
    exact hN'
  obtain ⟨f₁⟩ := nonempty_linearEquiv_of_isTurned (k := k) hθ.1 hm' (Quotient.exact e₁.symm)
  obtain ⟨f₂⟩ := nonempty_linearEquiv_of_isTurned (k := k) hθ.1 hm' (Quotient.exact e₄)
  obtain ⟨f⟩ := nonempty_linearEquiv_join (k := k) (σ := σ) (m := m) hθ hl hr hn
      fun i x y h hy => by
    obtain ⟨-, rfl, -⟩ := hm i x y h
    refine ⟨fun hx => ?_, swap_mem_of_isCut hs hyl hyr⟩
    rw [hl.1, hr.1] at hy hn
    by_contra hx'
    have hy : x.swap ∈ l' ++ r := by
      simp only [List.mem_append] at hy hx' ⊢
      tauto
    have hx'' := swap_mem_of_isCut hs hyl hyr hy
    rw [Prod.swap_swap] at hx''
    grind
  exact ⟨(f₁.trans f).trans f₂⟩

/-- The states do not depend on the edges at which the hubs of a sphere are joined. -/
theorem nonempty_linearEquiv_of_joinStep (hθ : IsRibbon θ)
    (hm : ∀ i x y, m i x y → m i y x ∧ y = x.swap ∧ σ y = -σ x)
    (hN : IsSpherical (N.map cycle)) (hF : Relation.ReflTransGen (JoinStep θ) N {Quotient.mk _ F})
    (hG : Relation.ReflTransGen (JoinStep θ) N {Quotient.mk _ G}) :
    Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) := by
  induction hn : N.card using Nat.strong_induction_on generalizing N F G with | h n ih =>
  subst hn
  have hm' := fun i x y h => (⟨(hm i x y h).1, (hm i x y h).2.2⟩ : m i y x ∧ σ y = -σ x)
  have ih {N₁ F G} (h : JoinStep θ N N₁)
      (h₁ : Relation.ReflTransGen (JoinStep θ) N₁ {Quotient.mk _ F})
      (h₂ : Relation.ReflTransGen (JoinStep θ) N₁ {Quotient.mk _ G}) :
      Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) :=
    ih _ (by rw [h.card]; exact Nat.lt_succ_self _) (h.isSpherical hN) h₁ h₂ rfl
  have key {N₁ N₂ N' F G} (h₁ : JoinStep θ N N₁) (h₂ : JoinStep θ N N₂) (s₁ : JoinStep θ N₁ N')
      (s₂ : JoinStep θ N₂ N') (hF : Relation.ReflTransGen (JoinStep θ) N₁ {Quotient.mk _ F})
      (hG : Relation.ReflTransGen (JoinStep θ) N₂ {Quotient.mk _ G}) :
      Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) := by
    obtain ⟨H, hH⟩ := exists_reflTransGen hθ.1 (s₁.isSpherical (h₁.isSpherical hN)) s₁.ne_zero
    exact ⟨(ih h₁ hF (.head s₁ hH)).some.trans (ih h₂ (.head s₂ hH) hG).some⟩
  rcases hF.cases_head with rfl | ⟨N₁, h₁, hF'⟩
  · rcases hG.cases_head with e | ⟨N₂, h₂, -⟩
    · exact nonempty_linearEquiv_of_isTurned hθ.1 hm' (Quotient.exact (Multiset.singleton_inj.1 e))
    · exact (h₂.ne_singleton rfl).elim
  rcases hG.cases_head with e | ⟨N₂, h₂, hG'⟩
  · exact (h₁.ne_singleton e).elim
  rcases h₁.cases hθ.1 h₂ hN with ⟨N', s₁, s₂⟩ | ⟨x, y, a, b, d, d', R, hd, hd', rfl, rfl, rfl⟩
  · exact key h₁ h₂ s₁ s₂ hF' hG'
  by_cases hR : R = 0
  · subst hR
    exact nonempty_linearEquiv_of_joined k hθ hm hN (eq_of_reflTransGen hF' ▸ hd)
      (eq_of_reflTransGen hG' ▸ hd')
  obtain ⟨a', ha', c, hc, z, e, he⟩ := exists_joined_of_isSpherical (N := {a, b}) (N' := R)
    (by simpa using hN) (by simp) hR
  obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hc
  have third {a' b'} (e' : a ::ₘ b ::ₘ c ::ₘ C = a' ::ₘ b' ::ₘ c ::ₘ C) (hd : Joined x a' b' d)
      (hd' : Joined y a' b' d') (he : Joined z a' c e) :
      Nonempty (states k θ σ m F ≃ₗ[k] states k θ σ m G) := by
    have hN' := e' ▸ hN
    obtain ⟨M₁, s₁, t₁⟩ := exists_joinStep hθ.1 hd he hN'
    obtain ⟨M₂, s₂, t₂⟩ := exists_joinStep hθ.1 hd' he hN'
    have h₃ : JoinStep θ (a ::ₘ b ::ₘ c ::ₘ C) (e ::ₘ b' ::ₘ C) := by
      rw [Multiset.cons_swap b' c] at e' hN'
      exact e' ▸ he.joinStep hθ.1 (nodup_add_of_isSpherical hN') (b' ::ₘ C)
    obtain ⟨H, hH⟩ := exists_reflTransGen hθ.1 (h₃.isSpherical hN) h₃.ne_zero
    exact ⟨(key h₁ h₃ s₁ t₁ hF' hH).some.trans (key h₂ h₃ s₂ t₂ hG' hH).some.symm⟩
  have hn := nodup_add_of_isSpherical hN
  rcases (by simpa using ha' : a' = a ∨ a' = b) with rfl | rfl
  · exact third rfl hd hd' he
  · exact third (Multiset.cons_swap _ _ _) (hd.symm hθ.1 hn) (hd'.symm hθ.1 hn) he

end States

end FurtherNotions.RTDefect.Hub

end
