import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Skeletons of chord diagrams

A skeleton of the proofs is given by the numbers of its circles and of its intervals. An official
skeleton also says where the end points of its arcs lie. The end points do not matter for chord
diagrams: the chord diagrams with `n` chords on the circles and intervals of an official skeleton,
words of chord names up to renaming and up to rotations of the words on the circles, are the
isomorphism classes of the official chord diagrams on it. This holds in particular for `p` vertical
lines with `q` circles and for `n` strands, which have the same components as the skeletons of the
proofs with these numbers.

## Main results

* `Published2.Links.TangleChord.diagramEquiv`: the bijection for every official skeleton, and
  `Published2.Links.TangleChord.diagramEquiv_mk`: it sends the diagram of a word to the class of the
  official diagrams that show this word along their components.
* `Published2.Links.TangleChord.linesCirclesEquiv`: every skeleton of the proofs is the official
  skeleton of lines and circles.
* `Published2.Links.TangleChord.strandsEquiv`: the strands of the proofs are the official strands.
-/

namespace Published2.Links.TangleChord

open Canon.FiniteType (Skeleton ChordWord)
open JacobiDiagram (HalfEdge)
open TangleSkeleton (ChordGenerator linesCircles)

/-! ### Lists of numbers and cyclic orders -/

/-- Two lists of distinct numbers of one length correspond under a permutation of the numbers. -/
theorem exists_perm_map_eq {l l' : List ℕ} (h : l.Nodup) (h' : l'.Nodup)
    (hl : l.length = l'.length) : ∃ φ : Equiv.Perm ℕ, l.map φ = l' := by
  have := Equiv.Perm.isMultiplyPretransitive ℕ l.length
  obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (M := Equiv.Perm ℕ)
    (⟨fun i => l[i], fun i j hij => Fin.ext ((h.getElem_inj_iff).1 hij)⟩ : Fin l.length ↪ ℕ)
    ⟨fun i => l'[i], fun i j hij => Fin.ext ((h'.getElem_inj_iff).1 hij)⟩
  refine ⟨φ, List.ext_getElem (by simpa using hl) fun i h₁ h₂ => ?_⟩
  rw [List.getElem_map]
  exact DFunLike.congr_fun hφ ⟨i, by simpa using h₁⟩

/-- The numbers `x`, `y`, `z` are in this cyclic order. -/
def Cyc (x y z : ℕ) : Prop := x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y

/-- A map that keeps the cyclic order of an increasing list makes it an increasing list, up to a
rotation. -/
theorem isRotated_map_of_cyc {l l' : List ℕ} {φ : ℕ → ℕ} (hl : l.Pairwise (· < ·))
    (hl' : l'.Pairwise (· < ·)) (hp : (l.map φ).Perm l')
    (h : ∀ s ∈ l, ∀ t ∈ l, ∀ u ∈ l, s < t → t < u → Cyc (φ s) (φ t) (φ u)) :
    l.map φ ~r l' := by
  cases l' with
  | nil => rw [hp.eq_nil]
  | cons m l' =>
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 (hp.mem_iff.2 List.mem_cons_self)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem ht₀
    have hinj : ∀ s ∈ a ++ t₀ :: b, ∀ t ∈ a ++ t₀ :: b, φ s = φ t → s = t :=
      List.inj_on_of_nodup_map (hp.nodup_iff.2 (hl'.imp Nat.ne_of_lt))
    have hmin : ∀ s ∈ a ++ t₀ :: b, s ≠ t₀ → φ t₀ < φ s := fun s hs hne => by
      have := hp.mem_iff.1 (List.mem_map_of_mem (f := φ) hs)
      rcases List.mem_cons.1 this with h | h
      · exact absurd (hinj s hs t₀ ht₀ h) hne
      · exact (List.pairwise_cons.1 hl').1 _ h
    have hr : (a ++ t₀ :: b).map φ ~r (t₀ :: b ++ a).map φ := List.isRotated_append.map φ
    suffices (t₀ :: b ++ a).map φ = φ t₀ :: l' from this ▸ hr
    refine List.Pairwise.eq_of_mem_iff ?_ hl' fun x => hr.symm.mem_iff.trans hp.mem_iff
    obtain ⟨hla, hlb, hab⟩ := List.pairwise_append.1 hl
    rw [List.pairwise_cons] at hlb
    simp only [List.mem_cons, forall_eq_or_imp] at hab
    have ha : ∀ {s}, s ∈ a → s ∈ a ++ t₀ :: b := fun hs => List.mem_append_left _ hs
    have hb : ∀ {s}, s ∈ b → s ∈ a ++ t₀ :: b := fun hs =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hs)
    rw [List.pairwise_map, List.cons_append, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun s hs => ?_, hlb.2.imp_of_mem fun {s t} hs ht hst => ?_,
      hla.imp_of_mem fun {s t} hs ht hst => ?_, fun s hs t ht => ?_⟩
    · rcases List.mem_append.1 hs with hs | hs
      · exact hmin s (hb hs) (hlb.1 s hs).ne'
      · exact hmin s (ha hs) (hab s hs).1.ne
    · have h1 := h t₀ ht₀ s (hb hs) t (hb ht) (hlb.1 s hs) hst
      have h2 := hmin s (hb hs) (hlb.1 s hs).ne'
      have h3 := hmin t (hb ht) (hlb.1 t ht).ne'
      unfold Cyc at h1; omega
    · have h1 := h s (ha hs) t (ha ht) t₀ ht₀ hst (hab t ht).1
      have h2 := hmin s (ha hs) (hab s hs).1.ne
      have h3 := hmin t (ha ht) (hab t ht).1.ne
      unfold Cyc at h1; omega
    · have h1 := h t (ha ht) t₀ ht₀ s (hb hs) (hab t ht).1 (hlb.1 s hs)
      have h2 := hmin s (hb hs) (hlb.1 s hs).ne'
      have h3 := hmin t (ha ht) (hab t ht).1.ne
      unfold Cyc at h1; omega

/-- A map that makes an increasing list an increasing list keeps the order. -/
theorem lt_of_pairwise_map {l : List ℕ} {φ : ℕ → ℕ} (hl : l.Pairwise (· < ·))
    (hl' : (l.map φ).Pairwise (· < ·)) : ∀ s ∈ l, ∀ t ∈ l, s < t → φ s < φ t := by
  intro s hs t ht
  have h₁ : l.Pairwise fun s t => s < t → φ s < φ t := by
    refine (List.pairwise_map.1 hl').imp ?_
    exact fun h _ => h
  exact h₁.forall_of_forall_of_flip (fun _ _ h => absurd h (lt_irrefl _))
    (hl.imp fun h h' => absurd h h'.not_gt) hs ht

/-- A map that makes an increasing list an increasing list, up to a rotation, keeps the cyclic
order. -/
theorem cyc_of_isRotated_map {l l' : List ℕ} {φ : ℕ → ℕ} (hl : l.Pairwise (· < ·))
    (hl' : l'.Pairwise (· < ·)) (h : l.map φ ~r l') :
    ∀ s ∈ l, ∀ t ∈ l, ∀ u ∈ l, s < t → t < u → Cyc (φ s) (φ t) (φ u) := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.1 h
  rw [List.length_map] at hk
  rw [← List.map_rotate, List.rotate_eq_drop_append_take hk] at hl'
  rw [← List.take_append_drop k l] at hl ⊢
  generalize l.take k = a at hl hl' ⊢
  generalize l.drop k = b at hl hl' ⊢
  rw [List.map_append, List.pairwise_append] at hl'
  rw [List.pairwise_append] at hl
  obtain ⟨ha, hb, hab⟩ := hl
  obtain ⟨hb', ha', hba⟩ := hl'
  have hba' : ∀ s ∈ b, ∀ t ∈ a, φ s < φ t := fun s hs t ht =>
    hba _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem ht)
  have ka := lt_of_pairwise_map ha ha'
  have kb := lt_of_pairwise_map hb hb'
  intro s hs t ht u hu hst htu
  rw [List.mem_append] at hs ht hu
  unfold Cyc
  rcases hu with hu | hu
  · have ht' : t ∈ a := ht.resolve_right fun h => (hab _ hu _ h).not_gt htu
    have hs' : s ∈ a := hs.resolve_right fun h => (hab _ hu _ h).not_gt (hst.trans htu)
    exact .inl ⟨ka s hs' t ht' hst, ka t ht' u hu htu⟩
  rcases ht with ht | ht
  · have hs' : s ∈ a := hs.resolve_right fun h => (hab _ ht _ h).not_gt hst
    exact .inr (.inr ⟨hba' u hu s hs', ka s hs' t ht hst⟩)
  rcases hs with hs | hs
  · exact .inr (.inl ⟨kb t ht u hu htu, hba' u hu s hs⟩)
  · exact .inl ⟨kb s hs t ht hst, kb t ht u hu htu⟩

/-! ### Labels of the chords -/

section Labels

variable {T : TangleSkeleton} {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ}

/-- The skeleton of the proofs with the circles and the arcs of an official skeleton. The places of
the end points of the arcs are forgotten. -/
abbrev bare (T : TangleSkeleton) : Skeleton := ⟨T.circles, T.arcs⟩

/-- The feet at different places of a component differ. -/
theorem foot_injective (c : (bare T).Component) :
    Function.Injective (HalfEdge.foot c : ℕ → HalfEdge T Empty) :=
  fun _ _ h => (HalfEdge.foot.inj h).2

/-- The places on the component `c` where the diagram has a foot. -/
noncomputable def places (D : JacobiDiagram T Empty) (c : (bare T).Component) : Finset ℕ :=
  D.ends.preimage (.foot c) (foot_injective c).injOn

/-- The places on the component `c` where the diagram has a foot, in increasing order. -/
noncomputable def line (D : JacobiDiagram T Empty) (c : (bare T).Component) : List ℕ :=
  (places D c).sort

theorem mem_line {D : JacobiDiagram T Empty} {c : (bare T).Component} {t : ℕ} :
    t ∈ line D c ↔ .foot c t ∈ D.ends := by
  rw [line, Finset.mem_sort, places, Finset.mem_preimage]

theorem pairwise_line (D : JacobiDiagram T Empty) (c : (bare T).Component) :
    (line D c).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The labels `ℓ` of the half-edges of the chord diagram `D`, the same at both ends of a chord,
spell the word `w` along the components. -/
structure IsLabelling (w : ChordWord (bare T) α) (D : JacobiDiagram T Empty)
    (ℓ : HalfEdge T Empty → Option α) : Prop where
  isChordDiagram : D.IsChordDiagram
  word_eq : ∀ c, (w.word c).map some = (line D c).map fun t => ℓ (.foot c t)
  label_pair : ∀ e ∈ D.ends, ℓ (D.pair e) = ℓ e

/-- The feet at given places of the components. -/
def feet (F : (bare T).Component → Finset ℕ) : Finset (HalfEdge T Empty) :=
  (Finset.univ.sigma F).map ⟨fun x => .foot x.1 x.2, fun _ _ h =>
    Sigma.ext (HalfEdge.foot.inj h).1 (heq_of_eq (HalfEdge.foot.inj h).2)⟩

theorem foot_mem_feet {F : (bare T).Component → Finset ℕ} {c : (bare T).Component} {t : ℕ} :
    .foot c t ∈ feet F ↔ t ∈ F c := by
  constructor
  · intro h
    obtain ⟨⟨c', t'⟩, h', he⟩ := Finset.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj he
    exact (Finset.mem_sigma.1 h').2
  · exact fun h => Finset.mem_map.2 ⟨⟨c, t⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The half-edges of a chord diagram are its feet. -/
theorem feet_places {D : JacobiDiagram T Empty} (hD : D.IsChordDiagram) :
    feet (places D) = D.ends := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨c, t⟩, h, rfl⟩ := Finset.mem_map.1 he
    exact mem_line.1 ((Finset.mem_sort _).2 (Finset.mem_sigma.1 h).2)
  · intro he
    obtain ⟨c, t, rfl⟩ := hD e he
    exact foot_mem_feet.2 ((Finset.mem_sort _).1 (mem_line.2 he))

/-- Counting a label along all components counts the feet with this label. -/
theorem sum_countP (F : (bare T).Component → Finset ℕ) (ℓ : HalfEdge T Empty → α) (a : α) :
    ∑ c, ((F c).sort.map fun t => ℓ (.foot c t)).countP (· = a) =
      ((feet F).filter (ℓ · = a)).card := by
  have h : ∀ c, ((F c).sort.map fun t => ℓ (.foot c t)).countP (· = a) =
      ((F c).filter fun t => ℓ (.foot c t) = a).card := fun c => by
    rw [← Multiset.coe_countP, ← Multiset.map_coe, Finset.sort_eq, Multiset.countP_map]
    rfl
  rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.card_sigma, feet, Finset.filter_map,
    Finset.card_map]
  congr 1
  ext ⟨c, t⟩
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Function.comp]
  rfl

theorem pair_mem {D : JacobiDiagram T Empty} {e : HalfEdge T Empty} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra h
  exact (D.pair_eq_self e).1 ((D.pair_pair e).symm.trans ((D.pair_eq_self _).2 h)).symm he

/-- Counting a letter of a word counts the places with this label. -/
theorem count_eq_countP_map_some (u : List α) (a : α) :
    u.count a = (u.map some).countP (· = some a) := by
  rw [List.countP_map]
  exact List.countP_congr fun x _ => by simp

namespace IsLabelling

variable {w : ChordWord (bare T) α} {D : JacobiDiagram T Empty} {ℓ : HalfEdge T Empty → Option α}

/-- Every chord end has a label. -/
theorem exists_eq_some (h : IsLabelling w D ℓ) {e : HalfEdge T Empty} (he : e ∈ D.ends) :
    ∃ a, ℓ e = some a := by
  obtain ⟨c, t, rfl⟩ := h.isChordDiagram e he
  have := List.mem_map_of_mem (f := fun t => ℓ (.foot c t)) (mem_line.2 he)
  rw [← h.word_eq, List.mem_map] at this
  obtain ⟨a, -, ha⟩ := this
  exact ⟨a, ha.symm⟩

/-- Every label is on two chord ends. -/
theorem card_filter_eq_two (h : IsLabelling w D ℓ) (a : α) :
    (D.ends.filter (ℓ · = some a)).card = 2 := by
  rw [← feet_places h.isChordDiagram, ← sum_countP, ← w.count_eq_two a]
  exact Finset.sum_congr rfl fun c _ => by
    rw [count_eq_countP_map_some, h.word_eq, line]

/-- The two ends with the same label are the ends of a chord. -/
theorem eq_or_eq_pair (h : IsLabelling w D ℓ) {e e' : HalfEdge T Empty} (he : e ∈ D.ends)
    (he' : e' ∈ D.ends) (hℓ : ℓ e = ℓ e') : e' = e ∨ e' = D.pair e := by
  obtain ⟨a, ha⟩ := h.exists_eq_some he
  have hne : e ≠ D.pair e := fun h => (D.pair_eq_self e).1 h.symm he
  have hsub : {e, D.pair e} ⊆ D.ends.filter (ℓ · = some a) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨he, ha⟩
    · exact Finset.mem_filter.2 ⟨pair_mem he, (h.label_pair e he).trans ha⟩
  have hEq := Finset.eq_of_subset_of_card_le hsub
    (by rw [h.card_filter_eq_two a, Finset.card_pair hne])
  have : e' ∈ ({e, D.pair e} : Finset _) := hEq ▸ Finset.mem_filter.2 ⟨he', hℓ ▸ ha⟩
  rwa [Finset.mem_insert, Finset.mem_singleton] at this

end IsLabelling

/-- The permutation of the half-edges that moves the feet along the components. -/
def footPerm (φ : (bare T).Component → Equiv.Perm ℕ) : Equiv.Perm (HalfEdge T Empty) where
  toFun
    | .inner v k => .inner v k
    | .leg y n => .leg y n
    | .foot j t => .foot j (φ j t)
  invFun
    | .inner v k => .inner v k
    | .leg y n => .leg y n
    | .foot j t => .foot j ((φ j).symm t)
  left_inv e := by cases e <;> simp
  right_inv e := by cases e <;> simp

omit [DecidableEq α] in
/-- Two lists in the same order along a component are equal up to a rotation, which is trivial on an
interval. -/
theorem exists_rotate_eq {X : Skeleton} {c : X.Component} {u v : List α} (h : X.SameOrder c u v) :
    ∃ k, u.rotate k = v ∧ (c.isRight → k = 0) := by
  cases c with
  | inl c => exact ⟨h.choose, h.choose_spec, fun h => by simp at h⟩
  | inr c => exact ⟨0, (List.rotate_zero _).trans h, fun _ => rfl⟩

variable {w : ChordWord (bare T) α} {w' : ChordWord (bare T) β} {D D' : JacobiDiagram T Empty}
  {ℓ : HalfEdge T Empty → Option α} {ℓ' : HalfEdge T Empty → Option β}

/-- Chord diagrams that show equivalent words are isomorphic. -/
theorem isIso_of_equivalent (h : IsLabelling w D ℓ) (h' : IsLabelling w' D' ℓ')
    (hw : w.Equivalent w') : D.IsIso D' := by
  obtain ⟨ε, hε⟩ := hw
  have key : ∀ c, ∃ φ : Equiv.Perm ℕ, (∃ k, ((line D c).map φ).rotate k = line D' c ∧
      (c.isRight → k = 0)) ∧ ∀ t ∈ line D c, ℓ' (.foot c (φ t)) = (ℓ (.foot c t)).map ε := by
    intro c
    obtain ⟨k, hk, hk'⟩ := exists_rotate_eq (hε c)
    have e : ((line D c).rotate k).map (fun t => (ℓ (.foot c t)).map ε) =
        (line D' c).map fun t => ℓ' (.foot c t) := by
      rw [← h'.word_eq, ← hk, List.map_rotate, List.map_rotate, List.map_map]
      have := congrArg (List.map (Option.map ε)) (h.word_eq c)
      rw [List.map_map, List.map_map] at this
      exact congrArg (List.rotate · k) this.symm
    obtain ⟨φ, hφ⟩ := exists_perm_map_eq (List.nodup_rotate.2 (pairwise_line D c).nodup)
      (pairwise_line D' c).nodup (by simpa using congrArg List.length e)
    refine ⟨φ, ⟨k, by rw [← List.map_rotate, hφ], hk'⟩, fun t ht => ?_⟩
    rw [← hφ, List.map_map] at e
    exact (List.map_inj_left.1 e t (List.mem_rotate.2 ht)).symm
  choose φ hφ hℓ using key
  have hmem : ∀ c t, .foot c (φ c t) ∈ D'.ends ↔ .foot c t ∈ D.ends := fun c t => by
    obtain ⟨k, hk, -⟩ := hφ c
    rw [← mem_line, ← mem_line, ← hk, List.mem_rotate, List.mem_map_of_injective (φ c).injective]
  refine ⟨footPerm φ, fun e => ?_, fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩,
    fun y => y.elim, fun j => φ j, fun _ _ => rfl, fun a s t hs ht hst => ?_,
    fun j s t u hs ht hu hst htu => ?_⟩
  · by_cases he : e ∈ D.ends
    · obtain ⟨c, t, rfl⟩ := h.isChordDiagram e he
      obtain ⟨c', t', ht'⟩ := h.isChordDiagram _ (pair_mem he)
      have hp := pair_mem he
      have hℓ' := h.label_pair _ he
      have hne : HalfEdge.foot c' t' ≠ .foot c t := ht' ▸ fun h => (D.pair_eq_self _).1 h he
      rw [ht'] at hp hℓ' ⊢
      have h1 : ℓ' (footPerm φ (.foot c t)) = ℓ' (footPerm φ (.foot c' t')) :=
        (hℓ c t (mem_line.2 he)).trans
          ((congrArg (Option.map ε) hℓ'.symm).trans (hℓ c' t' (mem_line.2 hp)).symm)
      exact ((h'.eq_or_eq_pair ((hmem c t).2 he) ((hmem c' t').2 hp) h1).resolve_left
        ((footPerm φ).injective.ne hne)).symm
    · rw [(D.pair_eq_self e).2 he, D'.pair_eq_self]
      intro he'
      rcases e with ⟨v, k⟩ | ⟨y, -⟩ | ⟨c, t⟩
      · obtain ⟨_, _, h⟩ := h'.isChordDiagram _ he'
        cases h
      · exact y.elim
      · exact he ((hmem c t).1 he')
  · obtain ⟨k, hk, hk'⟩ := hφ (.inr a)
    rw [hk' rfl, List.rotate_zero] at hk
    exact lt_of_pairwise_map (pairwise_line D _) (hk ▸ pairwise_line D' _) s (mem_line.2 hs) t
      (mem_line.2 ht) hst
  · obtain ⟨k, hk, -⟩ := hφ j
    exact cyc_of_isRotated_map (pairwise_line D j) (pairwise_line D' j) ⟨k, hk⟩ s (mem_line.2 hs) t
      (mem_line.2 ht) u (mem_line.2 hu) hst htu

/-- Isomorphic chord diagrams show equivalent words. -/
theorem equivalent_of_isIso (h : IsLabelling w D ℓ) (h' : IsLabelling w' D' ℓ')
    (hD : D.IsIso D') : w.Equivalent w' := by
  obtain ⟨σ, hσ, -, -, φ, hf, harc, hcyc⟩ := hD
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, hσ, σ.apply_eq_iff_eq]
  -- the renaming of the chords
  have hex : ∀ a, ∃ e b, e ∈ D.ends ∧ ℓ e = some a ∧ ℓ' (σ e) = some b := fun a => by
    obtain ⟨e, he⟩ := Finset.card_pos.1 ((h.card_filter_eq_two a).symm ▸ two_pos)
    obtain ⟨he, ha⟩ := Finset.mem_filter.1 he
    obtain ⟨b, hb⟩ := h'.exists_eq_some ((hmem e).2 he)
    exact ⟨e, b, he, ha, hb⟩
  choose r ε hr hrℓ hε using hex
  have key : ∀ e ∈ D.ends, ℓ' (σ e) = (ℓ e).map ε := fun e he => by
    obtain ⟨a, ha⟩ := h.exists_eq_some he
    rw [ha, Option.map_some, ← hε a]
    rcases h.eq_or_eq_pair (hr a) he ((hrℓ a).trans ha.symm) with rfl | rfl
    · rfl
    · rw [← hσ, h'.label_pair _ ((hmem _).2 (hr a))]
  have hbij : Function.Bijective ε := by
    refine ⟨fun a a' haa => ?_, fun b => ?_⟩
    · have := h'.eq_or_eq_pair ((hmem _).2 (hr a)) ((hmem _).2 (hr a'))
        ((hε a).trans (haa ▸ (hε a').symm))
      rw [hσ, σ.apply_eq_iff_eq, σ.apply_eq_iff_eq] at this
      refine Option.some_injective _ ((hrℓ a).symm.trans (Eq.trans ?_ (hrℓ a')))
      rcases this with h1 | h1
      · rw [h1]
      · rw [h1, h.label_pair _ (hr a)]
    · obtain ⟨e', he'⟩ := Finset.card_pos.1 ((h'.card_filter_eq_two b).symm ▸ two_pos)
      obtain ⟨he', hb⟩ := Finset.mem_filter.1 he'
      obtain ⟨e, rfl⟩ := σ.surjective e'
      obtain ⟨a, ha⟩ := h.exists_eq_some ((hmem e).1 he')
      refine ⟨a, Option.some_injective _ ?_⟩
      rw [← hb, key e ((hmem e).1 he'), ha, Option.map_some]
  refine ⟨Equiv.ofBijective ε hbij, fun c => ?_⟩
  have e1 : ((w.word c).map ε).map some =
      ((line D c).map (φ c)).map fun t => ℓ' (.foot c t) := by
    have := congrArg (List.map (Option.map ε)) (h.word_eq c)
    rw [List.map_map, List.map_map] at this
    rw [List.map_map, List.map_map]
    refine Eq.trans this (List.map_congr_left fun t ht => ?_)
    exact (key _ (mem_line.1 ht)).symm.trans (congrArg ℓ' (hf c t))
  have hinj : Function.Injective (φ c) := fun t t' ht => foot_injective c <| σ.injective <| by
    rw [hf, hf, ht]
  have hp : ((line D c).map (φ c)).Perm (line D' c) := by
    refine (List.perm_ext_iff_of_nodup ((pairwise_line D c).nodup.map hinj)
      (pairwise_line D' c).nodup).2 fun x => ?_
    rw [List.mem_map, mem_line]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← hf]
      exact (hmem _).2 (mem_line.1 ht)
    · intro hx
      obtain ⟨e, he⟩ := σ.surjective (.foot c x)
      have hm := (hmem e).1 (he ▸ hx)
      obtain ⟨j, t, rfl⟩ := h.isChordDiagram e hm
      rw [hf] at he
      obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj he
      exact ⟨t, mem_line.2 hm, rfl⟩
  cases c with
  | inl c =>
    have hr := (isRotated_map_of_cyc (pairwise_line D _) (pairwise_line D' _) hp
      fun s hs t ht u hu => hcyc _ s t u (mem_line.1 hs) (mem_line.1 ht) (mem_line.1 hu)).map
        fun t => ℓ' (.foot (.inl c) t)
    rw [← e1, ← h'.word_eq] at hr
    obtain ⟨k, hk⟩ := hr
    rw [← List.map_rotate] at hk
    exact ⟨k, List.map_injective_iff.2 (Option.some_injective β) hk⟩
  | inr c =>
    have hs : ((line D (.inr c)).map (φ (.inr c))).Pairwise (· < ·) :=
      List.pairwise_map.2 ((pairwise_line D _).imp_of_mem fun {s t} hs ht hst =>
        harc c s t (mem_line.1 hs) (mem_line.1 ht) hst)
    have := hs.eq_of_mem_iff (pairwise_line D' _) fun x => hp.mem_iff
    rw [this, ← h'.word_eq] at e1
    exact List.map_injective_iff.2 (Option.some_injective β) e1

omit [DecidableEq α] [DecidableEq β] in
/-- A list of labels in which no label is missing. -/
theorem exists_map_some {γ : Type*} {g : γ → Option α} {l : List γ}
    (h : ∀ x ∈ l, ∃ a, g x = some a) : ∃ u : List α, u.map some = l.map g := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨a, ha⟩ := h x List.mem_cons_self
    obtain ⟨u, hu⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: u, by rw [List.map_cons, List.map_cons, ha, hu]⟩

/-- The number of chords of a chord diagram is its degree. -/
theorem card_ends {D : JacobiDiagram T Empty} (hD : D.IsChordDiagram) :
    D.degree = D.ends.card / 2 := by
  have h : ∀ e ∈ D.ends, e.isInner = false := fun e he => by
    obtain ⟨j, t, rfl⟩ := hD e he
    rfl
  rw [JacobiDiagram.degree, Finset.filter_false_of_mem fun e he => by simp [h e he],
    Finset.filter_true_of_mem fun e he => by simp [h e he], Finset.card_empty, Nat.zero_div,
    zero_add]

/-- Every chord diagram with `n` chords shows a word. -/
theorem exists_isLabelling_word (D : T.ChordGenerator n) :
    ∃ (w : ChordWord (bare T) (Fin n)) (ℓ : _), IsLabelling w D.1 ℓ := by
  obtain ⟨D, hD, hn⟩ := D
  let f : HalfEdge T Empty → Sym2 (HalfEdge T Empty) := fun e => s(e, D.pair e)
  have hf : ∀ {e e'}, f e' = f e ↔ e' = e ∨ e' = D.pair e := fun {e e'} => by
    constructor
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
    · rintro (rfl | rfl)
      · rfl
      · rw [Sym2.eq_iff, D.pair_pair]
        exact .inr ⟨rfl, rfl⟩
  have hfib : ∀ e ∈ D.ends, D.ends.filter (fun x => f x = f e) = {e, D.pair e} := fun e he => by
    ext x
    rw [Finset.mem_filter, hf, Finset.mem_insert, Finset.mem_singleton, and_iff_right_iff_imp]
    rintro (rfl | rfl)
    · exact he
    · exact pair_mem he
  have hcard : D.ends.card = 2 * (D.ends.image f).card := by
    rw [Finset.card_eq_sum_card_image f, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
    rw [hfib e he, Finset.card_pair fun h => (D.pair_eq_self e).1 h.symm he]
  have hm : (D.ends.image f).card = n := by
    rw [← hn, card_ends hD, hcard, Nat.mul_div_cancel_left _ two_pos]
  let ε := Finset.equivFinOfCardEq hm
  let g : Sym2 (HalfEdge T Empty) → Option (Fin n) := fun b =>
    if h : b ∈ D.ends.image f then some (ε ⟨b, h⟩) else none
  have hg : ∀ e (he : e ∈ D.ends), g (f e) = some (ε ⟨f e, Finset.mem_image_of_mem f he⟩) :=
    fun e he => dif_pos _
  have hword : ∀ c, ∃ u : List (Fin n), u.map some = (line D c).map fun t => g (f (.foot c t)) :=
    fun c => exists_map_some fun t ht => ⟨_, hg _ (mem_line.1 ht)⟩
  choose u hu using hword
  refine ⟨⟨u, fun a => ?_⟩, fun e => g (f e), hD, hu, fun e he => congrArg g (hf.2 (.inr rfl))⟩
  simp_rw [count_eq_countP_map_some, hu]
  refine (sum_countP (places D) (fun e => g (f e)) _).trans ?_
  rw [feet_places hD]
  obtain ⟨⟨b, hb⟩, rfl⟩ := ε.surjective a
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
  rw [← Finset.card_pair fun h => (D.pair_eq_self e).1 h.symm he, ← hfib e he]
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  rw [hg x hx, Option.some_inj, ε.apply_eq_iff_eq, Subtype.mk.injEq]

/-- A finite set in which every label occurs twice has an involution that exchanges the elements
with the same label. -/
theorem exists_pairing {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {E : Finset γ} {ℓ : γ → δ}
    (h : ∀ x ∈ E, (E.filter (ℓ · = ℓ x)).card = 2) :
    ∃ p : γ → γ, (∀ x, p (p x) = x) ∧ (∀ x, p x = x ↔ x ∉ E) ∧ ∀ x ∈ E, ℓ (p x) = ℓ x := by
  have hex : ∀ x : E, ∃ y, (E.filter (ℓ · = ℓ x)).erase x.1 = {y} := fun x =>
    Finset.card_eq_one.1 <| by
      have hx : x.1 ∈ E.filter (ℓ · = ℓ x) := Finset.mem_filter.2 ⟨x.2, rfl⟩
      rw [Finset.card_erase_of_mem hx, h x.1 x.2]
  choose q hq using hex
  have hq' : ∀ x : E, ∀ y, y = q x ↔ y ≠ x ∧ y ∈ E ∧ ℓ y = ℓ x := fun x y => by
    rw [← Finset.mem_singleton, ← hq, Finset.mem_erase, Finset.mem_filter]
  have hp : ∀ x (hx : x ∈ E), ∃ hq : q ⟨x, hx⟩ ∈ E, q ⟨q ⟨x, hx⟩, hq⟩ = x := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (hq' ⟨x, hx⟩ _).1 rfl
    exact ⟨h2, ((hq' ⟨_, h2⟩ x).2 ⟨h1.symm, hx, h3.symm⟩).symm⟩
  refine ⟨fun x => if hx : x ∈ E then q ⟨x, hx⟩ else x, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ E
    · obtain ⟨h1, h2⟩ := hp x hx
      simp only [dif_pos hx, dif_pos h1, h2]
    · simp only [dif_neg hx]
  · by_cases hx : x ∈ E
    · simp only [dif_pos hx]
      exact iff_of_false ((hq' ⟨x, hx⟩ _).1 rfl).1 (not_not_intro hx)
    · exact iff_of_true (dif_neg hx) hx
  · simp only [dif_pos hx]
    exact ((hq' ⟨x, hx⟩ _).1 rfl).2.2

/-- Every word is shown by a chord diagram with `n` chords. -/
theorem exists_isLabelling_diagram (w : ChordWord (bare T) (Fin n)) :
    ∃ (D : T.ChordGenerator n) (ℓ : _), IsLabelling w D.1 ℓ := by
  let F : (bare T).Component → Finset ℕ := fun c => Finset.range (w.word c).length
  let ℓ : HalfEdge T Empty → Option (Fin n) := fun e => match e with
    | .foot c t => (w.word c)[t]?
    | _ => none
  have hw : ∀ c, (w.word c).map some = (F c).sort.map fun t => ℓ (.foot c t) := fun c => by
    rw [Finset.sort_range]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    exact (List.getElem?_eq_getElem _).symm
  have hcard : ∀ a, ((feet F).filter (ℓ · = some a)).card = 2 := fun a => by
    rw [← sum_countP, ← w.count_eq_two a]
    exact Finset.sum_congr rfl fun c _ => by rw [count_eq_countP_map_some, hw]
  have hfeet : ∀ e ∈ feet F, ∃ c t, e = .foot c t ∧ ∃ a, ℓ e = some a := fun e he => by
    obtain ⟨⟨c, t⟩, h, rfl⟩ := Finset.mem_map.1 he
    exact ⟨c, t, rfl, _, List.getElem?_eq_getElem (Finset.mem_range.1 (Finset.mem_sigma.1 h).2)⟩
  obtain ⟨p, h1, h2, h3⟩ := exists_pairing (E := feet F) (ℓ := ℓ) fun e he => by
    obtain ⟨_, _, _, a, ha⟩ := hfeet e he
    rw [ha, hcard]
  let D : JacobiDiagram T Empty :=
    { ends := feet F
      pair := p
      pair_pair := h1
      pair_eq_self := h2
      inner_mem := fun v k k' h => by
        obtain ⟨_, _, h, -⟩ := hfeet _ h
        cases h }
  have hD : D.IsChordDiagram := fun e he => by
    obtain ⟨c, t, h, -⟩ := hfeet e he
    exact ⟨c, t, h⟩
  have hpl : ∀ c, places D c = F c := fun c => by
    ext t
    rw [places, Finset.mem_preimage]
    exact foot_mem_feet
  refine ⟨⟨D, hD, ?_⟩, ℓ, hD, fun c => by rw [line, hpl, hw], h3⟩
  have hn : (feet F).card = 2 * n := by
    have hm : Set.MapsTo ℓ (feet F)
        ((Finset.univ : Finset (Fin n)).map Function.Embedding.some : Finset (Option (Fin n))) :=
      fun e he => by
        obtain ⟨_, _, _, a, ha⟩ := hfeet e he
        exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha.symm⟩
    rw [Finset.card_eq_sum_card_fiberwise hm, Finset.sum_map]
    simp only [Function.Embedding.some_apply, hcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [card_ends hD]
  exact (congrArg (· / 2) hn).trans (Nat.mul_div_cancel_left n two_pos)

variable (T n)

/-- Isomorphism of the official chord diagrams with `n` chords. -/
def isoSetoid : Setoid (T.ChordGenerator n) :=
  (JacobiDiagram.isoSetoid T Empty).comap Subtype.val

/-- **The chord diagrams with `n` chords on the circles and arcs of an official skeleton are the
isomorphism classes of the official chord diagrams on it.** -/
noncomputable def diagramEquiv :
    Canon.FiniteType.ChordDiagram (bare T) n ≃ Quotient (isoSetoid T n) where
  toFun := Quotient.lift (fun w => ⟦(exists_isLabelling_diagram w).choose⟧) fun w w' h =>
    Quotient.sound (isIso_of_equivalent (exists_isLabelling_diagram w).choose_spec.choose_spec
      (exists_isLabelling_diagram w').choose_spec.choose_spec h)
  invFun := Quotient.lift (fun D => .mk (exists_isLabelling_word D).choose) fun D D' h =>
    Quotient.sound (equivalent_of_isIso (exists_isLabelling_word D).choose_spec.choose_spec
      (exists_isLabelling_word D').choose_spec.choose_spec h)
  left_inv := by
    rintro ⟨w⟩
    exact Quotient.sound (equivalent_of_isIso (exists_isLabelling_word _).choose_spec.choose_spec
      (exists_isLabelling_diagram w).choose_spec.choose_spec
      (JacobiDiagram.isIso_equivalence.refl _))
  right_inv := by
    rintro ⟨D⟩
    exact Quotient.sound (isIso_of_equivalent (exists_isLabelling_diagram _).choose_spec.choose_spec
      (exists_isLabelling_word D).choose_spec.choose_spec (ChordWord.Equivalent.refl _))

variable {T n}

/-- The diagram drawn by a word corresponds to the official diagrams that show this word. -/
theorem diagramEquiv_mk {w : ChordWord (bare T) (Fin n)} {D : T.ChordGenerator n}
    {ℓ : HalfEdge T Empty → Option (Fin n)} (h : IsLabelling w D.1 ℓ) :
    diagramEquiv T n (.mk w) = Quotient.mk _ D :=
  Quotient.sound (isIso_of_equivalent (exists_isLabelling_diagram w).choose_spec.choose_spec h
    (ChordWord.Equivalent.refl w))

/-- **A skeleton of the proofs with `q` circles and `p` intervals is the official skeleton of `p`
lines and `q` circles**: it has the same chord diagrams. -/
noncomputable def linesCirclesEquiv (X : Skeleton) (n : ℕ) : Canon.FiniteType.ChordDiagram X n ≃
    Quotient (isoSetoid (linesCircles X.numIntervals X.numCircles) n) :=
  diagramEquiv (linesCircles X.numIntervals X.numCircles) n

/-- **The `m` strands of the proofs are the official strands**: they have the same chord
diagrams. -/
noncomputable def strandsEquiv (m n : ℕ) : Canon.FiniteType.ChordDiagram (.strands m) n ≃
    Quotient (isoSetoid (TangleSkeleton.strands m) n) :=
  diagramEquiv (TangleSkeleton.strands m) n

end Labels

end Published2.Links.TangleChord
