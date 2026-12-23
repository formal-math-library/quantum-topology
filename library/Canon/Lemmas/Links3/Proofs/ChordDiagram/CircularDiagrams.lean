import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Topology.Knot.FiniteType.ChordDiagram.Isolated

/-!
# Chord words on a circle and pairings of its endpoints

A chord diagram on a circle is given in the proofs by a chord word, the names of the chords in the
order of their ends, up to renaming and rotation. Officially it is a pairing of the endpoints
`0, …, 2 n - 1`, up to moving the base point. A word reads a pairing when two of its letters are
equal exactly at the two ends of a chord.

## Main definitions

* `Published3.Links.CircleChords.NamesChords`: a function names the chords of a pairing.
* `Published3.Links.CircleChords.Reads`: a chord word reads a pairing.
* `Published3.Links.CircleChords.circularEquiv`: the diagrams on a circle correspond.

## Main results

* `Published3.Links.CircleChords.circularEquiv_mk`: a word is sent to the pairing that it reads.
* `Published3.Links.CircleChords.isIsolated_iff`: the isolated chords agree.
-/

namespace Published3.Links.CircleChords

open Canon.FiniteType CircularChordDiagram

variable {α β : Type*} {n : ℕ}

/-! ### Moving the base point -/

/-- The partner of the next endpoint, seen from a base point moved back, is the next one after the
partner. -/
theorem rotate_toPerm_finRotate (σ : Pairing n) (i : Fin (2 * n)) :
    σ.rotate.toPerm (finRotate _ i) = finRotate _ (σ.toPerm i) :=
  congrArg (fun j => finRotate _ (σ.toPerm j)) (Equiv.symm_apply_apply ..)

/-- Every pairing is seen from a base point moved back past one endpoint. -/
theorem rotate_surjective : Function.Surjective (Pairing.rotate (n := n)) := by
  refine Finite.injective_iff_surjective.1 fun σ τ h => Subtype.ext (Equiv.ext fun i => ?_)
  have := congrArg (fun ρ : Pairing n => ρ.toPerm (finRotate _ i)) h
  simp only [rotate_toPerm_finRotate, EmbeddingLike.apply_eq_iff_eq] at this
  exact this

/-- Reading a function from the next place on rotates the list of its values. -/
theorem ofFn_comp_finRotate (N : ℕ) (f : Fin N → α) :
    List.ofFn (f ∘ finRotate N) = (List.ofFn f).rotate 1 := by
  cases N with
  | zero => simp
  | succ m =>
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
    congr 1
    ext
    simp [finRotate_apply, Fin.val_add]

/-! ### Names of the chords of a pairing -/

/-- The function `f` names the chords of the pairing `σ`: two endpoints have the same name exactly
when they are the two ends of one chord, or equal. -/
def NamesChords (f : Fin (2 * n) → α) (σ : Pairing n) : Prop :=
  ∀ i j, f i = f j ↔ j = i ∨ j = σ.toPerm i

/-- How often a list of values has the entry `a`. -/
theorem count_ofFn [DecidableEq α] {N : ℕ} (f : Fin N → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun j => f j = a).card := by
  simpa using (Fin.card_filter_univ_eq_vector_get_eq_count a (List.Vector.ofFn f)).symm

namespace NamesChords

variable {f : Fin (2 * n) → α} {g : Fin (2 * n) → β} {σ τ : Pairing n}

/-- A function names the chords of one pairing at most. -/
theorem eq (h : NamesChords f σ) (h' : NamesChords f τ) : σ = τ :=
  Subtype.ext (Equiv.ext fun i =>
    ((h' i (σ.toPerm i)).1 ((h i _).2 (.inr rfl))).resolve_left (σ.2.2 i))

/-- The chords keep distinct names when they are renamed injectively. -/
theorem comp (h : NamesChords f σ) {g : α → β} (hg : Function.Injective g) :
    NamesChords (g ∘ f) σ := fun i j =>
  hg.eq_iff.trans (h i j)

/-- Reading the names from the next endpoint on moves the base point past one endpoint. -/
theorem comp_finRotate (h : NamesChords f σ.rotate) : NamesChords (f ∘ finRotate _) σ :=
  fun i j => (h _ _).trans <| by
    rw [rotate_toPerm_finRotate, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Every name of a chord is given to two endpoints. -/
theorem count_eq_two [DecidableEq α] (h : NamesChords f σ) (i : Fin (2 * n)) :
    (List.ofFn f).count (f i) = 2 := by
  rw [count_ofFn, Finset.card_eq_two]
  exact ⟨i, σ.toPerm i, (σ.2.2 i).symm, by ext j; simpa [eq_comm] using h i j⟩

/-- Two ways to name the chords of a pairing differ by a renaming. -/
theorem exists_equiv (h : NamesChords f σ) (h' : NamesChords g σ) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : ∃ e : α ≃ β, e ∘ f = g := by
  have hfg : ∀ i j, f i = f j ↔ g i = g j := fun i j => (h i j).trans (h' i j).symm
  have hs := Function.surjInv_eq hf
  have hs' := Function.surjInv_eq hg
  exact ⟨⟨fun a => g (Function.surjInv hf a), fun b => f (Function.surjInv hg b),
    fun a => ((hfg _ _).2 (hs' _)).trans (hs a), fun b => ((hfg _ _).1 (hs _)).trans (hs' b)⟩,
    funext fun i => (hfg _ _).1 (hs _)⟩

end NamesChords

/-- A function that takes every value twice takes every value. -/
theorem surjective_of_count [DecidableEq α] {N : ℕ} {f : Fin N → α}
    (hf : ∀ a, (List.ofFn f).count a = 2) : Function.Surjective f := fun a => by
  have : a ∈ List.ofFn f := List.count_pos_iff.1 (by rw [hf]; exact two_pos)
  simpa using this

/-- A function that takes every value twice names the chords of a pairing. -/
theorem exists_namesChords [DecidableEq α] {f : Fin (2 * n) → α}
    (hf : ∀ a, (List.ofFn f).count a = 2) : ∃ σ, NamesChords f σ := by
  have hc : ∀ i, ∃ q, q ≠ i ∧ ∀ j, f j = f i ↔ j = i ∨ j = q := by
    intro i
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 ((count_ofFn f (f i)).symm.trans (hf (f i)))
    have hm : ∀ x, f x = f i ↔ x = a ∨ x = b := fun x => by
      simpa using Finset.ext_iff.1 h x
    rcases (hm i).1 rfl with rfl | rfl
    · exact ⟨b, hab.symm, hm⟩
    · exact ⟨a, hab, fun x => (hm x).trans or_comm⟩
  choose q hne hq using hc
  have hqq : ∀ i, q (q i) = i := fun i =>
    (((hq (q i) i).1 ((hq i _).2 (.inr rfl)).symm).resolve_left (hne i).symm).symm
  exact ⟨⟨⟨q, q, hqq, hqq⟩, Equiv.ext hqq, hne⟩, fun i j => eq_comm.trans (hq i j)⟩

/-- If every possible entry has the same number `k` of places in a list, then the list has `k`
places for each of them. -/
theorem length_eq_of_count_eq [DecidableEq α] [Fintype α] {l : List α} {k : ℕ}
    (h : ∀ a, l.count a = k) : l.length = k * Fintype.card α := by
  have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset α)) (by simp)
  simpa [h, mul_comm] using this.symm

/-- If all of finitely many names are given to the chords of a pairing, then there are `n` of them,
so they may be taken to be `0, …, n - 1`. -/
theorem NamesChords.exists_fin [DecidableEq α] [Fintype α] {f : Fin (2 * n) → α} {σ : Pairing n}
    (h : NamesChords f σ) (hf : Function.Surjective f) : ∃ g : Fin (2 * n) → Fin n,
      NamesChords g σ ∧ ∀ a, (List.ofFn g).count a = 2 := by
  have hs : ∀ a, (List.ofFn f).count a = 2 := fun a => by
    obtain ⟨i, rfl⟩ := hf a
    exact h.count_eq_two i
  have hc := length_eq_of_count_eq hs
  rw [List.length_ofFn] at hc
  let e := Fintype.equivFinOfCardEq (show Fintype.card α = n by omega)
  refine ⟨e ∘ f, h.comp e.injective, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [← List.map_ofFn, List.count_map_of_injective _ _ e.injective, hs]

/-- The chords of every pairing can be named by `0, …, n - 1`. -/
theorem exists_namesChords_fin (σ : Pairing n) : ∃ f : Fin (2 * n) → Fin n,
    NamesChords f σ ∧ ∀ a, (List.ofFn f).count a = 2 := by
  have hlt : ∀ i, min i (σ.toPerm i) < σ.toPerm (min i (σ.toPerm i)) := fun i => by
    rcases lt_or_gt_of_ne (show σ.toPerm i ≠ i from σ.2.2 i) with h | h
    · rwa [min_eq_right h.le, Pairing.toPerm_toPerm]
    · rwa [min_eq_left h.le]
  refine NamesChords.exists_fin (α := {i // i < σ.toPerm i})
    (f := fun i => ⟨min i (σ.toPerm i), hlt i⟩) (fun i j => ?_)
    fun a => ⟨a, Subtype.ext (min_eq_left a.2.le)⟩
  have hj := Pairing.toPerm_toPerm σ j
  rw [Subtype.mk.injEq]
  constructor
  · intro h
    rcases min_choice i (σ.toPerm i) with h1 | h1 <;>
      rcases min_choice j (σ.toPerm j) with h2 | h2 <;> rw [h1, h2] at h
    · exact .inl h.symm
    · exact .inr (by rw [h, hj])
    · exact .inr h.symm
    · exact .inl (σ.toPerm.injective h).symm
  · rintro (rfl | rfl)
    · rfl
    · rw [Pairing.toPerm_toPerm, min_comm]

/-! ### The pairing that a chord word reads -/

/-- A list of length `N` is the list of the values of a function. -/
theorem exists_ofFn_eq {l : List α} {N : ℕ} (h : l.length = N) :
    ∃ f : Fin N → α, l = List.ofFn f := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

variable [DecidableEq α] [DecidableEq β]

/-- The word `w` on a circle reads the pairing `σ`: its letters, in their order, are the names
`f 0`, `f 1` and so on of the chords at the endpoints. -/
def Reads (w : ChordWord Skeleton.circle α) (f : Fin (2 * n) → α) (σ : Pairing n) : Prop :=
  w.word (.inl 0) = List.ofFn f ∧ NamesChords f σ

/-- On a circle every letter of a chord word occurs twice. -/
theorem count_circle (w : ChordWord Skeleton.circle α) (a : α) :
    (w.word (.inl 0)).count a = 2 := by
  simpa [Fintype.sum_sum_type] using w.count_eq_two a

/-- Every chord word on a circle with `n` chords reads a pairing. -/
theorem exists_reads [Fintype α] (w : ChordWord Skeleton.circle α) (h : Fintype.card α = n) :
    ∃ (f : Fin (2 * n) → α) (σ : Pairing n), Reads w f σ := by
  obtain ⟨f, hf⟩ := exists_ofFn_eq ((length_eq_of_count_eq (count_circle w)).trans (by rw [h]))
  obtain ⟨σ, hσ⟩ := exists_namesChords (f := f) fun a => hf ▸ count_circle w a
  exact ⟨f, σ, hf, hσ⟩

/-- Every pairing is read by a chord word whose letters are `0, …, n - 1`. -/
theorem exists_reads_of_pairing (σ : Pairing n) :
    ∃ (w : ChordWord Skeleton.circle (Fin n)) (f : Fin (2 * n) → Fin n), Reads w f σ := by
  obtain ⟨f, hf, h⟩ := exists_namesChords_fin σ
  exact ⟨⟨fun _ => List.ofFn f, fun a => by simpa [Fintype.sum_sum_type] using h a⟩, f, rfl, hf⟩

/-- All letters of a chord word on a circle are names of chords. -/
theorem Reads.surjective {w : ChordWord Skeleton.circle α} {f : Fin (2 * n) → α} {σ : Pairing n}
    (h : Reads w f σ) : Function.Surjective f :=
  surjective_of_count fun a => h.1 ▸ count_circle w a

/-- Chord words whose letters, up to rotation, name the chords of one pairing draw one diagram. -/
theorem equivalent_of_isRotated {w : ChordWord Skeleton.circle α} {w' : ChordWord Skeleton.circle β}
    {f : Fin (2 * n) → α} {g : Fin (2 * n) → β} {σ : Pairing n} (h : Reads w f σ)
    (hg : NamesChords g σ) (h' : List.ofFn g ~r w'.word (.inl 0)) : w.Equivalent w' := by
  have hs : Function.Surjective g :=
    surjective_of_count fun a => (h'.perm.count_eq a).trans (count_circle w' a)
  obtain ⟨e, rfl⟩ := h.2.exists_equiv hg h.surjective hs
  refine ⟨e, fun c => ?_⟩
  rcases c with c | c
  · obtain rfl : c = 0 := Subsingleton.elim c 0
    rw [h.1, List.map_ofFn]
    exact h'
  · exact c.elim0

omit [DecidableEq α] in
/-- If the chords are read in the same cyclic order from two base points, then the diagrams with
one chosen chord are the same. -/
theorem mk_eq_mk_of_isRotated {f g : Fin (2 * n) → α} {σ τ : Pairing n} (hf : NamesChords f σ)
    (hg : NamesChords g τ) (h : List.ofFn f ~r List.ofFn g) {i j : Fin (2 * n)} (hij : f i = g j) :
    (Quot.mk _ (σ, i) : Marked n) = Quot.mk _ (τ, j) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing f σ i with
  | zero =>
    obtain rfl : f = g := List.ofFn_injective (by simpa using hk)
    obtain rfl := hf.eq hg
    obtain rfl | rfl := (hf i j).1 hij
    · rfl
    · exact Quot.sound (.inr rfl)
  | succ k ih =>
    obtain ⟨ρ, rfl⟩ := rotate_surjective σ
    obtain ⟨i, rfl⟩ := (finRotate (2 * n)).surjective i
    refine .trans ?_ (ih hf.comp_finRotate (i := i) hij ?_)
    · exact (Quot.sound (.inl rfl)).symm
    · rw [ofFn_comp_finRotate, List.rotate_rotate, add_comm, hk]

/-! ### Chord diagrams on the circle -/

/-- The diagram of the chord words that read a pairing. -/
noncomputable def ofCircular (n : ℕ) : CircularChordDiagram n → ChordDiagram Skeleton.circle n :=
  Quot.lift (fun σ => .mk (exists_reads_of_pairing σ).choose) fun σ τ h => by
    obtain ⟨f, hf⟩ := (exists_reads_of_pairing σ).choose_spec
    obtain ⟨g, hg⟩ := (exists_reads_of_pairing τ).choose_spec
    obtain rfl : τ = σ.rotate := h
    refine ChordDiagram.mk_eq_mk.2 (equivalent_of_isRotated hf hg.2.comp_finRotate ?_)
    rw [hg.1, ofFn_comp_finRotate]
    exact List.IsRotated.forall _ 1

/-- The pairing that a chord word reads gives the diagram that the word draws. -/
theorem ofCircular_mk {w : ChordWord Skeleton.circle (Fin n)} {f : Fin (2 * n) → Fin n}
    {σ : Pairing n} (h : Reads w f σ) : ofCircular n (Quot.mk _ σ) = .mk w := by
  obtain ⟨g, hg⟩ := (exists_reads_of_pairing σ).choose_spec
  exact ChordDiagram.mk_eq_mk.2 (equivalent_of_isRotated hg h.2 (h.1 ▸ .refl _))

/-- The chord diagram on the circle of a pairing with a chosen chord. -/
def forgetChord : Marked n → CircularChordDiagram n :=
  Quot.lift (fun p => Quot.mk _ p.1) fun p q h => by
    rcases h with rfl | rfl
    · exact Quot.sound rfl
    · rfl

/-- The chord diagrams on a circle are the circular chord diagrams. -/
noncomputable def circularEquiv (n : ℕ) :
    ChordDiagram Skeleton.circle n ≃ CircularChordDiagram n :=
  (Equiv.ofBijective (ofCircular n) ⟨fun D E hDE => by
    obtain ⟨σ, rfl⟩ := Quot.exists_rep D
    obtain ⟨τ, rfl⟩ := Quot.exists_rep E
    obtain ⟨v, f, hf⟩ := exists_reads_of_pairing σ
    obtain ⟨w, g, hg⟩ := exists_reads_of_pairing τ
    rw [ofCircular_mk hf, ofCircular_mk hg, ChordDiagram.mk_eq_mk] at hDE
    obtain ⟨e, he⟩ := hDE
    have hr : List.ofFn (e ∘ f) ~r List.ofFn g := by
      rw [← List.map_ofFn, ← hf.1, ← hg.1]
      exact he (.inl 0)
    rcases n with _ | n
    · exact congrArg _ (Subtype.ext (Equiv.ext fun i => i.elim0))
    · obtain ⟨j, hj⟩ := hg.surjective (e (f 0))
      exact congrArg forgetChord
        (mk_eq_mk_of_isRotated (hf.2.comp e.injective) hg.2 hr hj.symm), fun D => by
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    obtain ⟨f, σ, h⟩ := exists_reads w (Fintype.card_fin n)
    exact ⟨Quot.mk _ σ, ofCircular_mk h⟩⟩).symm

/-- **Chord diagrams on a circle.** The diagram drawn by a chord word is sent to the class of the
pairing that the word reads. -/
theorem circularEquiv_mk {w : ChordWord Skeleton.circle (Fin n)} {f : Fin (2 * n) → Fin n}
    {σ : Pairing n} (h : Reads w f σ) : circularEquiv n (.mk w) = Quot.mk _ σ :=
  (Equiv.symm_apply_eq _).2 (ofCircular_mk h).symm

/-! ### Isolated chords -/

/-- The chord between the two letters `a` of the word `a v a s` crosses no other chord exactly when
the letters of `v` occur twice in `v`. -/
theorem crossesNone_iff {g : Fin (2 * n) → α} {τ : Pairing n} (hg : NamesChords g τ) {a : α}
    {v s : List α} (h : List.ofFn g = a :: (v ++ a :: s)) {j : Fin (2 * n)} (hj : g j = a) :
    τ.CrossesNone j ↔ ∀ b ∈ v, v.count b = 2 := by
  have hN : 2 * n = v.length + s.length + 2 := by
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_cons, List.length_append] at this
    omega
  have hget : ∀ y : Fin (2 * n), g y = (a :: (v ++ a :: s))[(y : ℕ)]'(by
      simp only [List.length_cons, List.length_append]; omega) := fun y => by
    simp only [← h, List.getElem_ofFn, Fin.eta]
  have hv : ∀ (k : ℕ) (hk : k < v.length), g ⟨k + 1, by omega⟩ = v[k] := fun k hk => by
    simp [hget, List.getElem_append_left hk]
  have hs : ∀ (k : ℕ) (hk : k < s.length), g ⟨v.length + 2 + k, by omega⟩ = s[k] := fun k hk => by
    simp only [hget, show v.length + 2 + k = v.length + k + 1 + 1 by omega,
      List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
    simp [show v.length + k + 1 - v.length = k + 1 by omega]
  let p : Fin (2 * n) := ⟨0, by omega⟩
  let q : Fin (2 * n) := ⟨v.length + 1, by omega⟩
  have hp : g p = a := by simp [hget, p]
  have hq : g q = a := by simp [hget, q]
  have hpq : τ.toPerm p = q :=
    (((hg p q).1 (hp.trans hq.symm)).resolve_left fun e => by simp [p, q] at e).symm
  have hj' : τ.CrossesNone j ↔ τ.CrossesNone p := by
    obtain rfl | rfl := (hg p j).1 (hp.trans hj.symm)
    exacts [.rfl, τ.crossesNone_toPerm p]
  have hle : p ≤ q := Nat.zero_le _
  have harc : ∀ y, Pairing.InArc p q y ↔ 0 < (y : ℕ) ∧ (y : ℕ) < v.length + 1 := fun y => by
    rw [Pairing.InArc, min_eq_left hle, max_eq_right hle]
    rfl
  have hcount : ∀ y, g y ≠ a → v.count (g y) + s.count (g y) = 2 := fun y hy => by
    have := h ▸ hg.count_eq_two y
    simpa [List.count_cons, hy.symm] using this
  have hne : ∀ y, g y = a → y = p ∨ y = q := fun y hy => hpq ▸ (hg p y).1 (hp.trans hy.symm)
  rw [hj', Pairing.CrossesNone]
  simp only [hpq, harc]
  constructor
  · intro H b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hk' : ((⟨k + 1, by omega⟩ : Fin (2 * n)) : ℕ) = k + 1 := rfl
    have hyp : (⟨k + 1, by omega⟩ : Fin (2 * n)) ≠ p := fun e => by simp [p] at e
    have hyq : (⟨k + 1, by omega⟩ : Fin (2 * n)) ≠ q := fun e => by simp [q] at e; omega
    have h1 := (H _ hyp hyq).1 ⟨by omega, by omega⟩
    have h2 := hcount _ fun e => (hne _ e).elim hyp hyq
    rw [hv k hk] at h2
    have h3 : s.count v[k] = 0 := List.count_eq_zero.2 fun hm => by
      obtain ⟨m, hm, e⟩ := List.getElem_of_mem hm
      rw [← hs m hm, ← hv k hk] at e
      rcases (hg _ _).1 e.symm with e | e
      · simp at e
        omega
      · rw [← e] at h1
        dsimp only at h1
        omega
    omega
  · intro H
    have key : ∀ y : Fin (2 * n), 0 < (y : ℕ) ∧ (y : ℕ) < v.length + 1 →
        0 < (τ.toPerm y : ℕ) ∧ (τ.toPerm y : ℕ) < v.length + 1 := fun y hy => by
      have hyv : g y ∈ v := by
        rw [show y = ⟨y - 1 + 1, by omega⟩ from Fin.ext (by simp; omega), hv _ (by omega)]
        exact List.getElem_mem _
      have hτ : g (τ.toPerm y) = g y := ((hg _ _).2 (.inr rfl)).symm
      have hya : g y ≠ a := fun e => by
        rcases hne y e with rfl | rfl
        · exact absurd hy.1 (lt_irrefl 0)
        · exact absurd hy.2 (lt_irrefl _)
      have h0 : s.count (g y) = 0 := by
        have := hcount y hya
        have := H _ hyv
        omega
      by_contra hcon
      have hne' : (τ.toPerm y : ℕ) ≠ 0 := fun e =>
        hya (hτ.symm.trans ((congrArg g (Fin.ext e)).trans hp))
      have hne'' : (τ.toPerm y : ℕ) ≠ v.length + 1 := fun e =>
        hya (hτ.symm.trans ((congrArg g (Fin.ext e)).trans hq))
      refine List.count_eq_zero.1 h0 ?_
      have hlt := (τ.toPerm y).isLt
      rw [← hτ, show τ.toPerm y = ⟨v.length + 2 + (τ.toPerm y - (v.length + 2)), by omega⟩ from
        Fin.ext (by simp; omega), hs _ (by omega)]
      exact List.getElem_mem _
    exact fun y _ _ => ⟨key y, fun hy => τ.toPerm_toPerm y ▸ key _ hy⟩

/-- **Isolated chords.** A letter of a chord word on a circle is isolated exactly when the chord
that it names, in the pairing that the word reads, is isolated. -/
theorem isIsolated_iff {w : ChordWord Skeleton.circle α} {f : Fin (2 * n) → α} {σ : Pairing n}
    (h : Reads w f σ) (i : Fin (2 * n)) :
    w.IsIsolated (f i) ↔ Marked.IsIsolated (Quot.mk _ (σ, i)) := by
  have key : ∀ {v s : List α}, List.ofFn f ~r f i :: (v ++ f i :: s) →
      (Marked.IsIsolated (Quot.mk _ (σ, i)) ↔ ∀ b ∈ v, v.count b = 2) := fun {v s} hr => by
    obtain ⟨g, hg⟩ := exists_ofFn_eq (hr.perm.length_eq.symm.trans (List.length_ofFn ..))
    obtain ⟨τ, hτ⟩ := exists_namesChords (f := g) fun a => by
      rw [← hg, ← hr.perm.count_eq, ← h.1, count_circle]
    obtain ⟨j, hj⟩ : ∃ j, g j = f i := by
      have : f i ∈ List.ofFn g := hg ▸ List.mem_cons_self
      simpa using this
    rw [mk_eq_mk_of_isRotated h.2 hτ (hg ▸ hr) hj.symm]
    exact crossesNone_iff hτ hg.symm hj
  constructor
  · rintro ⟨c, u, v, s, hc, hv⟩
    rcases c with c | c
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      refine (key (s := s ++ u) (h.1 ▸ List.IsRotated.trans hc ?_)).2 hv
      simpa using List.isRotated_append (l := u) (l' := [f i] ++ v ++ [f i] ++ s)
    · exact c.elim0
  · intro H
    obtain ⟨s₁, t, hst⟩ := List.append_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩ : f i ∈ List.ofFn f)
    have hc := hst ▸ h.2.count_eq_two i
    obtain ⟨v, s, hvs⟩ := List.append_of_mem (show f i ∈ t ++ s₁ from List.count_pos_iff.1 (by
      simp only [List.count_append, List.count_cons_self] at hc ⊢
      omega))
    have hr : List.ofFn f ~r f i :: (v ++ f i :: s) := by
      rw [hst, ← hvs]
      exact List.isRotated_append
    refine ⟨.inl 0, [], v, s, ?_, (key hr).1 H⟩
    rw [h.1]
    simpa using! hr

end Published3.Links.CircleChords
