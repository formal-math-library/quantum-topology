/-
The Jones state sum of a link diagram by a sweep over its crossings.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.LinkPoly.JonesTable

/-!
# The Jones state sum by a sweep over the crossings

The sum over all states of a diagram is computed crossing by crossing.  A partial state is
remembered by the partition it induces on the labels that the remaining crossings use, and
partial states with the same partition are added, so that diagrams with fifty crossings and
narrow sweeps are within reach of the kernel.

## Main definitions and results

* `StateSweep.value`: the weighted sum over all choices of a list of steps.
* `StateSweep.sweep`, `StateSweep.sweep_eq_value`: the same sum, computed forwards.
* `LinkPoly.jonesAt_eq_of_sweep`: the Jones state sum of a diagram from a sweep.
-/

namespace StateSweep

/-- A step of a sweep: the identifications of the two choices and the labels kept after the
step. -/
abbrev Step := List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ

/-- A labelling after the labels of `u` and of `v` are made equal. -/
def merge (L : ℕ → ℕ) (u v : ℕ) : ℕ → ℕ := fun x => if L x = L v then L u else L x

variable {R : Type*} [CommRing R]

/-- The factor and the labelling after a list of identifications, each one that joins two
classes contributing the factor `d`. -/
def mergeAll (d : R) : (ℕ → ℕ) → List (ℕ × ℕ) → R × (ℕ → ℕ)
  | L, [] => (1, L)
  | L, p :: r =>
    ((if L p.1 = L p.2 then 1 else d) * (mergeAll d (merge L p.1 p.2) r).1,
      (mergeAll d (merge L p.1 p.2) r).2)

/-- The weighted sum over all choices in a list of steps. -/
def value (w d : R) : (ℕ → ℕ) → List Step → R
  | _, [] => 1
  | L, s :: r =>
    (mergeAll d L s.1).1 * value w d (mergeAll d L s.1).2 r +
      w * (mergeAll d L s.2.1).1 * value w d (mergeAll d L s.2.1).2 r

/-- The labels that a list of pairs uses. -/
def ends (ps : List (ℕ × ℕ)) : List ℕ := ps.flatMap fun p => [p.1, p.2]

/-- The labels that a list of steps uses. -/
def used (steps : List Step) : List ℕ := steps.flatMap fun s => ends s.1 ++ ends s.2.1

/-- The partition that a labelling induces on a list of labels, by first members. -/
def key (P : List ℕ) (L : ℕ → ℕ) : List ℕ :=
  P.map fun x => (P.find? fun y => L y == L x).getD x

/-- The labelling given by a partition of a list of labels. -/
def ofKey (P k : List ℕ) (x : ℕ) : ℕ :=
  (((P.zip k).find? fun p => p.1 == x).map Prod.snd).getD x

/-- A coefficient added at a key in a list of keys and coefficients. -/
def insertKey (k : List ℕ) (a : R) : List (List ℕ × R) → List (List ℕ × R)
  | [] => [(k, a)]
  | e :: r => if e.1 = k then (k, e.2 + a) :: r else e :: insertKey k a r

/-- One step of the sweep on one partial state. -/
def push (w d : R) (P : List ℕ) (s : Step) (acc : List (List ℕ × R)) (e : List ℕ × R) :
    List (List ℕ × R) :=
  insertKey (key s.2.2 (mergeAll d (ofKey P e.1) s.2.1).2)
    (e.2 * (w * (mergeAll d (ofKey P e.1) s.2.1).1))
    (insertKey (key s.2.2 (mergeAll d (ofKey P e.1) s.1).2)
      (e.2 * (mergeAll d (ofKey P e.1) s.1).1) acc)

/-- The sweep over a list of steps, from the partial states `st` on the labels `P`. -/
def sweep (w d : R) : List ℕ → List (List ℕ × R) → List Step → R
  | _, st, [] => (st.map Prod.snd).sum
  | P, st, s :: r => sweep w d s.2.2 (st.foldl (push w d P s) []) r

/-- The labels kept after each step are among those met so far and contain all of them that a
later step uses. -/
def keeps : List ℕ → List Step → Bool
  | _, [] => true
  | P, s :: r =>
    s.2.2.all (fun x => (P ++ (ends s.1 ++ ends s.2.1)).contains x) &&
      ((P ++ (ends s.1 ++ ends s.2.1)).all fun x =>
        !(used r).contains x || s.2.2.contains x) && keeps s.2.2 r

/-! ### The value depends on the partition of the used labels -/

/-- Merging respects two labellings with the same partition of a list of labels. -/
theorem merge_congr {L L' : ℕ → ℕ} {F : List ℕ}
    (h : ∀ x ∈ F, ∀ y ∈ F, (L x = L y ↔ L' x = L' y)) {u v : ℕ} (hu : u ∈ F) (hv : v ∈ F) :
    ∀ x ∈ F, ∀ y ∈ F, (merge L u v x = merge L u v y ↔ merge L' u v x = merge L' u v y) := by
  intro x hx y hy
  have h1 := h x hx v hv
  have h2 := h y hy v hv
  have h3 := h x hx y hy
  have h4 := h u hu y hy
  have h5 := h x hx u hu
  simp only [merge]
  split_ifs <;> grind

/-- A list of merges inside a list of labels only depends on the partition of that list. -/
theorem mergeAll_congr (d : R) {F : List ℕ} (ps : List (ℕ × ℕ)) {L L' : ℕ → ℕ}
    (h : ∀ x ∈ F, ∀ y ∈ F, (L x = L y ↔ L' x = L' y)) (hps : ∀ z ∈ ends ps, z ∈ F) :
    (mergeAll d L ps).1 = (mergeAll d L' ps).1 ∧
      ∀ x ∈ F, ∀ y ∈ F,
        ((mergeAll d L ps).2 x = (mergeAll d L ps).2 y ↔
          (mergeAll d L' ps).2 x = (mergeAll d L' ps).2 y) := by
  induction ps generalizing L L' with
  | nil => exact ⟨rfl, h⟩
  | cons p r ih =>
    have hu : p.1 ∈ F := hps _ (by simp [ends])
    have hv : p.2 ∈ F := hps _ (by simp [ends])
    obtain ⟨h1, h2⟩ := ih (merge_congr h hu hv) fun z hz => hps z (by
      simp only [ends, List.flatMap_cons, List.mem_append] at hz ⊢
      exact Or.inr hz)
    refine ⟨?_, h2⟩
    simp only [mergeAll, h1]
    by_cases hp : L p.1 = L p.2
    · rw [if_pos hp, if_pos ((h _ hu _ hv).1 hp)]
    · rw [if_neg hp, if_neg (mt (h _ hu _ hv).2 hp)]

/-- The value only depends on the partition of the labels that the steps use. -/
theorem value_congr (w d : R) (steps : List Step) {L L' : ℕ → ℕ}
    (h : ∀ x ∈ used steps, ∀ y ∈ used steps, (L x = L y ↔ L' x = L' y)) :
    value w d L steps = value w d L' steps := by
  induction steps generalizing L L' with
  | nil => rfl
  | cons s r ih =>
    have hsub : ∀ x ∈ used r, x ∈ used (s :: r) := fun x hx => by
      simp only [used, List.flatMap_cons, List.mem_append] at hx ⊢
      exact Or.inr hx
    have h1 := mergeAll_congr d s.1 h fun z hz => by
      simp only [used, List.flatMap_cons, List.mem_append]
      exact Or.inl (Or.inl hz)
    have h2 := mergeAll_congr d s.2.1 h fun z hz => by
      simp only [used, List.flatMap_cons, List.mem_append]
      exact Or.inl (Or.inr hz)
    simp only [value]
    rw [h1.1, h2.1, ih fun x hx y hy => h1.2 x (hsub x hx) y (hsub y hy),
      ih fun x hx y hy => h2.2 x (hsub x hx) y (hsub y hy)]

/-! ### The sweep computes the value -/

/-- A labelling that moves only the labels in `P`, and those inside `P`. -/
def Within (P : List ℕ) (L : ℕ → ℕ) : Prop := (∀ x ∈ P, L x ∈ P) ∧ ∀ x, x ∉ P → L x = x

/-- Each member of a list has a first member of its class in the list. -/
theorem find_first {P : List ℕ} (L : ℕ → ℕ) {x : ℕ} (hx : x ∈ P) :
    ∃ y, (P.find? fun y => L y == L x) = some y ∧ y ∈ P ∧ L y = L x := by
  cases h : P.find? fun y => L y == L x with
  | none => exact absurd (List.find?_eq_none.1 h x hx) (by simp)
  | some y => exact ⟨y, rfl, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A list of images read back as a labelling. -/
theorem ofKey_map (P : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    ofKey P (P.map f) x = if x ∈ P then f x else x := by
  induction P with
  | nil => simp [ofKey]
  | cons a P ih =>
    by_cases ha : a = x
    · subst ha
      simp [ofKey]
    · have hb : (a == x) = false := by simpa using ha
      have : ofKey (a :: P) ((a :: P).map f) x = ofKey P (P.map f) x := by
        simp [ofKey, hb]
      rw [this, ih]
      simp [Ne.symm ha]

/-- A partition read back moves only the labels of its list. -/
theorem within_ofKey (P : List ℕ) (L : ℕ → ℕ) : Within P (ofKey P (key P L)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [key, ofKey_map, if_pos hx]
    obtain ⟨y, h, hy, -⟩ := find_first L hx
    rw [h]
    exact hy
  · rw [key, ofKey_map, if_neg hx]

/-- A partition read back has the classes of the labelling it was taken from. -/
theorem ofKey_key_eq_iff {P : List ℕ} (L : ℕ → ℕ) {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) :
    ofKey P (key P L) x = ofKey P (key P L) y ↔ L x = L y := by
  rw [key, ofKey_map, ofKey_map, if_pos hx, if_pos hy]
  obtain ⟨x', hx', -, hLx⟩ := find_first L hx
  obtain ⟨y', hy', -, hLy⟩ := find_first L hy
  rw [hx', hy', Option.getD_some, Option.getD_some]
  constructor
  · intro h
    rw [← hLx, ← hLy, h]
  · intro h
    have hf : (fun z => L z == L x) = fun z => L z == L y := by rw [h]
    rw [hf, hy'] at hx'
    exact (Option.some.inj hx').symm

/-- Merging inside a list keeps a labelling inside it. -/
theorem Within.merge {P : List ℕ} {L : ℕ → ℕ} (h : Within P L) {u v : ℕ} (hu : u ∈ P)
    (hv : v ∈ P) : Within P (StateSweep.merge L u v) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [StateSweep.merge]
    split_ifs
    · exact h.1 u hu
    · exact h.1 x hx
  · simp only [StateSweep.merge, h.2 x hx]
    rw [if_neg]
    exact fun he => hx (he ▸ h.1 v hv)

/-- Merges inside a list keep a labelling inside it. -/
theorem Within.mergeAll (d : R) {P : List ℕ} (ps : List (ℕ × ℕ)) {L : ℕ → ℕ} (h : Within P L)
    (hps : ∀ z ∈ ends ps, z ∈ P) : Within P (StateSweep.mergeAll d L ps).2 := by
  induction ps generalizing L with
  | nil => exact h
  | cons p r ih =>
    exact ih (h.merge (hps _ (by simp [ends])) (hps _ (by simp [ends]))) fun z hz => hps z (by
      simp only [ends, List.flatMap_cons, List.mem_append] at hz ⊢
      exact Or.inr hz)

/-- A labelling inside a list is inside any longer one. -/
theorem Within.mono {P Q : List ℕ} {L : ℕ → ℕ} (h : Within P L) (hPQ : ∀ x ∈ P, x ∈ Q) :
    Within Q L := by
  refine ⟨fun x hx => ?_, fun x hx => h.2 x fun hxP => hx (hPQ x hxP)⟩
  by_cases hxP : x ∈ P
  · exact hPQ _ (h.1 x hxP)
  · rw [h.2 x hxP]
    exact hx

/-- Keys only matter through the value of the remaining steps. -/
theorem sum_insertKey (φ : List ℕ → R) (k : List ℕ) (a : R) (st : List (List ℕ × R)) :
    ((insertKey k a st).map fun e => e.2 * φ e.1).sum =
      (st.map fun e => e.2 * φ e.1).sum + a * φ k := by
  induction st with
  | nil => simp [insertKey]
  | cons e r ih =>
    by_cases h : e.1 = k
    · simp [insertKey, h]
      ring
    · simp [insertKey, h, ih]
      ring

/-- The keys after an insertion are the new key and the old ones. -/
theorem mem_insertKey {k : List ℕ} {a : R} {st : List (List ℕ × R)} {e : List ℕ × R}
    (he : e ∈ insertKey k a st) : e.1 = k ∨ ∃ e' ∈ st, e'.1 = e.1 := by
  induction st with
  | nil => simp [insertKey] at he; simp [he]
  | cons f r ih =>
    rw [insertKey] at he
    split_ifs at he with hf
    · rcases List.mem_cons.1 he with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.1 he with rfl | h
      · exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
      · rcases ih h with h' | ⟨e', he', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- The sweep gives the values of the partial states weighted by their coefficients. -/
theorem sweep_eq_value (w d : R) (steps : List Step) {P : List ℕ} {st : List (List ℕ × R)}
    (hk : keeps P steps = true) (hst : ∀ e ∈ st, ∃ L, e.1 = key P L) :
    sweep w d P st steps = (st.map fun e => e.2 * value w d (ofKey P e.1) steps).sum := by
  induction steps generalizing P st with
  | nil => simp [sweep, value]
  | cons s r ih =>
    simp only [keeps, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      Bool.or_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨hsub, hfut⟩, hr⟩ := hk
    set Q := P ++ (ends s.1 ++ ends s.2.1) with hQ
    have key_value : ∀ M : ℕ → ℕ, Within Q M →
        value w d (ofKey s.2.2 (key s.2.2 M)) r = value w d M r := by
      intro M hM
      refine value_congr w d r fun x hx y hy => ?_
      have hW := within_ofKey s.2.2 M
      have cases : ∀ z ∈ used r, z ∈ s.2.2 ∨ z ∉ Q := by
        intro z hz
        by_cases hzQ : z ∈ Q
        · rcases hfut z hzQ with h | h
          · exact absurd hz (by simpa using h)
          · exact Or.inl h
        · exact Or.inr hzQ
      have out : ∀ z, z ∉ Q → ofKey s.2.2 (key s.2.2 M) z = z ∧ M z = z := fun z hz =>
        ⟨hW.2 z fun h => hz (hsub z h), hM.2 z hz⟩
      rcases cases x hx with hxP | hxQ <;> rcases cases y hy with hyP | hyQ
      · exact ofKey_key_eq_iff M hxP hyP
      · rw [(out y hyQ).1, (out y hyQ).2]
        exact ⟨fun h => absurd (hsub _ (h ▸ hW.1 x hxP)) hyQ,
          fun h => absurd (h ▸ hM.1 x (hsub x hxP)) hyQ⟩
      · rw [(out x hxQ).1, (out x hxQ).2]
        exact ⟨fun h => absurd (hsub _ (h.symm ▸ hW.1 y hyP)) hxQ,
          fun h => absurd (h.symm ▸ hM.1 y (hsub y hyP)) hxQ⟩
      · rw [(out x hxQ).1, (out x hxQ).2, (out y hyQ).1, (out y hyQ).2]
    set φ : List ℕ → R := fun k => value w d (ofKey s.2.2 k) r
    have fold : ∀ (l : List (List ℕ × R)), (∀ e ∈ l, ∃ L, e.1 = key P L) →
        ∀ acc : List (List ℕ × R), (∀ e ∈ acc, ∃ L, e.1 = key s.2.2 L) →
        (∀ e ∈ l.foldl (push w d P s) acc, ∃ L, e.1 = key s.2.2 L) ∧
        ((l.foldl (push w d P s) acc).map fun e => e.2 * φ e.1).sum =
          (acc.map fun e => e.2 * φ e.1).sum +
            (l.map fun e => e.2 * value w d (ofKey P e.1) (s :: r)).sum := by
      intro l
      induction l with
      | nil => intro _ acc hacc; exact ⟨hacc, by simp⟩
      | cons e l ihl =>
        intro hl acc hacc
        have hacc' : ∀ e' ∈ push w d P s acc e, ∃ L, e'.1 = key s.2.2 L := by
          intro e' he'
          rcases mem_insertKey he' with h | ⟨f, hf, h⟩
          · exact ⟨_, h⟩
          · rcases mem_insertKey hf with h' | ⟨g, hg, h'⟩
            · exact ⟨_, h.symm.trans h'⟩
            · rw [← h, ← h']
              exact hacc g hg
        obtain ⟨h1, h2⟩ := ihl (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) _ hacc'
        refine ⟨h1, ?_⟩
        rw [List.foldl_cons, h2]
        obtain ⟨L, hL⟩ := hl e List.mem_cons_self
        have hw : Within Q (ofKey P e.1) := by
          rw [hL]
          exact (within_ofKey P L).mono fun x hx => List.mem_append_left _ hx
        have hA := hw.mergeAll d s.1 fun z hz =>
          List.mem_append_right _ (List.mem_append_left _ hz)
        have hB := hw.mergeAll d s.2.1 fun z hz =>
          List.mem_append_right _ (List.mem_append_right _ hz)
        simp only [push, sum_insertKey, List.map_cons, List.sum_cons, value]
        simp only [φ, key_value _ hA, key_value _ hB]
        ring
    obtain ⟨h1, h2⟩ := fold st hst [] (by simp)
    rw [sweep, ih hr h1]
    simpa using h2

/-! ### The value is the sum over all choices -/

/-- An equivalence relation with a list of identifications adjoined. -/
def join {X : Type*} : Setoid X → List (X × X) → Setoid X
  | S, [] => S
  | S, p :: r => join (S ⊔ Setoid.ofPair p.1 p.2) r

/-- The adjoined relation is the least one with the given identifications. -/
theorem join_le_iff {X : Type*} {S T : Setoid X} (ps : List (X × X)) :
    join S ps ≤ T ↔ S ≤ T ∧ ∀ p ∈ ps, T p.1 p.2 := by
  induction ps generalizing S with
  | nil => simp [join]
  | cons p r ih =>
    rw [join, ih, List.forall_mem_cons, sup_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2 (Setoid.ofPair_rel _ _), h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, Setoid.eqvGen_le ?_⟩, h3⟩
      rintro x y ⟨rfl, rfl⟩
      exact h2

/-- Adjoining two lists of identifications one after the other. -/
theorem join_append {X : Type*} (S : Setoid X) (ps qs : List (X × X)) :
    join S (ps ++ qs) = join (join S ps) qs := by
  induction ps generalizing S with
  | nil => rfl
  | cons p r ih => exact ih _

/-- The numbers of a list of pairs of points. -/
def labelPairs {X : Type*} (ℓ : X → ℕ) (ps : List (X × X)) : List (ℕ × ℕ) :=
  ps.map fun p => (ℓ p.1, ℓ p.2)

/-- Merging two labels adjoins one identification to the relation of a labelling. -/
theorem ker_merge {X : Type*} (ℓ : X → ℕ) (L : ℕ → ℕ) (u v : X) :
    Setoid.ker (fun x => L (ℓ x)) ⊔ Setoid.ofPair u v =
      Setoid.ker fun x => merge L (ℓ u) (ℓ v) (ℓ x) := by
  apply Setoid.ext
  intro x y
  rw [Setoid.sup_ofPair_rel]
  simp only [Setoid.ker_def, merge]
  split_ifs <;> grind

/-- The factor of a list of merges is the change of the power of `δ` to the number of classes. -/
theorem pow_card_join {X : Type*} [Finite X] {δ d : R} (hd : δ * d = 1) (ℓ : X → ℕ)
    (ps : List (X × X)) (L : ℕ → ℕ) :
    join (Setoid.ker fun x => L (ℓ x)) ps =
        Setoid.ker (fun x => (mergeAll d L (labelPairs ℓ ps)).2 (ℓ x)) ∧
      δ ^ Nat.card (Quotient (join (Setoid.ker fun x => L (ℓ x)) ps)) =
        δ ^ Nat.card (Quotient (Setoid.ker fun x => L (ℓ x))) *
          (mergeAll d L (labelPairs ℓ ps)).1 := by
  induction ps generalizing L with
  | nil => exact ⟨rfl, by simp [labelPairs, mergeAll, join]⟩
  | cons p r ih =>
    obtain ⟨h1, h2⟩ := ih (merge L (ℓ p.1) (ℓ p.2))
    rw [join, ker_merge]
    refine ⟨h1, ?_⟩
    rw [h2, ← ker_merge]
    simp only [labelPairs, List.map_cons, mergeAll]
    by_cases h : L (ℓ p.1) = L (ℓ p.2)
    · rw [if_pos h, Setoid.card_quotient_sup_ofPair_of_rel _
        (show Setoid.ker (fun x => L (ℓ x)) p.1 p.2 from h), one_mul]
    · rw [if_neg h, ← Setoid.card_quotient_sup_ofPair_of_not_rel
        (Setoid.ker fun x => L (ℓ x)) (u := p.1) (v := p.2) (fun h' => h h'), pow_succ]
      have key : ∀ a b : R, a * b = a * δ * (d * b) := fun a b => by
        linear_combination (-a * b) * hd
      exact key _ _

variable {X C : Type*} [DecidableEq C]

/-- The identifications of a choice, given as the set of crossings with the value `true`. -/
def chosen (pick : C → Bool → List (X × X)) (cs : List C) (T : Finset C) : List (X × X) :=
  cs.flatMap fun c => pick c (decide (c ∈ T))

/-- The sum over all choices of `w ^ (number of true) * δ ^ (number of classes)` is the value. -/
theorem sum_pow_card_join [Finite X] {w δ d : R} (hd : δ * d = 1) (ℓ : X → ℕ)
    (pick : C → Bool → List (X × X)) (cs : List C) (hcs : cs.Nodup) (steps : List Step)
    (hsteps : cs.map (fun c => (labelPairs ℓ (pick c false), labelPairs ℓ (pick c true))) =
      steps.map fun s => (s.1, s.2.1))
    (L : ℕ → ℕ) :
    ∑ T ∈ cs.toFinset.powerset, w ^ T.card *
        δ ^ Nat.card (Quotient (join (Setoid.ker fun x => L (ℓ x)) (chosen pick cs T))) =
      δ ^ Nat.card (Quotient (Setoid.ker fun x => L (ℓ x))) * value w d L steps := by
  induction cs generalizing steps L with
  | nil =>
    cases steps with
    | nil => simp [chosen, join, value]
    | cons s r => simp at hsteps
  | cons c cs ih =>
    cases steps with
    | nil => simp at hsteps
    | cons s r =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsteps
      obtain ⟨⟨hf, ht⟩, hrest⟩ := hsteps
      obtain ⟨hc, hnd⟩ := List.nodup_cons.1 hcs
      have hc' : c ∉ cs.toFinset := by simpa using hc
      rw [List.toFinset_cons, Finset.sum_powerset_insert hc']
      have e0 : ∀ T ∈ cs.toFinset.powerset,
          chosen pick (c :: cs) T = pick c false ++ chosen pick cs T := fun T hT => by
        have : c ∉ T := fun h => hc' (Finset.mem_powerset.1 hT h)
        simp [chosen, this]
      have e1 : ∀ T : Finset C,
          chosen pick (c :: cs) (insert c T) = pick c true ++ chosen pick cs T := fun T => by
        have : cs.flatMap (fun a => pick a (decide (a ∈ insert c T))) =
            cs.flatMap fun a => pick a (decide (a ∈ T)) := by
          simp only [List.flatMap]
          congr 1
          refine List.map_congr_left fun a ha => ?_
          have hac : a ≠ c := fun h => hc (h ▸ ha)
          simp [hac]
        simp only [chosen, List.flatMap_cons, Finset.mem_insert_self, decide_true, this]
      obtain ⟨a1, a2⟩ := pow_card_join hd ℓ (pick c false) L
      obtain ⟨b1, b2⟩ := pow_card_join hd ℓ (pick c true) L
      rw [hf] at a1 a2
      rw [ht] at b1 b2
      have iha := ih hnd r hrest (mergeAll d L s.1).2
      have ihb := ih hnd r hrest (mergeAll d L s.2.1).2
      rw [← a1] at iha
      rw [← b1] at ihb
      rw [a2] at iha
      rw [b2] at ihb
      have sa : ∑ T ∈ cs.toFinset.powerset, w ^ T.card * δ ^ Nat.card (Quotient
          (join (Setoid.ker fun x => L (ℓ x)) (chosen pick (c :: cs) T))) =
          δ ^ Nat.card (Quotient (Setoid.ker fun x => L (ℓ x))) * (mergeAll d L s.1).1 *
            value w d (mergeAll d L s.1).2 r := by
        rw [← iha]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [e0 T hT, join_append]
      have sb : ∑ T ∈ cs.toFinset.powerset, w ^ (insert c T).card * δ ^ Nat.card (Quotient
          (join (Setoid.ker fun x => L (ℓ x)) (chosen pick (c :: cs) (insert c T)))) =
          w * (δ ^ Nat.card (Quotient (Setoid.ker fun x => L (ℓ x))) *
            (mergeAll d L s.2.1).1 * value w d (mergeAll d L s.2.1).2 r) := by
        rw [← ihb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [e1 T, join_append,
          Finset.card_insert_of_notMem fun h => hc' (Finset.mem_powerset.1 hT h), pow_succ]
        ring
      rw [sa, sb, value]
      ring

end StateSweep

namespace Diagram.PD

/-- The number of the edge through a dart: the smaller of the numbers of its two ends. -/
def sweepEdgeLabel (D : PD) (d : D.Dart) : ℕ := min (dartNumber d) (dartNumber (D.edge d))

/-- The two arcs of a smoothing at a crossing. -/
def smoothPairs (D : PD) (c : D.Crossing) (b : Bool) : List (D.Dart × D.Dart) :=
  [((c, 0), D.smooth (fun _ => b) (c, 0)), ((c, 2), D.smooth (fun _ => b) (c, 2))]

/-- Two darts have one label exactly when they lie on one edge. -/
theorem edgeLabel_eq_iff (D : PD) (x y : D.Dart) :
    D.sweepEdgeLabel x = D.sweepEdgeLabel y ↔ x = y ∨ y = D.edge x := by
  constructor
  · intro h
    simp only [sweepEdgeLabel] at h
    have inj : ∀ a b : D.Dart, dartNumber a = dartNumber b → a = b :=
      fun a b h => dartNumber_injective h
    rcases min_choice (dartNumber x) (dartNumber (D.edge x)) with h1 | h1 <;>
      rcases min_choice (dartNumber y) (dartNumber (D.edge y)) with h2 | h2 <;>
      rw [h1, h2] at h
    · exact Or.inl (inj _ _ h)
    · exact Or.inr (by rw [inj _ _ h, D.edge_edge])
    · exact Or.inr (inj _ _ h).symm
    · exact Or.inl (by rw [← D.edge_edge x, inj _ _ h, D.edge_edge])
  · rintro (rfl | rfl)
    · rfl
    · simp [sweepEdgeLabel, D.edge_edge, min_comm]

/-- The circles of a state come from the edges by adjoining the arcs of its smoothings. -/
theorem circleSetoid_eq_join (D : PD) {cs : List D.Crossing} (hcs : ∀ c, c ∈ cs)
    (T : Finset D.Crossing) :
    StateCircles.circleSetoid D.edge (D.smooth fun c => decide (c ∈ T)) =
      StateSweep.join (Setoid.ker D.sweepEdgeLabel) (StateSweep.chosen D.smoothPairs cs T) := by
  set s : D.State := fun c => decide (c ∈ T)
  set J := StateSweep.join (Setoid.ker D.sweepEdgeLabel) (StateSweep.chosen D.smoothPairs cs T)
  obtain ⟨hker, hpairs⟩ := (StateSweep.join_le_iff (T := J) _).1 le_rfl
  have hsm : ∀ (c : D.Crossing) (i : ZMod 4),
      D.smooth (fun _ => s c) (c, i) = D.smooth s (c, i) := fun c i => by
    rw [smooth_apply, smooth_apply]
  apply le_antisymm
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact hker ((D.edgeLabel_eq_iff _ _).2 (Or.inr rfl))
    · obtain ⟨c, i⟩ := x
      have h0 : J (c, 0) (D.smooth s (c, 0)) := by
        rw [← hsm]
        exact hpairs _ (List.mem_flatMap.2 ⟨c, hcs c, List.mem_cons_self⟩)
      have h2 : J (c, 2) (D.smooth s (c, 2)) := by
        rw [← hsm]
        exact hpairs ((c, 2), D.smooth (fun _ => s c) (c, 2))
          (List.mem_flatMap.2 ⟨c, hcs c, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      have hmem : ∀ i : ZMod 4, i = 0 ∨ i = 2 ∨
          (c, i) = D.smooth s (c, 0) ∨ (c, i) = D.smooth s (c, 2) := by
        intro i
        simp only [smooth_apply, Prod.mk.injEq, true_and]
        generalize D.oddOver c = w
        generalize s c = b
        revert i w b
        decide
      rcases hmem i with rfl | rfl | h | h
      · exact h0
      · exact h2
      · rw [h, D.smooth_involutive s]
        exact Setoid.symm' _ h0
      · rw [h, D.smooth_involutive s]
        exact Setoid.symm' _ h2
  · rw [StateSweep.join_le_iff]
    refine ⟨fun x y h => ?_, fun p hp => ?_⟩
    · rcases (D.edgeLabel_eq_iff x y).1 h with rfl | rfl
      · exact Setoid.refl' _ _
      · exact StateCircles.circleSetoid_apply_left _ _ _
    · obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
      simp only [smoothPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
      · show StateCircles.circleSetoid _ _ _ (D.smooth (fun _ => s c) _)
        rw [hsm]
        exact StateCircles.circleSetoid_apply_right _ _ _

end Diagram.PD

namespace LinkPoly

open Diagram StateSweep

/-- The Jones state sum of a diagram from a sweep over its crossings: `E` is the number of the
edges, and `steps` lists the crossings with the labels of their two smoothings and the labels
that stay in use. -/
theorem jonesAt_eq_of_sweep {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (o : D.Orientation)
    (d : R) (cs : List D.Crossing) (steps : List Step) (E : ℕ)
    (hd : (-(x : R) - ((x⁻¹ : Rˣ) : R)) * d = 1) (hnd : cs.Nodup) (hall : ∀ c, c ∈ cs)
    (hn : 0 < D.numCrossings) (hE : (Finset.univ.image D.sweepEdgeLabel).card = E)
    (hsteps : cs.map (fun c => (labelPairs D.sweepEdgeLabel (D.smoothPairs c false),
      labelPairs D.sweepEdgeLabel (D.smoothPairs c true))) = steps.map fun s => (s.1, s.2.1))
    (hkeeps : keeps [] steps = true) :
    jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        (d * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (E + D.loops) *
          sweep (x : R) d [] [([], 1)] steps) := by
  classical
  set δ : R := -(x : R) - ((x⁻¹ : Rˣ) : R) with hδ
  set e : Finset D.Crossing ≃ D.State :=
    { toFun := fun T c => decide (c ∈ T)
      invFun := fun s => Finset.univ.filter fun c => s c = true
      left_inv := fun T => by ext; simp
      right_inv := fun s => by funext c; simp }
  have hsweep : sweep (x : R) d [] [([], 1)] steps = value (x : R) d id steps := by
    rw [sweep_eq_value _ _ _ hkeeps (fun e he => ⟨id, by simp at he; simp [he, key]⟩)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact value_congr _ _ _ fun a _ b _ => by simp [ofKey]
  have hcard : Nat.card (Quotient (Setoid.ker fun a => id (D.sweepEdgeLabel a))) = E := by
    have e := Setoid.quotientKerEquivRange D.sweepEdgeLabel
    refine (Nat.card_congr e).trans ?_
    rw [← hE, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  have hne : Nonempty D.Dart := ⟨(⟨0, hn⟩, 0)⟩
  have hsum : ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
      δ ^ (D.numCircles s - 1) = d * δ ^ (E + D.loops) * value (x : R) d id steps := by
    rw [← e.sum_comp]
    have huniv : (Finset.univ : Finset (Finset D.Crossing)) = cs.toFinset.powerset := by
      ext T
      simp [Finset.subset_iff, hall]
    calc ∑ T : Finset D.Crossing, (x : R) ^ (Finset.univ.filter fun c => e T c = true).card *
          δ ^ (D.numCircles (e T) - 1)
        = ∑ T ∈ cs.toFinset.powerset, d * δ ^ D.loops * ((x : R) ^ T.card *
            δ ^ Nat.card (Quotient (join (Setoid.ker fun a => id (D.sweepEdgeLabel a))
              (chosen D.smoothPairs cs T)))) := by
          rw [huniv]
          refine Finset.sum_congr rfl fun T _ => ?_
          have h1 : (Finset.univ.filter fun c => e T c = true) = T := by ext; simp [e]
          have h2 : D.numCircles (e T) = Nat.card (Quotient (join
              (Setoid.ker fun a => id (D.sweepEdgeLabel a)) (chosen D.smoothPairs cs T))) + D.loops := by
            rw [D.numCircles_eq]
            show Nat.card (Quotient (StateCircles.circleSetoid D.edge
              (D.smooth fun c => decide (c ∈ T)))) + _ = _
            rw [D.circleSetoid_eq_join hall]
            rfl
          set c := Nat.card (Quotient (join
            (Setoid.ker fun a => id (D.sweepEdgeLabel a)) (chosen D.smoothPairs cs T)))
          have : Nonempty (Quotient (join
              (Setoid.ker fun a => id (D.sweepEdgeLabel a)) (chosen D.smoothPairs cs T))) :=
            hne.map (Quotient.mk _)
          have hc : 0 < c := Nat.card_pos
          rw [h1, h2]
          have key : δ ^ (c + D.loops - 1) = d * δ ^ D.loops * δ ^ c := by
            obtain ⟨m, hm⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
            rw [hm, show m + 1 + D.loops - 1 = m + D.loops by omega, pow_add, pow_succ]
            linear_combination (-(δ ^ m * δ ^ D.loops)) * hd
          rw [key]
          ring
      _ = d * δ ^ (E + D.loops) * value (x : R) d id steps := by
          rw [← Finset.mul_sum, sum_pow_card_join hd D.sweepEdgeLabel D.smoothPairs cs hnd steps
            hsteps id, hcard, pow_add]
          ring
  rw [jonesAt, hsweep, ← hδ, hsum]

end LinkPoly
