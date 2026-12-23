import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Basic
import Canon.Skein.Spider.TemperleyLieb

/-!
# Crossingless chord diagrams and crossingless matchings

The chord calculus of the proofs on skein algebras describes a diagram in a disc by the list of its
chords, and calls it crossingless if no two chords of the list cross.  The official crossingless
matchings are the fixed-point free involutions of the numbers below `n` without crossing pairs.
With the ends of the chords numbered along the boundary of the disc, a list of chords is
crossingless exactly if its chords are the pairs of a crossingless matching, and every crossingless
matching is that of such a list, whose chords are determined up to their directions.

## Main statements

* `Published2.Links.ChordCalculus.isCrossingless_iff_existsUnique`: the matching of a list.
* `Published2.Links.ChordCalculus.exists_isCrossingless`: the list of a matching.
* `Published2.Links.ChordCalculus.IsMatchedBy.mem_or_mem_iff`: the chords are the pairs.
-/

namespace Published2.Links.ChordCalculus

open Canon.ChordCalculus

variable {β : Type*} {n : ℕ}

/-- The chords of the list `l` join the ports `e 0, …, e (n - 1)` in pairs as the matching `m` joins
the numbers below `n`. -/
def IsMatchedBy (e : Fin n → Port β) (l : List (Port β × Port β))
    (m : Spider.CrossinglessMatching n) : Prop :=
  ∀ i, (e i, e (m.partner i)) ∈ l ∨ (e (m.partner i), e i) ∈ l

/-- In a list of chords with distinct ends an end determines its chord. -/
theorem eq_of_mem_of_mem {l : List (Port β × Port β)} (hl : (ends l).Nodup) {x y : Port β × Port β}
    (hx : x ∈ l) (hy : y ∈ l) {p : Port β} (hpx : p = x.1 ∨ p = x.2) (hpy : p = y.1 ∨ p = y.2) :
    x = y := by
  classical
  by_contra hne
  have h := (List.perm_cons_erase hx).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).2 hy)).cons x)
  have h' := (ends_perm h).nodup_iff.1 hl
  simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or] at h'
  rcases hpx with rfl | rfl <;> rcases hpy with h'' | h'' <;> simp_all

/-- The two ends of a chord in a list of chords with distinct ends are different. -/
theorem fst_ne_snd {l : List (Port β × Port β)} (hl : (ends l).Nodup) {x : Port β × Port β}
    (hx : x ∈ l) : x.1 ≠ x.2 := by
  classical
  have h' := (ends_perm (List.perm_cons_erase hx)).nodup_iff.1 hl
  simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or] at h'
  exact h'.1.1

/-- Two chords between listed ports cross if the numbers of their ends interleave. -/
theorem cross_iff {pos : β × Bool → ℕ} {e : Fin n → Port β}
    (he : StrictMono fun i => key pos (e i)) (i i' j j' : Fin n) :
    Cross pos (e i, e i') (e j, e j') ↔
      ¬((i < j ∧ j < i' ∨ i' < j ∧ j < i) ↔ (i < j' ∧ j' < i' ∨ i' < j' ∧ j' < i)) := by
  simp only [Cross, Crosses, Between, Prod.map_apply]
  have (a b : Fin n) : key pos (e a) < key pos (e b) ↔ a < b := he.lt_iff_lt
  simp only [this]

/-- The number of the other end of a chord with a listed end is determined. -/
theorem eq_of_mem_or_mem {l : List (Port β × Port β)} (hl : (ends l).Nodup) {e : Fin n → Port β}
    (he : Function.Injective e) {i j k : Fin n} (hj : (e i, e j) ∈ l ∨ (e j, e i) ∈ l)
    (hk : (e i, e k) ∈ l ∨ (e k, e i) ∈ l) : j = k := by
  apply he
  rcases hj with hj | hj <;> rcases hk with hk | hk <;>
    have := eq_of_mem_of_mem hl hj hk (p := e i) (by simp) (by simp) <;>
    have := fst_ne_snd hl hj <;> simp_all

/-- The chords of a list with a crossingless matching are the pairs of the matching, in one of their
two directions. -/
theorem IsMatchedBy.mem_or_mem_iff {l : List (Port β × Port β)} (hl : (ends l).Nodup)
    {e : Fin n → Port β} (he : Function.Injective e) {m : Spider.CrossinglessMatching n}
    (hm : IsMatchedBy e l m) (i j : Fin n) :
    (e i, e j) ∈ l ∨ (e j, e i) ∈ l ↔ m.partner i = j :=
  ⟨eq_of_mem_or_mem hl he (hm i), fun h => h ▸ hm i⟩

/-- Let `e` list the ends of the chords of `l`, which are distinct, along the boundary of the disc.
No two of the chords cross exactly if they are the pairs of an official crossingless matching, which
is then unique. -/
theorem isCrossingless_iff_existsUnique {pos : β × Bool → ℕ} {l : List (Port β × Port β)}
    (hl : (ends l).Nodup) {e : Fin n → Port β} (he : StrictMono fun i => key pos (e i))
    (hr : ∀ p, p ∈ ends l ↔ ∃ i, e i = p) :
    IsCrossingless pos l ↔ ∃! m : Spider.CrossinglessMatching n, IsMatchedBy e l m := by
  have hinj : Function.Injective e := fun i j h => he.injective (congrArg (key pos) h)
  constructor
  · intro hc
    have hex (i : Fin n) : ∃ j, (e i, e j) ∈ l ∨ (e j, e i) ∈ l := by
      obtain ⟨⟨a, b⟩, hx, hi⟩ := List.mem_flatMap.1 ((hr _).2 ⟨i, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · obtain ⟨j, rfl⟩ := (hr b).1 (List.mem_flatMap.2 ⟨_, hx, by simp⟩)
        exact ⟨j, Or.inl hx⟩
      · obtain ⟨j, rfl⟩ := (hr a).1 (List.mem_flatMap.2 ⟨_, hx, by simp⟩)
        exact ⟨j, Or.inr hx⟩
    choose f hf using hex
    have hinv (i : Fin n) : f (f i) = i := eq_of_mem_or_mem hl hinj (hf (f i)) (hf i).symm
    refine ⟨⟨f, hinv, fun i h => ?_, ?_⟩, hf, ?_⟩
    · have := hf i
      rw [h, or_self] at this
      exact fst_ne_snd hl this rfl
    · rintro i j ⟨h1, h2, h3⟩
      rcases hf i with hi | hi <;> rcases hf j with hj | hj <;>
        · have := hc _ hi _ hj
          rw [cross_iff he] at this
          omega
    · intro m hm
      ext i : 2
      exact eq_of_mem_or_mem hl hinj (hm i) (hf i)
  · rintro ⟨m, hm, -⟩ x hx y hy
    have hp (x : Port β × Port β) (hx : x ∈ l) : ∃ i, x = (e i, e (m.partner i)) := by
      obtain ⟨i, hi⟩ := (hr x.1).1 (List.mem_flatMap.2 ⟨_, hx, by simp⟩)
      obtain ⟨j, hj⟩ := (hr x.2).1 (List.mem_flatMap.2 ⟨_, hx, by simp⟩)
      have hij : x = (e i, e j) := Prod.ext hi.symm hj.symm
      refine ⟨i, ?_⟩
      rw [eq_of_mem_or_mem hl hinj (hm i) (Or.inl (hij ▸ hx)), hij]
    obtain ⟨i, rfl⟩ := hp x hx
    obtain ⟨j, rfl⟩ := hp y hy
    rw [cross_iff he]
    have hi := m.involutive i
    have hj := m.involutive j
    have h1 := m.noncrossing i j
    have h2 := m.noncrossing i (m.partner j)
    have h3 := m.noncrossing (m.partner i) j
    have h4 := m.noncrossing (m.partner i) (m.partner j)
    have h5 := m.noncrossing j i
    have h6 := m.noncrossing j (m.partner i)
    have h7 := m.noncrossing (m.partner j) i
    have h8 := m.noncrossing (m.partner j) (m.partner i)
    rw [hi] at h3 h4
    rw [hj] at h2 h4
    rw [hi] at h6 h8
    rw [hj] at h7 h8
    have e1 : i = j ↔ m.partner i = m.partner j := m.involutive.injective.eq_iff.symm
    have e2 : i = m.partner j ↔ m.partner i = j :=
      ⟨fun h => h ▸ hj, fun h => h ▸ hi.symm⟩
    omega

/-- Every official crossingless matching of the numbers below `n` is that of a list of chords, no
two of which cross, whose ends are `n` given ports. -/
theorem exists_isCrossingless {pos : β × Bool → ℕ} {e : Fin n → Port β}
    (he : StrictMono fun i => key pos (e i)) (m : Spider.CrossinglessMatching n) :
    ∃ l : List (Port β × Port β), (ends l).Nodup ∧ (∀ p, p ∈ ends l ↔ ∃ i, e i = p) ∧
      IsCrossingless pos l ∧ IsMatchedBy e l m := by
  have hinj : Function.Injective e := fun i j h => he.injective (congrArg (key pos) h)
  set l := ((List.finRange n).filter fun i => i < m.partner i).map fun i => (e i, e (m.partner i))
  have hmem (x : Port β × Port β) : x ∈ l ↔ ∃ i, i < m.partner i ∧ (e i, e (m.partner i)) = x := by
    simp [l]
  have hm : IsMatchedBy e l m := by
    intro i
    rcases lt_or_gt_of_ne (m.ne_self i) with h | h
    · exact Or.inr ((hmem _).2 ⟨_, by rwa [m.involutive], by rw [m.involutive]⟩)
    · exact Or.inl ((hmem _).2 ⟨_, h, rfl⟩)
  have hr (p : Port β) : p ∈ ends l ↔ ∃ i, e i = p := by
    simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨i, -, rfl⟩ := (hmem x).1 hx
      exact hp.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩
    · rintro ⟨i, rfl⟩
      exact (hm i).elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
  have hl : (ends l).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := (hmem x).1 hx
      simpa using fun h => m.ne_self i (hinj h).symm
    · refine List.pairwise_map.2 (((List.nodup_finRange n).filter _).imp_of_mem ?_)
      intro i j hi hj hij
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi hj
      have h1 : m.partner i ≠ m.partner j := m.involutive.injective.ne hij
      have h2 : i ≠ m.partner j := fun h => by rw [h, m.involutive] at hi; exact hi.asymm hj
      have h3 : m.partner i ≠ j := fun h => by rw [← h, m.involutive] at hj; exact hj.asymm hi
      simp [Function.onFun, hinj.eq_iff, hij.symm, h1.symm, h2.symm, h3.symm]
  refine ⟨l, hl, hr, (isCrossingless_iff_existsUnique hl he hr).2 ⟨m, hm, fun m' hm' => ?_⟩, hm⟩
  ext i : 2
  exact eq_of_mem_or_mem hl hinj (hm' i) (hm i)

end Published2.Links.ChordCalculus
