/-
The components of the undotted tangle of a Kirby diagram, an invariant of 2-deformations.
-/
import Canon.FurtherTheory.AdmissibleTangle
import Mathlib.Data.List.Basic

/-!
# Labels of arcs

A labelling gives one label to each undotted component; dotted unknots and crossings pass it on.
The relation between the labels of the two rows of ends tells which ends an arc joins, and is
unchanged by 2-deformations.  So admissibility is unchanged by them too.
-/

open Kirby KirbyDiagram

namespace FurtherTheory.KirbyArcs

variable {α : Type*}

/-- Labels are given on all the ends. -/
theorem arcLabels_length {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {x y : List α}, arcLabels f x y → x.length = a ∧ y.length = b := by
  induction f with
  | id a => rintro x y ⟨rfl, h⟩; exact ⟨h, h⟩
  | comp f g hf hg => rintro x y ⟨z, h, h'⟩; exact ⟨(hf h).1, (hg h').2⟩
  | tensor f g hf hg =>
    rintro x y ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h'⟩
    simp [(hf h).1, (hf h).2, (hg h').1, (hg h').2]
  | crossing a b => rintro x y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]
  | crossingInv a b => rintro x y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]
  | cup => rintro x y ⟨rfl, c, rfl⟩; simp
  | cap => rintro x y ⟨rfl, c, rfl⟩; simp
  | ring n => rintro x y ⟨rfl, h⟩; exact ⟨h, h⟩

/-- One label on all the ends always extends. -/
theorem arcLabels_replicate (c : α) {a b : ℕ} (f : KirbyDiagram a b) :
    arcLabels f (List.replicate a c) (List.replicate b c) := by
  induction f with
  | id a => exact ⟨rfl, List.length_replicate⟩
  | comp f g hf hg => exact ⟨_, hf, hg⟩
  | tensor f g hf hg =>
    exact ⟨_, _, _, _, List.replicate_append_replicate.symm, List.replicate_append_replicate.symm,
      hf, hg⟩
  | crossing a b =>
    exact ⟨_, _, List.length_replicate, List.length_replicate, List.replicate_append_replicate.symm,
      List.replicate_append_replicate.symm⟩
  | crossingInv a b =>
    exact ⟨_, _, List.length_replicate, List.length_replicate, List.replicate_append_replicate.symm,
      List.replicate_append_replicate.symm⟩
  | cup => exact ⟨rfl, c, rfl⟩
  | cap => exact ⟨rfl, c, rfl⟩
  | ring n => exact ⟨rfl, List.length_replicate⟩

theorem arcLabels_strands_comp {a a' b : ℕ} (h : a = a') (f : KirbyDiagram a' b)
    (x y : List α) : arcLabels ((strands h).comp f) x y ↔ arcLabels f x y := by
  subst h
  exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨x, ⟨rfl, (arcLabels_length h).1⟩, h⟩⟩

theorem arcLabels_comp_strands {a b b' : ℕ} (f : KirbyDiagram a b) (h : b = b')
    (x y : List α) : arcLabels (f.comp (strands h)) x y ↔ arcLabels f x y := by
  subst h
  exact ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨y, h, rfl, (arcLabels_length h).2⟩⟩

/-- Nested maxima join mirrored labels. -/
theorem arcLabels_nestedCap : ∀ (n : ℕ) (x y : List α),
    arcLabels (nestedCap n) x y ↔ y = [] ∧ ∃ u, u.length = n ∧ x = u ++ u.reverse
  | 0, x, y => by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl⟩
  | n + 1, x, y => by
    rw [nestedCap, arcLabels_strands_comp]
    constructor
    · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨p, q, p', q', rfl, rfl, ⟨rfl, hp⟩, ⟨rfl, c, rfl⟩⟩,
        ⟨rfl, hx₂⟩⟩, h⟩
      obtain ⟨rfl, u, hu, e⟩ := (arcLabels_nestedCap n _ y).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hp.trans hu.symm)
      exact ⟨rfl, p ++ [c], by simp [hp], by simp⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      refine ⟨w ++ w.reverse, ⟨w ++ [c, c], w.reverse, w, w.reverse, by simp, rfl,
        ⟨w, [c, c], w, [], rfl, by simp, ⟨rfl, hu⟩, rfl, c, rfl⟩, rfl, by simp [hu]⟩,
        (arcLabels_nestedCap n _ _).2 ⟨rfl, w, hu, rfl⟩⟩

/-- Nested minima join mirrored labels. -/
theorem arcLabels_nestedCup : ∀ (n : ℕ) (x y : List α),
    arcLabels (nestedCup n) x y ↔ x = [] ∧ ∃ u, u.length = n ∧ y = u ++ u.reverse
  | 0, x, y => by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl⟩
  | n + 1, x, y => by
    rw [nestedCup, arcLabels_comp_strands]
    constructor
    · rintro ⟨z, h, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨p, q, p', q', rfl, rfl, ⟨rfl, hp⟩,
        ⟨rfl, c, rfl⟩⟩, ⟨rfl, hx₂⟩⟩⟩
      obtain ⟨rfl, u, hu, e⟩ := (arcLabels_nestedCup n x _).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hp.trans hu.symm)
      exact ⟨rfl, p ++ [c], by simp [hp], by simp⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      exact ⟨w ++ w.reverse, (arcLabels_nestedCup n _ _).2 ⟨rfl, w, hu, rfl⟩,
        w, w.reverse, w ++ [c, c], w.reverse, rfl, by simp,
        ⟨w, [], w, [c, c], by simp, rfl, ⟨rfl, hu⟩, rfl, c, rfl⟩, rfl, by simp [hu]⟩

/-- Bands of strands that cross exchange their labels. -/
theorem arcLabels_bundleCrossing (s : Bool) (a b : ℕ) (x y : List α) :
    arcLabels (bundleCrossing s a b) x y ↔
      ∃ u v, u.length = a ∧ v.length = b ∧ x = u ++ v ∧ y = v ++ u := by
  cases s with
  | true => exact Iff.rfl
  | false =>
    exact ⟨fun ⟨u, v, hu, hv, e, e'⟩ => ⟨v, u, hv, hu, e, e'⟩,
      fun ⟨u, v, hu, hv, e, e'⟩ => ⟨v, u, hv, hu, e, e'⟩⟩

/-- A curl of a band keeps the labels. -/
theorem arcLabels_bundleKink (s : Bool) (k : ℕ) (x y : List α) :
    arcLabels (bundleKink s k) x y ↔ x.length = k ∧ y = x := by
  rw [bundleKink]
  constructor
  · rintro ⟨z, h, w, h', h''⟩
    rw [arcLabels_comp_strands] at h
    obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, hx₁⟩, hcup⟩ := h
    obtain ⟨rfl, u, hu, rfl⟩ := (arcLabels_nestedCup k _ _).1 hcup
    rw [arcLabels_strands_comp] at h''
    obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, ⟨rfl, ha₁⟩, hcap⟩ := h''
    obtain ⟨rfl, w, hw, rfl⟩ := (arcLabels_nestedCap k _ _).1 hcap
    obtain ⟨c₁, c₂, d₁, d₂, e₁, e₂, h', ⟨rfl, hc₂⟩⟩ := h'
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := (arcLabels_bundleCrossing s k k _ _).1 h'
    simp only [List.append_nil]
    refine ⟨hx₁, ?_⟩
    rw [← List.append_assoc] at e₁ e₂
    obtain ⟨e₀, rfl⟩ := List.append_inj' e₁ (by simp [hu, hc₂])
    obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hx₁.trans hp.symm)
    obtain ⟨e₂, e₃⟩ := List.append_inj e₂ (by simp [ha₁, hw, hp, hq])
    obtain rfl := List.reverse_inj.1 e₃
    exact (List.append_inj e₂ (by simp [ha₁, hq])).1.trans
      (List.append_inj e₂ (by simp [ha₁, hq])).2
  · rintro ⟨h, rfl⟩
    exact ⟨y ++ y ++ y.reverse, (arcLabels_comp_strands _ _ _ _).2
        ⟨y, [], y, _, by simp, List.append_assoc _ _ _, ⟨rfl, h⟩,
          (arcLabels_nestedCup k _ _).2 ⟨rfl, y, h, rfl⟩⟩,
      y ++ y ++ y.reverse,
      ⟨_, _, _, _, rfl, rfl, (arcLabels_bundleCrossing s k k _ _).2 ⟨y, y, h, h, rfl, rfl⟩, rfl,
        by simp [h]⟩,
      (arcLabels_strands_comp _ _ _ _).2
        ⟨_, _, _, [], List.append_assoc _ _ _, by simp, ⟨rfl, h⟩,
          (arcLabels_nestedCap k _ _).2 ⟨rfl, y, h, rfl⟩⟩⟩

/-- The labels on the ends beside a distinguished strand. -/
def strandLabels : {l r l' r' : ℕ} → MarkedStrand l r l' r' →
    List α → List α → List α → List α → Prop
  | _, _, _, _, MarkedStrand.side f g => fun x y x' y' =>
      arcLabels f x x' ∧ arcLabels g y y'
  | _, _, _, _, MarkedStrand.comp S T => fun x y x' y' =>
      ∃ m n, strandLabels S x y m n ∧ strandLabels T m n x' y'
  | _, _, _, _, MarkedStrand.passRight l r _ => fun x y x' y' =>
      x.length = l ∧ ∃ c, y'.length = r ∧ y = c :: y' ∧ x' = x ++ [c]
  | _, _, _, _, MarkedStrand.passLeft l r _ => fun x y x' y' =>
      x'.length = l ∧ ∃ c, y.length = r ∧ x = x' ++ [c] ∧ y' = c :: y
  | _, _, _, _, MarkedStrand.kink l r _ => fun x y x' y' =>
      x.length = l ∧ y.length = r ∧ x' = x ∧ y' = y
  | _, _, _, _, MarkedStrand.ring l i j r => fun x y x' y' =>
      x.length = l + i ∧ y.length = j + r ∧ x' = x ∧ y' = y

/-- Labels beside a distinguished strand are given on all the ends. -/
theorem strandLabels_length {l r l' r' : ℕ} {T : MarkedStrand l r l' r'} :
    ∀ {x y x' y' : List α}, strandLabels T x y x' y' →
      x.length = l ∧ y.length = r ∧ x'.length = l' ∧ y'.length = r' := by
  induction T with
  | side f g =>
    rintro x y x' y' ⟨hf, hg⟩
    exact ⟨(arcLabels_length hf).1, (arcLabels_length hg).1,
      (arcLabels_length hf).2, (arcLabels_length hg).2⟩
  | comp S T hS hT =>
    rintro x y x' y' ⟨m, n, h, h'⟩
    exact ⟨(hS h).1, (hS h).2.1, (hT h').2.2⟩
  | passRight l r o => rintro x y x' y' ⟨h, c, h', rfl, rfl⟩; simp [h, h']
  | passLeft l r o => rintro x y x' y' ⟨h, c, h', rfl, rfl⟩; simp [h, h']
  | kink l r s => rintro x y x' y' ⟨h, h', rfl, rfl⟩; exact ⟨h, h', h, h'⟩
  | ring l i j r => rintro x y x' y' ⟨h, h', rfl, rfl⟩; exact ⟨h, h', h, h'⟩

/-- The parallel copies of a distinguished strand keep their labels. -/
theorem strandLabels_realize (k : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∀ X Y : List α, arcLabels (MarkedStrand.realize k T) X Y ↔
      ∃ x v y x' y', v.length = k ∧ X = x ++ v ++ y ∧ Y = x' ++ v ++ y' ∧
        strandLabels T x y x' y' := by
  induction T with
  | side f g =>
    intro X Y
    constructor
    · rintro ⟨p, y, p', y', rfl, rfl, ⟨x, v, x', v', rfl, rfl, hf, ⟨rfl, hv⟩⟩, hg⟩
      exact ⟨x, v, y, x', y', hv, rfl, rfl, hf, hg⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hf, hg⟩
      exact ⟨x ++ v, y, x' ++ v, y', rfl, rfl, ⟨x, v, x', v, rfl, rfl, hf, rfl, hv⟩, hg⟩
  | comp S T hS hT =>
    intro X Y
    constructor
    · rintro ⟨z, h, h'⟩
      obtain ⟨x, v, y, m, n, hv, rfl, rfl, hs⟩ := (hS _ _).1 h
      obtain ⟨m', v', n', x', y', hv', e, rfl, ht⟩ := (hT _ _).1 h'
      obtain ⟨e₀, rfl⟩ := List.append_inj' e
        ((strandLabels_length hs).2.2.2.trans (strandLabels_length ht).2.1.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj' e₀ (hv.trans hv'.symm)
      exact ⟨x, v, y, x', y', hv, rfl, rfl, m, n, hs, ht⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, m, n, h, h'⟩
      exact ⟨m ++ v ++ n, (hS _ _).2 ⟨x, v, y, m, n, hv, rfl, rfl, h⟩,
        (hT _ _).2 ⟨m, v, n, x', y', hv, rfl, rfl, h'⟩⟩
  | passRight l r o =>
    intro X Y
    rw [MarkedStrand.realize, arcLabels_comp_strands, arcLabels_strands_comp]
    constructor
    · rintro ⟨p, y', p', y'', rfl, rfl, ⟨x, q, x'', q', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', hv, by simp, by simp, hx, c, hy, rfl, rfl⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', hv, by simp, by simp, hx, c, hy, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, c, hy, rfl, rfl⟩
      refine ⟨x ++ (v ++ [c]), y', x ++ ([c] ++ v), y', by simp, by simp,
        ⟨x, _, x, _, rfl, rfl, ⟨rfl, hx⟩, ?_⟩, rfl, hy⟩
      cases o with
      | true => exact ⟨v, [c], hv, rfl, rfl, rfl⟩
      | false => exact ⟨[c], v, rfl, hv, rfl, rfl⟩
  | passLeft l r o =>
    intro X Y
    rw [MarkedStrand.realize, arcLabels_comp_strands, arcLabels_strands_comp]
    constructor
    · rintro ⟨p, y, p', y'', rfl, rfl, ⟨x', q, x'', q', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, hv, by simp, by simp, hx, c, hy, rfl, rfl⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, hv, by simp, by simp, hx, c, hy, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, c, hy, rfl, rfl⟩
      refine ⟨x' ++ ([c] ++ v), y, x' ++ (v ++ [c]), y, by simp, by simp,
        ⟨x', _, x', _, rfl, rfl, ⟨rfl, hx⟩, ?_⟩, rfl, hy⟩
      cases o with
      | true => exact ⟨v, [c], hv, rfl, rfl, rfl⟩
      | false => exact ⟨[c], v, rfl, hv, rfl, rfl⟩
  | kink l r s =>
    intro X Y
    constructor
    · rintro ⟨p, y, p', y', rfl, rfl, ⟨x, v, x', v', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      obtain ⟨hv, rfl⟩ := (arcLabels_bundleKink s k v v').1 h
      exact ⟨_, _, y, _, y, hv, rfl, rfl, hx, hy, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, hy, rfl, rfl⟩
      exact ⟨x' ++ v, y', x' ++ v, y', rfl, rfl,
        ⟨x', v, x', v, rfl, rfl, ⟨rfl, hx⟩, (arcLabels_bundleKink s k v _).2 ⟨hv, rfl⟩⟩, rfl, hy⟩
  | ring l i j r =>
    intro X Y
    rw [MarkedStrand.realize, arcLabels_comp_strands, arcLabels_strands_comp]
    constructor
    · rintro ⟨p, w, p', w', rfl, rfl, ⟨u, q, u', q', rfl, rfl, ⟨rfl, hu⟩, rfl, hq⟩, ⟨rfl, hw⟩⟩
      obtain ⟨m, v, n, rfl, hm, hv, hn⟩ : ∃ m v n, q = m ++ v ++ n ∧ m.length = i ∧
          v.length = k ∧ n.length = j :=
        ⟨q.take i, (q.drop i).take k, (q.drop i).drop k,
          by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
          by simp; omega,
          by simp; omega, by simp; omega⟩
      exact ⟨u ++ m, v, n ++ w, u ++ m, n ++ w, hv, by simp, by simp, by simp [hu, hm],
        by simp [hn, hw], rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, hy, rfl, rfl⟩
      obtain ⟨u, m, rfl, hu, hm⟩ : ∃ u m, x' = u ++ m ∧ u.length = l ∧ m.length = i :=
        ⟨x'.take l, x'.drop l, by simp, by simp [hx], by simp [hx]⟩
      obtain ⟨n, w, rfl, hn, hw⟩ : ∃ n w, y' = n ++ w ∧ n.length = j ∧ w.length = r :=
        ⟨y'.take j, y'.drop j, by simp, by simp [hy], by simp [hy]⟩
      exact ⟨u ++ (m ++ v ++ n), w, u ++ (m ++ v ++ n), w, by simp, by simp,
        ⟨u, _, u, _, rfl, rfl, ⟨rfl, hu⟩, rfl, by simp [hm, hv, hn]; omega⟩, rfl, hw⟩


/-- A closed marked component takes any label. -/
theorem arcLabels_closure [Inhabited α] {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (x y : List α) :
    arcLabels T.closure x y ↔ strandLabels T x [] y [] := by
  constructor
  · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, hx⟩, rfl, c, rfl⟩,
      w, ⟨a, r, a', r', ea, rfl, hT, rfl, hr⟩,
      ⟨b, b₂, b', b₂', eb, rfl, ⟨rfl, hb⟩, rfl, c', rfl⟩⟩
    obtain ⟨e, rfl⟩ := List.append_inj' (s₁ := x₁ ++ [c]) (t₁ := [c])
      ((List.append_assoc _ _ _).trans ea) (by simp [hr])
    obtain ⟨p, v, q, p', q', hv, rfl, rfl, h⟩ := (strandLabels_realize 1 T _ _).1 hT
    obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.2.2
    simp only [List.append_nil] at e ⊢
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    have e₂ : (p' ++ [v₀]) ++ [c] = (b ++ [c']) ++ [c'] := by simpa using eb
    obtain ⟨rfl, -⟩ := List.append_inj' (List.append_inj' e₂ rfl).1 rfl
    exact h
  · intro h
    obtain ⟨hx, -, hy, -⟩ := strandLabels_length h
    exact ⟨x ++ [default, default], ⟨x, [], x, _, by simp, rfl, ⟨rfl, hx⟩, rfl, _, rfl⟩,
      y ++ [default, default], ⟨x ++ [default], [default], y ++ [default], [default], by simp,
        by simp, (strandLabels_realize 1 T _ _).2
          ⟨x, [default], [], y, [], rfl, by simp, by simp, h⟩,
        rfl, rfl⟩, ⟨y, _, y, [], rfl, by simp, ⟨rfl, hy⟩, rfl, _, rfl⟩⟩

/-- A closed component with a dotted unknot of its own takes any label. -/
theorem arcLabels_ringedClosure [Inhabited α] {l l' : ℕ} (T : MarkedStrand l 0 l' 0)
    (x y : List α) : arcLabels T.ringedClosure x y ↔ arcLabels (T.realize 0) x y := by
  refine (show arcLabels T.ringedClosure x y ↔ arcLabels T.closure x y from ?_).trans
    ((arcLabels_closure T x y).trans ?_)
  · simp only [MarkedStrand.ringedClosure, MarkedStrand.closure, arcLabels]
  · rw [strandLabels_realize 0]
    constructor
    · intro h
      exact ⟨x, [], [], y, [], rfl, by simp, by simp, h⟩
    · rintro ⟨p, v, q, p', q', hv, rfl, rfl, h⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hv
      obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.1
      obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.2.2
      simpa using h

/-- A strand slid over a closed component keeps its ends. -/
theorem arcLabels_slid [Inhabited α] {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (x y : List α) :
    arcLabels T.slid x y ↔ arcLabels (T.closure.tensor (KirbyDiagram.id 1)) x y := by
  constructor
  · rintro ⟨z, ⟨p, s, p', s', rfl, rfl, ⟨x₀, e, y₀, u₀, rfl, rfl, ⟨rfl, hx⟩, hcup⟩, rfl, hs⟩,
      w, h₁, h₂⟩
    obtain ⟨rfl, u, hu, rfl⟩ := (arcLabels_nestedCup 2 _ _).1 hcup
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hu
    obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hs
    rw [arcLabels_strands_comp] at h₁ h₂
    obtain ⟨a, r, a', r', ea, rfl, hT, ⟨m₁, n₁, m₁', n₁', rfl, rfl, ⟨rfl, hm⟩,
      z', ⟨rfl, c, rfl⟩, -, c', rfl⟩⟩ := h₁
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 hm
    obtain ⟨b, b₂, b', b₂', eb, rfl, ⟨g, d, g', d', rfl, rfl, ⟨rfl, hg⟩, hcap⟩, rfl, hb₂⟩ := h₂
    obtain ⟨rfl, w, hw, rfl⟩ := (arcLabels_nestedCap 2 _ _).1 hcap
    obtain ⟨b₁, b₃, rfl⟩ := List.length_eq_two.1 hw
    obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 hb₂
    obtain ⟨q, v, r₀, q', r₁, hv, rfl, rfl, h⟩ := (strandLabels_realize 2 T _ _).1 hT
    obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (strandLabels_length h).2.2.2
    obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.1 hv
    have e₁ : (x₀ ++ [a₁, a₂]) ++ [a₂, a₁, s₀] = (q ++ [v₁, v₂]) ++ [m, c, c] := by
      simpa using ea
    obtain ⟨e₁, e₁'⟩ := List.append_inj' e₁ rfl
    obtain ⟨rfl, e₁''⟩ := List.append_inj' e₁ rfl
    have e₂ : (q' ++ [v₁, v₂]) ++ [m, c', c'] = (g ++ [b₁, b₃]) ++ [b₃, b₁, t₀] := by
      simpa using eb
    obtain ⟨e₂, e₂'⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, e₂''⟩ := List.append_inj' e₂ rfl
    simp only [List.cons.injEq, and_true] at e₁' e₁'' e₂' e₂''
    obtain ⟨rfl, rfl, rfl⟩ := e₁'
    obtain ⟨rfl, rfl⟩ := e₁''
    obtain ⟨-, rfl, rfl⟩ := e₂'
    obtain ⟨rfl, -⟩ := e₂''
    exact ⟨x₀, [s₀], _, [s₀], by simp, by simp, (arcLabels_closure T _ _).2 h, rfl, rfl⟩
  · rintro ⟨x₀, s, y₀, s', rfl, rfl, h, rfl, hs⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hs
    have h := (arcLabels_closure T _ _).1 h
    obtain ⟨hx, -, hy, -⟩ := strandLabels_length h
    refine ⟨x₀ ++ [t, t, t, t] ++ [t], ⟨x₀, [t], x₀ ++ [t, t, t, t], [t], rfl, rfl,
        ⟨x₀, [], x₀, _, by simp, rfl, ⟨rfl, hx⟩,
          (arcLabels_nestedCup 2 _ _).2 ⟨rfl, [t, t], rfl, rfl⟩⟩, rfl, rfl⟩,
      y₀ ++ [t, t] ++ ([t] ++ [t, t]),
      (arcLabels_strands_comp _ _ _ _).2 ⟨x₀ ++ [t, t], [t] ++ [t, t], y₀ ++ [t, t], _, by simp,
        rfl, (strandLabels_realize 2 T _ _).2 ⟨x₀, [t, t], [], y₀, [], rfl, by simp, by simp, h⟩,
        ⟨[t], [t, t], [t], [t, t], rfl, rfl, ⟨rfl, rfl⟩, [], ⟨rfl, t, rfl⟩, rfl, t, rfl⟩⟩,
      (arcLabels_strands_comp _ _ _ _).2 ⟨y₀ ++ [t, t, t, t], [t], y₀, [t], by simp, rfl,
        ⟨y₀, _, y₀, [], rfl, by simp, ⟨rfl, hy⟩,
          (arcLabels_nestedCap 2 _ _).2 ⟨rfl, [t, t], rfl, rfl⟩⟩, rfl, rfl⟩⟩

/-- Every diagram passes a dotted unknot around all its ends. -/
theorem arcLabels_ring_comp {m n : ℕ} (f : KirbyDiagram m n) (x y : List α) :
    arcLabels ((ring m).comp f) x y ↔ arcLabels (f.comp (ring n)) x y :=
  ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => ⟨y, h, rfl, (arcLabels_length h).2⟩,
    fun ⟨_, h, rfl, _⟩ => ⟨x, ⟨rfl, (arcLabels_length h).1⟩, h⟩⟩

/-- The labels are unchanged by 2-deformations. -/
theorem arcLabels_iff [Inhabited α] {a b : ℕ} {f g : KirbyDiagram a b}
    (h : TwoDeformation f g) : ∀ x y : List α, arcLabels f x y ↔ arcLabels g x y := by
  induction h with
  | refl f => exact fun _ _ => Iff.rfl
  | symm _ ih => exact fun x y => (ih x y).symm
  | trans _ _ ih ih' => exact fun x y => (ih x y).trans (ih' x y)
  | comp_congr _ _ ih ih' =>
    exact fun x y => exists_congr fun z => and_congr (ih x z) (ih' z y)
  | tensor_congr _ _ ih ih' =>
    exact fun x y => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _) (ih' _ _)))
  | id_comp f =>
    exact fun x y =>
      ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨x, ⟨rfl, (arcLabels_length h).1⟩, h⟩⟩
  | comp_id f =>
    exact fun x y =>
      ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨y, h, rfl, (arcLabels_length h).2⟩⟩
  | assoc f g h =>
    exact fun x y => ⟨fun ⟨z, ⟨w, h₁, h₂⟩, h₃⟩ => ⟨w, h₁, z, h₂, h₃⟩,
      fun ⟨w, h₁, z, h₂, h₃⟩ => ⟨z, ⟨w, h₁, h₂⟩, h₃⟩⟩
  | tensor_id a b =>
    intro x y
    constructor
    · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩
      exact ⟨rfl, by simp [h₁, h₂]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨x.take a, x.drop a, x.take a, x.drop a, (List.take_append_drop ..).symm,
        (List.take_append_drop ..).symm, ⟨rfl, by simp [h]⟩, rfl, by simp [h]⟩
  | tensor_comp f g f' g' =>
    intro x y
    constructor
    · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨z₁, h₁, k₁⟩, z₂, h₂, k₂⟩
      exact ⟨z₁ ++ z₂, ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, _, _, _, _, rfl, rfl, k₁, k₂⟩
    · rintro ⟨z, ⟨x₁, x₂, z₁, z₂, rfl, rfl, h₁, h₂⟩, w₁, w₂, y₁, y₂, e, rfl, k₁, k₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e
        ((arcLabels_length h₁).2.trans (arcLabels_length k₁).1.symm)
      exact ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨z₁, h₁, k₁⟩, z₂, h₂, k₂⟩
  | tensor_assoc f g h =>
    intro x y
    rw [arcLabels_comp_strands, arcLabels_strands_comp]
    constructor
    · rintro ⟨p, x₃, q, y₃, rfl, rfl, ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩, h₃⟩
      exact ⟨x₁, x₂ ++ x₃, y₁, y₂ ++ y₃, by simp, by simp, h₁, x₂, x₃, y₂, y₃, rfl, rfl, h₂, h₃⟩
    · rintro ⟨x₁, p, y₁, q, rfl, rfl, h₁, x₂, x₃, y₂, y₃, rfl, rfl, h₂, h₃⟩
      exact ⟨x₁ ++ x₂, x₃, y₁ ++ y₂, y₃, by simp, by simp, ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, h₃⟩
  | zero_tensor f =>
    intro x y
    rw [arcLabels_comp_strands, arcLabels_strands_comp]
    constructor
    · rintro ⟨p, x₂, q, y₂, rfl, rfl, ⟨rfl, hp⟩, h⟩
      simpa [List.eq_nil_of_length_eq_zero hp] using h
    · exact fun h => ⟨[], x, [], y, rfl, rfl, ⟨rfl, rfl⟩, h⟩
  | tensor_zero f =>
    intro x y
    constructor
    · rintro ⟨x₁, p, y₁, q, rfl, rfl, h, rfl, hp⟩
      simpa [List.eq_nil_of_length_eq_zero hp] using h
    · exact fun h => ⟨x, [], y, [], by simp, by simp, h, rfl, rfl⟩
  | crossing_inv a b =>
    intro x y
    constructor
    · rintro ⟨z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj' e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨x.drop a ++ x.take a,
        ⟨x.take a, x.drop a, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl⟩,
        x.take a, x.drop a, by simp [h], by simp [h], rfl, (List.take_append_drop ..).symm⟩
  | inv_crossing a b =>
    intro x y
    constructor
    · rintro ⟨z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv, Nat.add_comm]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨x.drop b ++ x.take b,
        ⟨x.drop b, x.take b, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl⟩,
        x.drop b, x.take b, by simp [h], by simp [h], rfl, (List.take_append_drop ..).symm⟩
  | crossing_natural f g =>
    intro x y
    constructor
    · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩, u, v, hu, hv, e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((arcLabels_length h₁).2.trans hu.symm)
      exact ⟨x₂ ++ x₁, ⟨x₁, x₂, (arcLabels_length h₁).1, (arcLabels_length h₂).1, rfl, rfl⟩,
        _, _, _, _, rfl, rfl, h₂, h₁⟩
    · rintro ⟨z, ⟨u, v, hu, hv, rfl, rfl⟩, x₁, x₂, y₁, y₂, e, rfl, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hv.trans (arcLabels_length h₁).1.symm)
      exact ⟨y₂ ++ y₁, ⟨u, v, y₂, y₁, rfl, rfl, h₂, h₁⟩,
        y₂, y₁, (arcLabels_length h₂).2, (arcLabels_length h₁).2, rfl, rfl⟩
  | crossing_add_right a b c =>
    intro x y
    rw [arcLabels_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = b ∧ v₂.length = c :=
        ⟨v.take b, v.drop b, by simp, by simp [hv], by simp [hv]⟩
      refine ⟨v₁ ++ u ++ v₂, ⟨u ++ v₁, v₂, v₁ ++ u, v₂, by simp, rfl,
          ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩, (arcLabels_strands_comp _ _ _ _).2 ?_⟩
      rw [arcLabels_comp_strands]
      exact ⟨v₁, u ++ v₂, v₁, v₂ ++ u, by simp, by simp, ⟨rfl, hv₁⟩, u, v₂, hu, hv₂, rfl, rfl⟩
    · rintro ⟨z, ⟨p, v₂, p', v₂', rfl, rfl, ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩, h⟩
      rw [arcLabels_strands_comp, arcLabels_comp_strands] at h
      obtain ⟨q, r, q', r', e, rfl, ⟨rfl, hq⟩, u', v', hu', hv', rfl, rfl⟩ := h
      rw [List.append_assoc] at e
      obtain ⟨rfl, e₁⟩ := List.append_inj e (hv₁.trans hq.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hu.trans hu'.symm)
      exact ⟨u, v₁ ++ v₂, hu, by simp [hv₁, hv₂], by simp, by simp⟩
  | crossing_add_left a b c =>
    intro x y
    rw [arcLabels_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ : ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.length = a ∧ u₂.length = b :=
        ⟨u.take a, u.drop a, by simp, by simp [hu], by simp [hu]⟩
      refine ⟨u₁ ++ (v ++ u₂), ⟨u₁, u₂ ++ v, u₁, _, by simp, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv,
          rfl, rfl⟩, (arcLabels_strands_comp _ _ _ _).2 ?_⟩
      rw [arcLabels_comp_strands]
      exact ⟨u₁ ++ v, u₂, v ++ u₁, u₂, by simp, by simp, ⟨u₁, v, hu₁, hv, rfl, rfl⟩, rfl, hu₂⟩
    · rintro ⟨z, ⟨u₁, p, u₁', p', rfl, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv, rfl, rfl⟩, h⟩
      rw [arcLabels_strands_comp, arcLabels_comp_strands] at h
      obtain ⟨q, r, q', r', e, rfl, ⟨p', v', hp, hv', rfl, rfl⟩, rfl, hr⟩ := h
      rw [← List.append_assoc] at e
      obtain ⟨e₀, rfl⟩ := List.append_inj' e (hu₂.trans hr.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hu₁.trans hp.symm)
      exact ⟨u₁ ++ u₂, v, by simp [hu₁, hu₂], hv, by simp, by simp⟩
  | zigzag_left =>
    intro x y
    constructor
    · rintro ⟨z, ⟨a, v, u, v', rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hv⟩,
        p, q, p', q', e, rfl, ⟨rfl, hp⟩, rfl, c', rfl⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p₀, rfl⟩ := List.length_eq_one_iff.1 hp
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp, rfl⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, c, c], ⟨[], [c], [c, c], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩,
        [c], [c, c], [c], [], rfl, rfl, ⟨rfl, rfl⟩, rfl, c, rfl⟩
  | zigzag_right =>
    intro x y
    constructor
    · rintro ⟨z, ⟨v, a, v', u, rfl, rfl, ⟨rfl, hv⟩, rfl, c, rfl⟩,
        p, q, p', q', e, rfl, ⟨rfl, c', rfl⟩, rfl, hq⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨q₀, rfl⟩ := List.length_eq_one_iff.1 hq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp, rfl⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, c, c], ⟨[c], [], [c], [c, c], rfl, rfl, ⟨rfl, rfl⟩, rfl, c, rfl⟩,
        [c, c], [c], [], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩
  | kink_side =>
    intro x y
    rw [arcLabels_bundleKink]
    constructor
    · rintro ⟨hx, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hx
      exact ⟨[c, c, c], ⟨[], [c], [c, c], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩,
        [c, c, c], ⟨[c], [c, c], [c], [c, c], rfl, rfl, ⟨rfl, rfl⟩, [c], [c], rfl, rfl, rfl, rfl⟩,
        [c, c], [c], [], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩
    · rintro ⟨z, ⟨a, v, u, v', rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hv⟩,
        w, ⟨p, q, p', q', e, rfl, ⟨rfl, hp⟩, u, t, hu, ht, rfl, rfl⟩,
        r, s, r', s', e', rfl, ⟨rfl, c', rfl⟩, rfl, hs⟩
      obtain ⟨x₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p₀, rfl⟩ := List.length_eq_one_iff.1 hp
      obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨w₀, rfl⟩ := List.length_eq_one_iff.1 ht
      obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hs
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨rfl, rfl, rfl⟩ := e'
      simp
  | ring_crossing a b => exact arcLabels_ring_comp _
  | ring_turn n =>
    intro x y
    constructor
    · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩, hc⟩
      exact ⟨_, ⟨x₁, x₂, x₁, x₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩, hc⟩
    · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩, hc⟩
      exact ⟨_, ⟨x₁, x₂, x₁, x₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩, hc⟩
  | ring_push_cap a b => exact arcLabels_ring_comp _
  | ring_push_cup a b => exact fun x y => (arcLabels_ring_comp _ x y).symm
  | cancel_pair T => exact arcLabels_ringedClosure T
  | slide T => exact fun x y => (arcLabels_slid T x y).symm

theorem Paired.length_eq : ∀ {s : ℕ} {x : List α}, Paired s x → x.length = 2 * s
  | 0, x, h => by simp [show x = [] from h]
  | s + 1, x, ⟨x', c, e, h⟩ => by simp [e, h.length_eq, Nat.mul_add]

theorem paired_replicate (c : α) : ∀ s : ℕ, Paired s (List.replicate (2 * s) c)
  | 0 => rfl
  | s + 1 => ⟨_, c, by rw [show [c, c] = List.replicate 2 c from rfl,
      List.replicate_append_replicate, Nat.mul_add], paired_replicate c s⟩

theorem paired_append {s : ℕ} {x : List α} (hx : Paired s x) :
    ∀ {t : ℕ} {y : List α}, Paired t y → Paired (s + t) (x ++ y)
  | 0, y, h => by simpa [show y = [] from h] using hx
  | t + 1, y, ⟨y', c, e, h⟩ => ⟨x ++ y', c, by rw [e, List.append_assoc], paired_append hx h⟩

theorem Paired.exists_append {s : ℕ} : ∀ {t : ℕ} {z : List α}, Paired (s + t) z →
    ∃ x y, z = x ++ y ∧ Paired s x ∧ Paired t y
  | 0, z, h => ⟨z, [], by simp, h, rfl⟩
  | t + 1, z, ⟨z', c, e, h⟩ => by
    obtain ⟨x, y, rfl, hx, hy⟩ := Paired.exists_append (t := t) h
    exact ⟨x, y ++ [c, c], by rw [e, List.append_assoc], hx, y, c, rfl, hy⟩

/-- A bottom arc and a top arc through one dotted unknot join the ends of the two pairs. -/
theorem arcLabels_identityPair (x y : List α) :
    arcLabels (((KirbyDiagram.id 2).tensor cup).comp
      ((((KirbyDiagram.id 1).tensor (ring 2)).comp (cap.tensor (KirbyDiagram.id 1))).tensor
        (KirbyDiagram.id 1))) x y ↔ Paired 1 x ∧ Paired 1 y := by
  constructor
  · rintro ⟨z, ⟨x₁, x₂, y₁, y₂, rfl, rfl, ⟨rfl, hx⟩, rfl, c, rfl⟩,
      a, b, a', b', e, rfl, ⟨w, ⟨p, q, p', q', rfl, rfl, ⟨rfl, hp⟩, rfl, hq⟩,
        ⟨r, t, r', t', e', rfl, ⟨rfl, d, rfl⟩, rfl, ht⟩⟩, rfl, hb⟩
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hx
    obtain ⟨p₀, rfl⟩ := List.length_eq_one_iff.1 hp
    obtain ⟨q₁, q₂, rfl⟩ := List.length_eq_two.1 hq
    obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 ht
    obtain ⟨b₀, rfl⟩ := List.length_eq_one_iff.1 hb
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨⟨[], _, rfl, rfl⟩, [], _, rfl, rfl⟩
  · rintro ⟨⟨x', c, rfl, hx⟩, y', d, rfl, hy⟩
    obtain rfl : x' = [] := hx
    obtain rfl : y' = [] := hy
    exact ⟨[c, c, d, d], ⟨[c, c], [], [c, c], [d, d], rfl, rfl, ⟨rfl, rfl⟩, rfl, d, rfl⟩,
      [c, c, d], [d], [d], [d], rfl, rfl, ⟨[c, c, d], ⟨[c], [c, d], [c], [c, d], rfl, rfl,
        ⟨rfl, rfl⟩, rfl, rfl⟩, [c, c], [d], [], [d], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

/-- A diagram between `2 g` and `2 h` ends is admissible when a labelling of the ends extends
exactly if it is constant on each pair. -/
theorem isAdmissible_iff_paired {g h : ℕ} {T : KirbyDiagram (2 * g) (2 * h)} :
    IsAdmissible T ↔ ∀ x y : List ℕ, arcLabels T x y ↔ Paired g x ∧ Paired h y := by
  constructor
  · rintro ⟨s, t, hs, ht, hT⟩
    obtain rfl : g = s := Nat.eq_of_mul_eq_mul_left Nat.two_pos hs
    obtain rfl : h = t := Nat.eq_of_mul_eq_mul_left Nat.two_pos ht
    exact hT
  · exact fun hT => ⟨g, h, rfl, rfl, hT⟩

/-- Straight strands are not admissible: their arcs run from the bottom to the top. -/
theorem not_isAdmissible_id (s : ℕ) : ¬ IsAdmissible (KirbyDiagram.id (2 * (s + 1))) := by
  intro h
  obtain ⟨x, c, e, hx⟩ := ((isAdmissible_iff_paired.1 h (List.range (2 * (s + 1))) _).1
    ⟨rfl, List.length_range⟩).1
  have hl := hx.length_eq
  have e₁ : (List.range (2 * (s + 1)))[2 * s]? = (x ++ [c, c])[2 * s]? := by rw [e]
  have e₂ : (List.range (2 * (s + 1)))[2 * s + 1]? = (x ++ [c, c])[2 * s + 1]? := by rw [e]
  rw [List.getElem?_range (by omega), List.getElem?_append_right (by omega), hl,
    Nat.sub_self] at e₁
  rw [List.getElem?_range (by omega), List.getElem?_append_right (by omega), hl,
    Nat.add_sub_cancel_left] at e₂
  simp at e₁ e₂
  omega

/-- Admissibility is unchanged by 2-deformations. -/
theorem isAdmissible_iff {k l : ℕ} {T U : KirbyDiagram k l} (e : TwoDeformation T U) :
    IsAdmissible T ↔ IsAdmissible U :=
  exists₂_congr fun _ _ => and_congr Iff.rfl (and_congr Iff.rfl
    (forall₂_congr fun x y => iff_congr (arcLabels_iff e x y) Iff.rfl))

/-- Admissible diagrams stack to admissible ones. -/
theorem IsAdmissible.comp {k l m : ℕ} {T : KirbyDiagram k l} {U : KirbyDiagram l m}
    (hT : IsAdmissible T) (hU : IsAdmissible U) : IsAdmissible (T.comp U) := by
  obtain ⟨r, s, rfl, rfl, hT⟩ := hT
  obtain ⟨s', t, hs, rfl, hU⟩ := hU
  obtain rfl : s = s' := Nat.eq_of_mul_eq_mul_left Nat.two_pos hs
  exact ⟨r, t, rfl, rfl, fun x y =>
    ⟨fun ⟨z, h, h'⟩ => ⟨((hT x z).1 h).1, ((hU z y).1 h').2⟩,
      fun ⟨hx, hy⟩ => ⟨_, (hT x _).2 ⟨hx, paired_replicate 0 s⟩,
        (hU _ y).2 ⟨paired_replicate 0 s, hy⟩⟩⟩⟩

/-- Admissible diagrams side by side form an admissible one. -/
theorem IsAdmissible.tensor {k l k' l' : ℕ} {T : KirbyDiagram k l} {U : KirbyDiagram k' l'}
    (hT : IsAdmissible T) (hU : IsAdmissible U) : IsAdmissible (T.tensor U) := by
  obtain ⟨r, s, rfl, rfl, hT⟩ := hT
  obtain ⟨r', s', rfl, rfl, hU⟩ := hU
  refine ⟨r + r', s + s', (Nat.mul_add ..).symm, (Nat.mul_add ..).symm, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h'⟩
    exact ⟨paired_append ((hT _ _).1 h).1 ((hU _ _).1 h').1,
      paired_append ((hT _ _).1 h).2 ((hU _ _).1 h').2⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨x₁, x₂, rfl, hx₁, hx₂⟩ := hx.exists_append
    obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := hy.exists_append
    exact ⟨x₁, x₂, y₁, y₂, rfl, rfl, (hT _ _).2 ⟨hx₁, hy₁⟩, (hU _ _).2 ⟨hx₂, hy₂⟩⟩

end FurtherTheory.KirbyArcs
