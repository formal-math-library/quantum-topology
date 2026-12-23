import Canon.Lemmas.Combinatorics.NoncrossingMatching
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Parity in a non-crossing perfect matching

Counting modulo two is the combinatorial substitute for the Jordan curve theorem for the closed
curves made of two non-crossing matchings: a set of points that is closed under a matching has
the same parity to the left of the two ends of every arc that avoids it.

## Main results

* `NoncrossingMatching.even_card_of_closed`: a finite set closed under a fixed-point-free
  involution has even cardinality.
* `NoncrossingMatching.IsNoncrossing.mapsTo_Ioo`: the points under an arc are matched among
  themselves.
* `NoncrossingMatching.IsNoncrossing.card_filter_lt_parity`: the parity to the left of the two
  ends of an arc.
* `NoncrossingMatching.IsNoncrossing.val_apply_parity`: on `Fin m`, partners have different
  parity.
-/

namespace NoncrossingMatching

variable {α : Type*} [LinearOrder α] {g : α → α}

/-- A finite set that is closed under an involution without fixed points has an even number of
elements. -/
theorem even_card_of_closed (hinv : ∀ x, g (g x) = x) (hne : ∀ x, g x ≠ x) (T : Finset α)
    (hT : ∀ x ∈ T, g x ∈ T) : Even T.card := by
  classical
  have h : T.filter (fun x => g x < x) = (T.filter fun x => x < g x).image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨g x, ⟨hT x hx, by rwa [hinv]⟩, hinv x⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      exact ⟨hT y hy, by rwa [hinv]⟩
  have hsplit : T.filter (fun x => ¬x < g x) = T.filter fun x => g x < x := by
    refine Finset.filter_congr fun x _ => ?_
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (hne x), fun h => not_lt.mpr h.le⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := T) (fun x => x < g x)
  rw [hsplit, h, Finset.card_image_of_injective _ (Function.LeftInverse.injective hinv)] at hcard
  exact ⟨_, hcard.symm⟩

/-- Partners in a non-crossing perfect matching can be ordered either way. -/
theorem IsNoncrossing.lt_or_gt (hg : IsNoncrossing g) (x : α) : x < g x ∨ g x < x :=
  (hg.2.1 x).lt_or_gt.symm

/-- A point strictly between the ends of an arc is matched with a point strictly between them. -/
theorem IsNoncrossing.mapsTo_Ioo (hg : IsNoncrossing g) {x z : α} (hxz : x < z) (hz : z < g x) :
    x < g z ∧ g z < g x := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hne1 : g z ≠ x := fun h => hz.ne (by rw [← h, h1])
  have hne2 : g z ≠ g x := fun h => hxz.ne' (by simpa [h1] using congrArg g h)
  constructor
  · by_contra hle
    have hlt : g z < x := lt_of_le_of_ne (not_lt.mp hle) hne1
    exact h3 (g z) x hlt (by rwa [h1]) (by rwa [h1])
  · by_contra hle
    exact h3 x z hxz hz (lt_of_le_of_ne (not_lt.mp hle) hne2.symm)

/-- Let `S` be closed under a non-crossing matching `g`, and let `p` be a point outside `S`.  Then
the numbers of points of `S` to the left of `p` and to the left of `g p` have the same parity. -/
theorem IsNoncrossing.card_filter_lt_parity (hg : IsNoncrossing g) (S : Finset α)
    (hS : ∀ x ∈ S, g x ∈ S) {p : α} (hp : p ∉ S) :
    (S.filter (· < p)).card % 2 = (S.filter (· < g p)).card % 2 := by
  classical
  have hgp : g p ∉ S := fun h => hp (by simpa [hg.1] using hS _ h)
  wlog hlt : p < g p generalizing p
  · have hlt' : g p < p := (hg.lt_or_gt p).resolve_left hlt
    have := this hgp (by rwa [hg.1]) (by rwa [hg.1])
    rw [hg.1] at this
    exact this.symm
  have hsplit : S.filter (· < g p) =
      S.filter (· < p) ∪ S.filter (fun q => p < q ∧ q < g p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hq, hlt'⟩
      rcases lt_trichotomy q p with h | h | h
      · exact Or.inl ⟨hq, h⟩
      · exact absurd (h ▸ hq) hp
      · exact Or.inr ⟨hq, h, hlt'⟩
    · rintro (⟨hq, h⟩ | ⟨hq, -, h⟩)
      · exact ⟨hq, h.trans hlt⟩
      · exact ⟨hq, h⟩
  have hdisj : Disjoint (S.filter (· < p)) (S.filter fun q => p < q ∧ q < g p) :=
    Finset.disjoint_left.mpr fun q h1 h2 =>
      absurd (Finset.mem_filter.mp h2).2.1 (not_lt.mpr (Finset.mem_filter.mp h1).2.le)
  obtain ⟨r, hr⟩ := even_card_of_closed hg.1 hg.2.1 (S.filter fun q => p < q ∧ q < g p) <| by
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hS q hq.1, hg.mapsTo_Ioo hq.2.1 hq.2.2⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hr]
  omega

/-- On `Fin m` partners in a non-crossing perfect matching have positions of different
parity. -/
theorem IsNoncrossing.val_apply_parity {m : ℕ} {g : Fin m → Fin m} (hg : IsNoncrossing g)
    (i : Fin m) : (g i).val % 2 ≠ i.val % 2 := by
  wlog hlt : i < g i generalizing i
  · have := this (g i) (by rw [hg.1]; exact (hg.lt_or_gt i).resolve_left hlt)
    rw [hg.1] at this
    exact this.symm
  obtain ⟨r, hr⟩ := even_card_of_closed hg.1 hg.2.1 (Finset.Ioo i (g i)) <| by
    intro z hz
    simp only [Finset.mem_Ioo] at hz ⊢
    exact hg.mapsTo_Ioo hz.1 hz.2
  rw [Fin.card_Ioo] at hr
  have : i.val < (g i).val := hlt
  omega

end NoncrossingMatching
