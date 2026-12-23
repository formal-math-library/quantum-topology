/-
Pairings of points on a line without crossings: the notion of the proofs and the official ones.
-/
import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Page
import Canon.Skein.TemperleyLieb.Diagram
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Pairings of points on a line without crossings

`LowDimensionalTopology.Movie.IsPage f` says that `f` pairs points on a line without crossings; a fixed point
has no partner, and may lie under an arc.

* The pairings of `n` points with this property are those whose partition into pairs and single
  points is an official noncrossing partition.
* On every linear order they are those for which this holds on every finite set of points.
* They are the official half diagrams exactly when no point without a partner lies under an arc.

## Main results

* `Published2.Links.Combinatorics.isPage_iff_isNoncrossing`
* `Published2.Links.Combinatorics.isPage_iff_forall_isNoncrossing`
* `Published2.Links.Combinatorics.exists_halfDiagram_iff`
-/

open Equiv.Perm Function LowDimensionalTopology.Movie

namespace Published2.Links.Combinatorics

/-- Two points lie in one cycle of an involution when they are equal or partners. -/
theorem sameCycle_toPerm_iff {α : Type*} {f : α → α} (hf : Involutive f) {x y : α} :
    (hf.toPerm f).SameCycle x y ↔ x = y ∨ f x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : hf.toPerm f ^ (2 : ℤ) = 1 := Equiv.ext fun z => hf z
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · exact .inl (by rw [zpow_mul, h2, one_zpow, one_apply])
    · exact .inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]; rfl)
  · rintro (rfl | rfl)
    · exact SameCycle.rfl
    · exact ⟨1, rfl⟩

/-- A pairing of the points of a line has no crossings when no two points in one block of its
partition separate two points in another block. -/
theorem isPage_iff_sameCycle {α : Type*} [LinearOrder α] {f : α → α} :
    IsPage f ↔ ∃ hf : Involutive f, ∀ a b c d, a < b → b < c → c < d →
      (hf.toPerm f).SameCycle a c → (hf.toPerm f).SameCycle b d → (hf.toPerm f).SameCycle a b := by
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun a b c d hab hbc hcd hac hbd => ?_⟩
    rw [sameCycle_toPerm_iff] at hac hbd
    obtain rfl := hac.resolve_left (hab.trans hbc).ne
    obtain rfl := hbd.resolve_left (hbc.trans hcd).ne
    exact (h a b hab hbc hcd).elim
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun a b hab hbc hcd => ?_⟩
    have := h a b _ _ hab hbc hcd ⟨1, rfl⟩ ⟨1, rfl⟩
    rw [sameCycle_toPerm_iff] at this
    exact this.elim hab.ne hbc.ne'

/-- **A pairing of `n` points on a line has no crossings in the sense of the proofs if and only if
its partition into pairs and single points is an official noncrossing partition**, for every `n` and
every involution. -/
theorem isPage_iff_isNoncrossing {n : ℕ} {f : Fin n → Fin n} :
    IsPage f ↔ ∃ hf : Involutive f, (SameCycle.setoid (hf.toPerm f)).IsNoncrossing :=
  isPage_iff_sameCycle

/-- A pairing of the points of any linear order has no crossings if and only if its partition into
pairs and single points is an official noncrossing partition on every finite set of points. -/
theorem isPage_iff_forall_isNoncrossing {α : Type*} [LinearOrder α] {f : α → α} :
    IsPage f ↔ ∃ hf : Involutive f, ∀ (n : ℕ) (e : Fin n ↪o α),
      ((SameCycle.setoid (hf.toPerm f)).comap e).IsNoncrossing := by
  rw [isPage_iff_sameCycle]
  refine exists_congr fun hf => ⟨fun h n e a b c d hab hbc hcd => h _ _ _ _ (e.strictMono hab)
    (e.strictMono hbc) (e.strictMono hcd), fun h a b c d hab hbc hcd => ?_⟩
  have he : StrictMono ![a, b, c, d] := by simp [hab, hbc, hcd]
  exact h 4 (OrderEmbedding.ofStrictMono _ he) 0 1 2 3 (by decide) (by decide) (by decide)

/-- A pairing of `n` points on a line is that of an official half diagram if and only if it has no
crossings in the sense of the proofs and no point without a partner lies under an arc. -/
theorem exists_halfDiagram_iff {n : ℕ} {f : Fin n → Fin n} :
    (∃ h : TemperleyLieb.HalfDiagram n, h.pair = f) ↔
      IsPage f ∧ ∀ i j, i < j → j < f i → f j ≠ j := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨h.pair_pair, fun i j hij hj h' => h'.not_gt (h.noncrossing i j hij hj).2⟩,
      h.defect_exposed⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf.involutive, fun i j => hf.between, h⟩, rfl⟩

end Published2.Links.Combinatorics
