/-
Framed diagrams whose crossings lie in blocks.
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Pairwise

/-!
# Diagrams made of blocks

The crossings of a framed diagram often come in blocks: the crossings of a block follow each other
on one lower and on one upper circle, in the same or in opposite orders, and neighbours in a block
bound a digon. By the two-point move a block can be replaced by its last crossing if it has an odd
number of crossings, and left out otherwise.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsBlockSystem`: the lists of the blocks on the circles.
* `FurtherProofs.KuperbergFramed.oddPart`: the last entry of a list of odd length.
* `FurtherProofs.KuperbergFramed.IsDigonPair`: the labels of two crossings which bound a digon.
-/

open Function

universe w w'

namespace FurtherProofs.KuperbergFramed

/-- The last entry of a list of odd length, as a list; nothing for a list of even length. -/
def oddPart {X : Type*} : List X → List X
  | [] => []
  | [x] => [x]
  | _ :: _ :: l => oddPart l

/-- A list, read backwards if `r` is true. -/
def direct {X : Type*} (r : Bool) (l : List X) : List X :=
  if r then l.reverse else l

/-- The labels of two neighbours in a block which bound a digon: the exponents of the tilt agree,
and those of the antipode are neighbours, of which the even one is the smaller one if the two
circles run in the same direction, and the larger one otherwise. -/
def IsDigonPair {X : Type*} (a t : X → ℤ) (r : Bool) (x y : X) : Prop :=
  t x = t y ∧ if r then Even (a x) ∧ a x = a y + 1 ∨ Even (a y) ∧ a y = a x + 1 else
    Even (a y) ∧ a x = a y + 1 ∨ Even (a x) ∧ a y = a x + 1

/-- The odd part of a list is a part of it. -/
theorem oddPart_sublist {X : Type*} : ∀ l : List X, (oddPart l).Sublist l
  | [] => .slnil
  | [_] => .refl _
  | _ :: _ :: l => (oddPart_sublist l).trans ((List.sublist_cons_self _ l).trans
      (List.sublist_cons_self _ _))

/-- The odd part has one entry at most. -/
theorem oddPart_eq {X : Type*} (l : List X) : oddPart l = [] ∨ ∃ x, oddPart l = [x] := by
  induction l using oddPart.induct with
  | case1 => exact .inl rfl
  | case2 x => exact .inr ⟨x, rfl⟩
  | case3 x y l ih => exact ih

variable {g g' : ℕ} {K : Type w'} {X : Type w} {τ : Fin g' → List K} {σ : Fin g → List K}
  {r : K → Bool} {w : K → List X}

/-- A list without the changed block. -/
theorem flatMap_update_of_notMem [DecidableEq K] {c : K} {l : List K} (h : c ∉ l)
    (f : K → List X → List X) (v : List X) :
    (l.flatMap fun d => f d (update w c v d)) = l.flatMap fun d => f d (w d) :=
  List.flatMap_congr fun d hd => by rw [update_of_ne (ne_of_mem_of_not_mem hd h)]

/-- The changed block in a list of blocks and the rest of the list. -/
theorem flatMap_update [DecidableEq K] {c : K} {l₁ l₂ : List K} (h : (l₁ ++ c :: l₂).Nodup)
    (f : K → List X → List X) (v : List X) :
    ((l₁ ++ c :: l₂).flatMap fun d => f d (update w c v d)) =
      (l₁.flatMap fun d => f d (w d)) ++ (f c v ++ l₂.flatMap fun d => f d (w d)) := by
  have h₁ := (List.nodup_middle.1 h).notMem
  rw [List.mem_append, not_or] at h₁
  rw [List.flatMap_append, List.flatMap_cons, update_self, flatMap_update_of_notMem h₁.1,
    flatMap_update_of_notMem h₁.2]

/-- The blocks of a diagram lie on the circles as the lists `τ` and `σ` say, every block once on a
lower and once on an upper circle, and every crossing once in a block. -/
structure IsBlockSystem (τ : Fin g' → List K) (σ : Fin g → List K) (w : K → List X) : Prop where
  /-- A lower circle meets a block once. -/
  nodup_lower : ∀ j, (τ j).Nodup
  /-- An upper circle meets a block once. -/
  nodup_upper : ∀ i, (σ i).Nodup
  /-- A block lies on one lower circle. -/
  existsUnique_lower : ∀ c, ∃! j, c ∈ τ j
  /-- A block lies on one upper circle. -/
  existsUnique_upper : ∀ c, ∃! i, c ∈ σ i
  /-- A crossing stands once in a block. -/
  nodup : ∀ c, (w c).Nodup
  /-- A crossing lies in one block. -/
  disjoint : Pairwise fun c d => (w c).Disjoint (w d)

/-- The entries of a list read backwards. -/
theorem mem_direct {b : Bool} {l : List X} {x : X} : x ∈ direct b l ↔ x ∈ l := by
  cases b <;> simp [direct]

/-- A list read backwards has no repetition if the list has none. -/
theorem nodup_direct {b : Bool} {l : List X} : (direct b l).Nodup ↔ l.Nodup := by
  cases b <;> simp [direct]

/-- The crossings of all lower circles, without repetition. -/
theorem IsBlockSystem.nodup_flatMap (h : IsBlockSystem τ σ w) (el : Fin g' → ℤ) (r : K → Bool) :
    ((List.ofFn fun j => (el j, (τ j).flatMap fun c => direct (r c) (w c))).flatMap
      Prod.snd).Nodup := by
  have hd : ∀ {c d x}, x ∈ direct (r c) (w c) → x ∈ direct (r d) (w d) → c = d :=
    fun {c d x} hc hd => by_contra fun hne => h.disjoint hne (mem_direct.1 hc) (mem_direct.1 hd)
  rw [List.nodup_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact List.nodup_flatMap.2 ⟨fun c _ => nodup_direct.2 (h.nodup c),
      (h.nodup_lower j).imp fun hne x hc hd' => hne (hd hc hd')⟩
  · rw [List.pairwise_ofFn]
    intro j j' hjj x hx hx'
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
    obtain ⟨d, hd', hxd⟩ := List.mem_flatMap.1 hx'
    obtain rfl := hd hxc hxd
    exact hjj.ne ((h.existsUnique_lower c).unique hc hd')

/-- Shorter words. -/
theorem IsBlockSystem.of_sublist (h : IsBlockSystem τ σ w) {w' : K → List X}
    (hw : ∀ c, (w' c).Sublist (w c)) : IsBlockSystem τ σ w' where
  nodup_lower := h.nodup_lower
  nodup_upper := h.nodup_upper
  existsUnique_lower := h.existsUnique_lower
  existsUnique_upper := h.existsUnique_upper
  nodup c := (h.nodup c).sublist (hw c)
  disjoint c d hcd _ hc hd := h.disjoint hcd ((hw c).subset hc) ((hw d).subset hd)

end FurtherProofs.KuperbergFramed
