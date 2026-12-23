/-
Diagrams of sl2 foams, and ladders whose identity factors through other ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.ListedRelations

/-!
# Ladders that factor through others

The identity of a ladder factors through a set of ladders when, modulo the relations of foams, it
is a combination of composites through them.  This passes through composition and whiskering, and
a ladder through the zero object factors through nothing.

The calculus of foams needs the listed relations only. So it is set up over any family of relations
that lies between the listed relations and all relations, and in the end shows that all these
families have the same consequences.

## Main definitions

* `FoamCat.Sl2.FoamRelations`: a family of relations from the listed ones up to all of them.
* `FoamCat.Sl2.Factors`: the identity of a ladder factors through a set of ladders.

## Main results

* `FoamCat.Sl2.foamCell_mem_cells`, `FoamCat.Sl2.whisk_foamCell`: placed elementary foams.
* `FoamCat.Sl2.Factors.trans`, `FoamCat.Sl2.Factors.whisk`, `FoamCat.Sl2.factors_of_none`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A family of relations between foams that contains the listed ones. -/
class FoamRelations (m : ℕ) where
  /-- The relations, each `ρ` of them for `ρ = 0`. -/
  rel : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)
  /-- The listed relations are among them. -/
  listed_subset : ∀ x u v, listedRelations x u v ⊆ rel x u v
  /-- They are relations of foams. -/
  subset_relations : ∀ x u v, rel x u v ⊆ relations x u v

variable {x : Option (Labels m)}

/-- A placed elementary foam goes between its two ladders. -/
theorem foamCell_mem_cells (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi)
    (v : List (Rung m)) :
    foamCell x u p v ∈ foamCells x (u ++ p.dom ++ v) (u ++ p.cod ++ v) := by
  unfold foamCell
  rcases hv : wordAct Rung.act v x with _ | ℓ
  · exact zero_mem _
  · dsimp only
    split_ifs with hp
    · refine ι_mem_cells (isDiag_cons_iff.2 ⟨?_, ?_, ?_, isDiag_nil_iff.2 ?_⟩)
      · exact hv.symm
      · exact hp.2.1
      · rfl
      · rfl
    · exact zero_mem _

/-- Creations of equal rungs are equal. -/
theorem foamCell_create_congr {a b : Step m} (h : a = b) (u v : List (Rung m)) :
    foamCell x u (.create a) v = foamCell x u (.create b) v := by
  rw [h]

/-- Annihilations of equal rungs are equal. -/
theorem foamCell_annihilate_congr {a b : Step m} (h : a = b) (u v : List (Rung m)) :
    foamCell x u (.annihilate a) v = foamCell x u (.annihilate b) v := by
  rw [h]

/-- Dots on equal rungs are equal. -/
theorem foamCell_rungDot_congr {a b : Step m} (h : a = b) (u v : List (Rung m)) :
    foamCell x u (.rungDot a) v = foamCell x u (.rungDot b) v := by
  rw [h]

/-- A placed elementary foam, with the ends given. -/
theorem foamCell_mem_of_eq {u v : List (Rung m)} {lo hi : List (Rung m)} {p : Piece m lo hi}
    {s t : List (Rung m)}
    (hs : u ++ p.dom ++ v = s) (ht : u ++ p.cod ++ v = t) :
    foamCell x u p v ∈ foamCells x s t :=
  hs ▸ ht ▸ foamCell_mem_cells u p v

/-- The two ends of a placed closing and opening. -/
theorem mergeSplit_mem_cells (u : List (Rung m)) (a : Step m) (v : List (Rung m)) :
    mergeSplit x u a v ∈
      foamCells x (u ++ [.single a, .single a] ++ v) (u ++ [.single a, .single a] ++ v) := by
  rw [mergeSplit]
  exact mul_mem_cells (foamCell_mem_of_eq (p := .merge a) (t := u ++ [.double a] ++ v) rfl rfl)
    (foamCell_mem_of_eq (p := .split a) rfl rfl)

/-- Writing rungs around a placed elementary foam. -/
theorem whisk_foamCell (u v u' : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi)
    (v' : List (Rung m)) :
    whisk ℤ u v (foamCell (wordAct Rung.act v x) u' p v') = foamCell x (u ++ u') p (v' ++ v) := by
  unfold foamCell
  rw [wordAct_append]
  rcases wordAct Rung.act v' (wordAct Rung.act v x) with _ | ℓ
  · exact map_zero _
  · dsimp only
    split_ifs
    · exact whisk_ι _ _ _
    · exact map_zero _

variable [FoamRelations m]

/-- The combinations that vanish as foams. -/
abbrev foamIdeal (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod FoamRelations.rel x u v

/-- A given relation that is a combination of foams vanishes. -/
theorem mem_foamIdeal {u v : List (Rung m)} {ρ : Cell m} (h : ρ ∈ FoamRelations.rel x u v)
    (hc : ρ ∈ foamCells x u v) : ρ ∈ foamIdeal x u v :=
  mem_ideal_of_mem h hc

/-- A listed relation that is a combination of foams vanishes. -/
theorem mem_of_listed {u v : List (Rung m)} {ρ : Cell m} (h : ρ ∈ listedRelations x u v)
    (hc : ρ ∈ foamCells x u v) : ρ ∈ foamIdeal x u v :=
  mem_foamIdeal (FoamRelations.listed_subset x u v h) hc

/-- Combinations of foams between ladders, one of which reaches the zero object, vanish. -/
theorem mem_foamIdeal_of_none {s t : List (Rung m)} {c : Cell m}
    (h : wordAct Rung.act s x = none ∨ wordAct Rung.act t x = none) (hc : c ∈ foamCells x s t) :
    c ∈ foamIdeal x s t := by
  have key : ∀ r, wordAct Rung.act r x = none → (1 : Cell m) ∈ foamIdeal x r r := fun r hr => by
    have := whisk_mem_ideal [] r (mem_of_listed (x := wordAct Rung.act r x) (u := []) (v := [])
      (ρ := 1) (Or.inr (Or.inr ⟨hr, rfl, rfl, rfl⟩)) (one_mem_cells _ _))
    rwa [map_one] at this
  rcases h with h | h
  · have := mul_mem_ideal_of_mem_cells (key s h) hc
    rwa [one_mul] at this
  · have := mul_mem_ideal_of_mem_cells' hc (key t h)
    rwa [mul_one] at this

/-- A relation of isotopy, which need only hold over labels where the ladder exists. -/
theorem mem_of_isotopy {u v : List (Rung m)} {ρ : Cell m}
    (h : wordAct Rung.act u x ≠ none → IsotopyRelation x u v ρ) (hc : ρ ∈ foamCells x u v) :
    ρ ∈ foamIdeal x u v :=
  if hu : wordAct Rung.act u x = none then mem_foamIdeal_of_none (Or.inl hu) hc
  else mem_of_listed (Or.inl (h hu)) hc

/-- The combinations from `u` to `v` that are, as foams, sums of composites through members
of `S`. -/
def throughSet (S : Set (List (Rung m))) (x : Option (Labels m)) (u v : List (Rung m)) :
    Submodule ℤ (Cell m) :=
  Submodule.span ℤ {c | ∃ w ∈ S, ∃ α β, α ∈ foamCells x u w ∧ β ∈ foamCells x w v ∧ c = α * β} ⊔
    foamIdeal x u v

/-- The identity of the ladder `u` over `x` is a sum of composites through members of `S`. -/
def Factors (S : Set (List (Rung m))) (x : Option (Labels m)) (u : List (Rung m)) : Prop :=
  (1 : Cell m) ∈ throughSet S x u u

variable {S T : Set (List (Rung m))} {u v w : List (Rung m)}

/-- A composite through a member. -/
theorem mul_mem_throughSet {α β : Cell m} (hw : w ∈ S) (hα : α ∈ foamCells x u w)
    (hβ : β ∈ foamCells x w v) : α * β ∈ throughSet S x u v :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨w, hw, α, β, hα, hβ, rfl⟩)

/-- What vanishes is a sum through anything. -/
theorem ideal_le_throughSet : foamIdeal x u v ≤ throughSet S x u v :=
  le_sup_right

/-- A member factors through its set. -/
theorem factors_of_mem (h : u ∈ S) : Factors S x u := by
  rw [Factors, ← mul_one (1 : Cell m)]
  exact mul_mem_throughSet h (one_mem_cells _ _) (one_mem_cells _ _)

/-- The sums through a set are kept by composition on both sides. -/
theorem mul_mul_mem_throughSet {u' v' : List (Rung m)} {α c β : Cell m}
    (hα : α ∈ foamCells x u' u) (hc : c ∈ throughSet S x u v) (hβ : β ∈ foamCells x v v') :
    α * c * β ∈ throughSet S x u' v' := by
  obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
  rw [mul_add, add_mul]
  refine add_mem ?_ (ideal_le_throughSet
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα hi) hβ))
  clear hc
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α', β', hα', hβ', rfl⟩ := hs
    rw [show α * (α' * β') * β = (α * α') * (β' * β) by simp only [mul_assoc]]
    exact mul_mem_throughSet hw (mul_mem_cells hα hα') (mul_mem_cells hβ' hβ)
  | zero => simp
  | add s s' _ _ ih ih' =>
    rw [mul_add, add_mul]
    exact add_mem ih ih'
  | smul r s _ ih =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- Factoring is transitive. -/
theorem Factors.trans (h : Factors S x u) (hS : ∀ w ∈ S, Factors T x w) : Factors T x u := by
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 h
  rw [Factors, ← hsum]
  refine add_mem ?_ (ideal_le_throughSet hi)
  clear hsum
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α, β, hα, hβ, rfl⟩ := hs
    rw [← mul_one α]
    exact mul_mul_mem_throughSet hα (hS w hw) hβ
  | zero => simp
  | add s s' _ _ ih ih' => exact add_mem ih ih'
  | smul r s _ ih => exact Submodule.smul_mem _ r ih

/-- Factoring survives writing rungs around a ladder. -/
theorem Factors.whisk (p q : List (Rung m)) (h : Factors S (wordAct Rung.act q x) u) :
    Factors ((fun w => p ++ w ++ q) '' S) x (p ++ u ++ q) := by
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 h
  have e : PresentedBicategory.whisk ℤ p q (s + i) = (1 : Cell m) := by rw [hsum, map_one]
  rw [Factors, ← e, map_add]
  refine add_mem ?_ (ideal_le_throughSet (whisk_mem_ideal p q hi))
  clear hsum e
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α, β, hα, hβ, rfl⟩ := hs
    rw [map_mul]
    exact mul_mem_throughSet ⟨w, hw, rfl⟩ (whisk_mem_cells p q hα) (whisk_mem_cells p q hβ)
  | zero => simp
  | add s s' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul r s _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

/-- A ladder that reaches the zero object is zero, so factors through anything. -/
theorem factors_of_none (h : wordAct Rung.act u x = none) : Factors S x u := by
  refine ideal_le_throughSet ?_
  have h1 : (1 : Cell m) ∈ foamIdeal (wordAct Rung.act u x) [] [] :=
    mem_of_listed (Or.inr (Or.inr ⟨h, rfl, rfl, rfl⟩)) (one_mem_cells _ _)
  have h2 := whisk_mem_ideal [] u h1
  rwa [map_one] at h2

/-- The identity factors through `w` when a composite through it differs from a unit multiple of
the identity by what vanishes. -/
theorem factors_singleton_of_sub_mem {α β : Cell m} {r : ℤ} (hr : r * r = 1)
    (hα : α ∈ foamCells x u w) (hβ : β ∈ foamCells x w u)
    (h : α * β - r • 1 ∈ foamIdeal x u u) : Factors {w} x u := by
  have e : (1 : Cell m) = r • (α * β) - r • (α * β - r • 1) := by
    rw [smul_sub, smul_smul, hr, one_smul, sub_sub_cancel]
  rw [Factors, e]
  exact sub_mem (Submodule.smul_mem _ r (mul_mem_throughSet rfl hα hβ))
    (Submodule.smul_mem _ r (ideal_le_throughSet h))

end FoamCat.Sl2
