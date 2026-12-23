import Canon.LanglandsStatement.GlobalNode
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic

/-!
# The bundles on the whole curve of an iterated modification

Let the Hecke colours that act be `a 0, …, a (m - 1)`, in this order.  For every `i ≤ m` a chain has
a bundle on the whole curve after the first `i` modifications, and every node restricts one of these
bundles.  Those that a node restricts follow each other, and it restricts both the bundle before and
that after a modification exactly when the labels of its colour are punctured.

## Main definitions

* `LanglandsStatement.ChainSteps.IsSteps`: the colours that act, in their order.
-/

universe w

namespace LanglandsStatement.ChainSteps

variable {ρ : ModuleOperation.{w}} {m : ℕ} {a : Fin m → Fin ρ.src.points.index.card}

/-- The Hecke colours that act are those of a family, in its order. -/
structure IsSteps (a : Fin m → Fin ρ.src.points.index.card) : Prop where
  acting : ModuleOperation.actingInputs ρ = Set.range a
  before_iff (i j : Fin m) : ρ.hom.before (a i) (a j) ↔ i < j

namespace IsSteps

variable (h : IsSteps a)
include h

theorem injective : Function.Injective a := fun i j e => by
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ρ.hom.before_irrefl _ (e ▸ (h.before_iff i j).2 hlt)
  · exact ρ.hom.before_irrefl _ (e ▸ (h.before_iff j i).2 hlt)

/-- The node of the bundle on the whole curve after the first `i` modifications. -/
def cut (i : Fin (m + 1)) : GlobalNode ρ where
  inputs := a '' {j | j.castSucc < i}
  punctured := ∅
  inputs_subset := by
    rintro _ ⟨j, -, rfl⟩
    exact h.acting.ge ⟨j, rfl⟩
  mem_of_before b c hbc hc := by
    obtain ⟨j, hj, rfl⟩ := hc
    obtain ⟨j', rfl⟩ := h.acting.le (ρ.hom.acting_of_before b _ hbc).1
    exact ⟨j', lt_trans (Fin.castSucc_lt_castSucc_iff.2 ((h.before_iff _ _).1 hbc)) hj, rfl⟩

theorem mem_cut {i : Fin (m + 1)} {j : Fin m} : a j ∈ (h.cut i).inputs ↔ j.castSucc < i :=
  h.injective.mem_set_image

theorem cut_subset {i j : Fin (m + 1)} (hij : i ≤ j) : (h.cut i).inputs ⊆ (h.cut j).inputs :=
  Set.image_mono fun _ hl => lt_of_lt_of_le hl hij

/-- The modifications made at a node are the first ones. -/
theorem exists_inputs_eq (n : GlobalNode ρ) : ∃ i, n.inputs = (h.cut i).inputs := by
  have key (i : Fin (m + 1)) (hi : ∀ j : Fin m, j.castSucc < i ↔ a j ∈ n.inputs) :
      n.inputs = (h.cut i).inputs := by
    ext x
    refine ⟨fun hn => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := h.acting.le (n.inputs_subset hn)
      exact ⟨j, (hi j).2 hn, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hi j).1 hj
  by_cases hn : ∃ j, a j ∉ n.inputs
  · obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {j | a j ∉ n.inputs} hn
    refine ⟨i.castSucc, key _ fun j => ?_⟩
    rw [Fin.castSucc_lt_castSucc_iff]
    refine ⟨fun hj => not_not.1 fun hj' => hmin j hj' hj, fun hj => lt_of_not_ge fun hij => ?_⟩
    rcases hij.eq_or_lt with rfl | hlt
    · exact hi hj
    · exact hi (n.mem_of_before _ _ ((h.before_iff i j).2 hlt) hj)
  · exact ⟨Fin.last m, key _ fun j =>
      ⟨fun _ => not_not.1 fun hj => hn ⟨j, hj⟩, fun _ => Fin.castSucc_lt_last j⟩⟩

theorem ncard_cut (i : Fin (m + 1)) : (h.cut i).inputs.ncard = i := by
  have hi : {j : Fin m | j.castSucc < i} = Set.range (Fin.castLE (Nat.lt_succ_iff.1 i.2)) :=
    (Fin.range_castLE _).symm
  refine (Set.ncard_image_of_injective _ h.injective).trans ?_
  rw [hi, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (Fin.castLE_injective _), Nat.card_fin]

/-- Their number determines them. -/
theorem inputs_eq_cut {n : GlobalNode ρ} {i : Fin (m + 1)} (hn : n.inputs.ncard = i) :
    n.inputs = (h.cut i).inputs := by
  obtain ⟨j, hj⟩ := h.exists_inputs_eq n
  obtain rfl : j = i := Fin.ext ((h.ncard_cut j).symm.trans (hj ▸ hn))
  exact hj

/-- Every node restricts a bundle on the whole curve. -/
theorem exists_cut_le (n : GlobalNode ρ) : ∃ i, h.cut i ≤ n := by
  obtain ⟨i, hi⟩ := h.exists_inputs_eq n
  exact ⟨i, Set.empty_subset _, fun x hx => absurd (by rw [hi]) hx⟩

/-- The bundles that a node restricts follow each other. -/
theorem cut_le_of_le {n : GlobalNode ρ} {i j l : Fin (m + 1)} (hi : h.cut i ≤ n) (hl : h.cut l ≤ n)
    (hij : i ≤ j) (hjl : j ≤ l) : h.cut j ≤ n := by
  refine ⟨Set.empty_subset _, fun x hx => ?_⟩
  by_cases hn : x ∈ n.inputs
  · exact hi.2 x fun e => hx ⟨fun _ => hn, fun _ => h.cut_subset hij (e.2 hn)⟩
  · exact hl.2 x fun e => hx ⟨fun hj => e.1 (h.cut_subset hjl hj), fun hn' => absurd hn' hn⟩

/-- The node of a modification: off the labels of its colour. -/
def stepNode (i : Fin m) : GlobalNode ρ where
  inputs := (h.cut i.castSucc).inputs
  punctured := {j | ModuleOperation.Reaches ρ (a i) j}
  inputs_subset := (h.cut _).inputs_subset
  mem_of_before := (h.cut _).mem_of_before

/-- It restricts the bundle before the modification. -/
theorem castSucc_le_stepNode (i : Fin m) : h.cut i.castSucc ≤ h.stepNode i :=
  ⟨Set.empty_subset _, fun _ hx => absurd Iff.rfl hx⟩

/-- It restricts the bundle after the modification. -/
theorem succ_le_stepNode (i : Fin m) : h.cut i.succ ≤ h.stepNode i := by
  refine ⟨Set.empty_subset _, fun x hx j hj => ?_⟩
  by_cases hi : x = a i
  · subst hi
    exact hj
  refine absurd ⟨?_, fun hx' => h.cut_subset Fin.castSucc_lt_succ.le hx'⟩ hx
  rintro ⟨l, hl, rfl⟩
  exact ⟨l, Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.castSucc_lt_succ_iff.1 hl)
    fun e => hi (e ▸ rfl)), rfl⟩

/-- Any other node that restricts both is a restriction of it. -/
theorem stepNode_le {n : GlobalNode ρ} {i : Fin m} (h₀ : h.cut i.castSucc ≤ n)
    (h₁ : h.cut i.succ ≤ n) : h.stepNode i ≤ n := by
  refine ⟨fun j hj => ?_, h₀.2⟩
  by_cases hn : a i ∈ n.inputs
  · exact h₀.2 (a i) (fun e => lt_irrefl _ (h.mem_cut.1 (e.2 hn))) j hj
  · exact h₁.2 (a i) (fun e => hn (e.1 (h.mem_cut.2 Fin.castSucc_lt_succ))) j hj

/-- A statement about the bundles that a node restricts holds when it holds for one of them and on
both sides of a modification at once. -/
theorem forall_of_step {n : GlobalNode ρ} {C : Fin (m + 1) → Prop} {p : Fin (m + 1)}
    (hp : h.cut p ≤ n) (h₀ : C p)
    (hC : ∀ i : Fin m, h.cut i.castSucc ≤ n → h.cut i.succ ≤ n → (C i.castSucc ↔ C i.succ))
    (i : Fin (m + 1)) (hi : h.cut i ≤ n) : C i := by
  rcases le_total p i with hpi | hpi
  · induction i using Fin.induction with
    | zero => exact Fin.le_zero_iff.1 hpi ▸ h₀
    | succ i ih =>
      rcases hpi.eq_or_lt with rfl | hlt
      · exact h₀
      · have hle : p ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
        have hi' := h.cut_le_of_le hp hi hle Fin.castSucc_lt_succ.le
        exact (hC i hi' hi).1 (ih hi' hle)
  · induction i using Fin.reverseInduction with
    | last => exact Fin.last_le_iff.1 hpi ▸ h₀
    | cast i ih =>
      rcases hpi.eq_or_lt with rfl | hlt
      · exact h₀
      · have hle : i.succ ≤ p := Fin.castSucc_lt_iff_succ_le.1 hlt
        have hi' := h.cut_le_of_le hi hp Fin.castSucc_lt_succ.le hle
        exact (hC i hi hi').2 (ih hi' hle)

end IsSteps

end LanglandsStatement.ChainSteps
