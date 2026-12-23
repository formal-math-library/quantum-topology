/-
Scalars along the edges of a graph.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Scalars along the edges of a graph

Numbers at the points of valence two of a graph are made `1` by scalars at the ends of the edges,
up to one point in each component.

## Main results

* `FurtherNotions.SymbolWeight.exists_basePoint`: base points of the components.
* `FurtherNotions.SymbolWeight.exists_scaling`: the scalars.
-/

namespace FurtherNotions.SymbolWeight

variable {X : Type*} {R : X → X → Prop}

/-- Each component of a graph has a base point, from which all its other points have a neighbour
that is nearer.  If `P` fails somewhere in the component, it fails at the base point. -/
theorem exists_basePoint (hs : ∀ x y, R x y → R y x) (hi : ∀ x, ¬R x x) (P : X → Prop) :
    ∃ (b : X → X) (d : X → ℕ), (∀ w, b w ≠ w → ∃ x, R w x ∧ d x < d w) ∧
      ∀ w x, Relation.ReflTransGen R w x → b x = b w ∧ (P (b w) → P x) := by
  classical
  let G : SimpleGraph X := { Adj := R, symm := ⟨hs⟩, loopless := ⟨hi⟩ }
  let base : G.ConnectedComponent → X := fun c =>
    if h : ∃ x, G.connectedComponentMk x = c ∧ ¬P x then h.choose else c.out
  have hbase : ∀ c, G.connectedComponentMk (base c) = c := fun c => by
    by_cases h : ∃ x, G.connectedComponentMk x = c ∧ ¬P x
    · simp only [base, dif_pos h]
      exact h.choose_spec.1
    · simp only [base, dif_neg h]
      exact Quot.out_eq c
  refine ⟨fun w => base (G.connectedComponentMk w),
    fun w => G.dist w (base (G.connectedComponentMk w)), fun w hw => ?_, fun w x hwx => ?_⟩
  · obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact
      (hbase (G.connectedComponentMk w)).symm).exists_walk_length_eq_dist
    change base _ ≠ w at hw
    generalize hb : base (G.connectedComponentMk w) = b at p hp hw
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ x _ h p =>
      have e : G.connectedComponentMk x = G.connectedComponentMk w :=
        SimpleGraph.ConnectedComponent.sound h.symm.reachable
      refine ⟨x, h, ?_⟩
      simp only [e, hb]
      rw [← hp, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le p)
  · have e : G.connectedComponentMk x = G.connectedComponentMk w :=
      SimpleGraph.ConnectedComponent.sound ((SimpleGraph.reachable_iff_reflTransGen w x).2 hwx).symm
    refine ⟨congrArg base e, fun h => ?_⟩
    by_contra hx
    have hex : ∃ x, G.connectedComponentMk x = G.connectedComponentMk w ∧ ¬P x := ⟨x, e, hx⟩
    simp only [base, dif_pos hex] at h
    exact hex.choose_spec.2 h

/-- **Scalars along the edges of a graph.**  Nonzero numbers `q` are given at the points of valence
two.  The two ends of each edge get inverse scalars `t`, such that the scalars at the two germs of a
point and its number `q` have the product `1`, but for one point at most in each component; there is
none such if the component has a point of another valence. -/
theorem exists_scaling {k : Type*} [Field k] (hs : ∀ x y, R x y → R y x) (hi : ∀ x, ¬R x x)
    (hf : {w | {x | R w x}.ncard = 2}.Finite) {q : X → k}
    (hq : ∀ w, {x | R w x}.ncard = 2 → q w ≠ 0) :
    ∃ (t : X → X → k) (b : X → X), (∀ w x, t w x * t x w = 1) ∧
      (∀ w, {x | R w x}.ncard = 2 → b w ≠ w → ∀ x y, x ≠ y → R w x → R w y →
        t w x * t w y * q w = 1) ∧
      ∀ w x, Relation.ReflTransGen R w x → b x = b w ∧
        ({x | R (b w) x}.ncard = 2 → {y | R x y}.ncard = 2) := by
  classical
  obtain ⟨b, d, hd, hb⟩ := exists_basePoint hs hi fun w => {x | R w x}.ncard = 2
  suffices h : ∀ S : Finset {w | {x | R w x}.ncard = 2 ∧ b w ≠ w}, ∃ t : X → X → k,
      (∀ w x, t w x * t x w = 1) ∧ ∀ w ∈ S, ∀ x y, x ≠ y → R w x → R w y →
        t w x * t w y * q w = 1 by
    have : Finite {w | {x | R w x}.ncard = 2 ∧ b w ≠ w} := hf.subset fun w hw => hw.1
    have := Fintype.ofFinite {w | {x | R w x}.ncard = 2 ∧ b w ≠ w}
    obtain ⟨t, ht, h⟩ := h Finset.univ
    exact ⟨t, b, ht, fun w h2 hw => h ⟨w, h2, hw⟩ (Finset.mem_univ _), hb⟩
  intro S
  refine Finset.induction_on_min_value (fun w : {w | {x | R w x}.ncard = 2 ∧ b w ≠ w} => d w.1) S
    ⟨fun _ _ => 1, by simp, by simp⟩ ?_
  rintro ⟨a, ha2, hab⟩ S ha hS ⟨t, ht, h⟩
  obtain ⟨y, hay, hy⟩ := hd a hab
  have hne : a ≠ y := fun e => hi a (by rwa [← e] at hay)
  obtain ⟨z, hz, hyz⟩ : ∃ z, {x | R a x} = {y, z} ∧ y ≠ z := by
    obtain ⟨x, z, hxz, e⟩ := Set.ncard_eq_two.1 ha2
    rcases e.subset hay with rfl | rfl
    · exact ⟨z, e, hxz⟩
    · exact ⟨x, e.trans (Set.pair_comm _ _), hxz.symm⟩
  have h0 : t a y * t a z * q a ≠ 0 := mul_ne_zero (mul_ne_zero
    (left_ne_zero_of_mul_eq_one (ht a y)) (left_ne_zero_of_mul_eq_one (ht a z))) (hq a ha2)
  set c := t a y * t a z * q a with hc
  let s : X → X → k := fun w x => if w = a ∧ x = y then c⁻¹ else if w = y ∧ x = a then c else 1
  refine ⟨fun w x => s w x * t w x, fun w x => ?_, fun w hw x x' hx hwx hwx' => ?_⟩
  · have : s w x * s x w = 1 := by
      by_cases h₁ : w = a ∧ x = y
      · obtain ⟨rfl, rfl⟩ := h₁
        simp [s, hne, h0]
      · by_cases h₂ : w = y ∧ x = a
        · obtain ⟨rfl, rfl⟩ := h₂
          simp [s, hne.symm, h0]
        · simp [s, h₁, h₂, and_comm (a := x = _)]
    rw [mul_mul_mul_comm, this, ht, one_mul]
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · have hs1 : s a y = c⁻¹ := by simp [s]
      have hs2 : s a z = 1 := by simp [s, hyz.symm, hne]
      rcases hz.subset hwx with rfl | rfl <;> rcases hz.subset hwx' with rfl | rfl
      · exact absurd rfl hx
      · simp only [hs1, hs2]
        linear_combination c⁻¹ * hc.symm + inv_mul_cancel₀ h0
      · simp only [hs1, hs2]
        linear_combination c⁻¹ * hc.symm + inv_mul_cancel₀ h0
      · exact absurd rfl hx
    · have h1 : w.1 ≠ a := fun e => ha (by convert hw; exact e.symm)
      have h2 : w.1 ≠ y := fun e => (hS w hw).not_gt (by rw [e]; exact hy)
      simpa [s, h1, h2] using h w hw x x' hx hwx hwx'

end FurtherNotions.SymbolWeight
