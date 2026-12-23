/-
Trivalent ribbon graphs by cyclic orders at finitely many vertices.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.Data.Set.Card
import Mathlib.Order.Circular

/-!
# Ribbon graphs and cyclic orders

A ribbon graph is a finite graph with a cyclic order of the edge ends at every vertex. This file
compares this description with `FockGoncharov.TrivalentRibbonGraph`, where one permutation of the
edge ends carries all the cyclic orders and the vertices are its cycles: a trivalent ribbon graph
has finitely many vertices exactly when it has finitely many edges, cyclic orders of three edge ends
at each vertex are those of exactly one trivalent ribbon graph, and every trivalent ribbon graph
comes from cyclic orders at its vertices.

See more: Fock–Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*, 3.

## Main results

* `FurtherNotions.FockGoncharov.finite_vertices_iff`: finitely many vertices and finitely many edges.
* `FurtherNotions.FockGoncharov.existsUnique_of_circularOrder`: the graph of given cyclic orders.
* `FurtherNotions.FockGoncharov.exists_circularOrder`: the cyclic orders of a given graph.
-/

namespace FurtherNotions.FockGoncharov

open _root_.FockGoncharov

variable {E V : Type*}

section Vertices

variable (Γ : TrivalentRibbonGraph E)

/-- The edge ends at the vertex of `d`. -/
theorem sameCycle_iff (d d' : E × Bool) :
    Γ.rot.SameCycle d d' ↔ d' = d ∨ d' = Γ.rot d ∨ d' = Γ.rot (Γ.rot d) := by
  constructor
  · rintro ⟨i, rfl⟩
    have h3 : Γ.rot ^ (3 : ℤ) = 1 := Equiv.ext Γ.rot_rot_rot
    have hi : (Γ.rot ^ i) d = (Γ.rot ^ (i % 3)) d := by
      conv_lhs => rw [← Int.emod_add_mul_ediv i 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [hi]
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;> rw [h]
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **A trivalent ribbon graph has finitely many vertices exactly when it has finitely many
edges.** -/
theorem finite_vertices_iff :
    Finite (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) ↔ Finite E := by
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  have hs : Function.Surjective fun x : Quotient (Equiv.Perm.SameCycle.setoid Γ.rot) × Fin 3 =>
      (Γ.rot ^ x.2.1) x.1.out := fun d => by
    rcases (sameCycle_iff Γ _ d).1 (@Quotient.exact _ (Equiv.Perm.SameCycle.setoid Γ.rot) _ _
      (Quotient.out_eq (Quotient.mk _ d))) with h | h | h
    exacts [⟨(_, 0), h.symm⟩, ⟨(_, 1), h.symm⟩, ⟨(_, 2), h.symm⟩]
  have := Finite.of_surjective _ hs
  exact Finite.of_surjective (Prod.fst : E × Bool → E) fun e => ⟨(e, false), rfl⟩

end Vertices

/-- A cyclic order of three points is a fixed-point-free permutation of order three: the
permutation that sends every point to the next one. -/
theorem exists_perm_of_card_eq_three {α : Type*} [CircularOrder α] (h : Nat.card α = 3) :
    ∃ r : Equiv.Perm α, (∀ x, r (r (r x)) = x) ∧ (∀ x, r x ≠ x) ∧
      ∀ x y z, sbtw x y z ↔ y = r x ∧ z = r y := by
  classical
  rw [← Set.ncard_univ, Set.ncard_eq_three] at h
  obtain ⟨a, b, c, hab, hac, hbc, hu⟩ := h
  wlog hs : sbtw a b c generalizing b c
  · refine this c b hac hab hbc.symm (hu.trans (by rw [Set.pair_comm]))
      (sbtw_iff_not_btw.2 fun h => ?_)
    have h' : btw c b a := by_contra fun h' => hs (sbtw_iff_not_btw.2 h')
    rcases btw_antisymm h.cyclic_right h' with h | h | h
    exacts [hab h, hbc h, hac h.symm]
  have hmem : ∀ x, x = a ∨ x = b ∨ x = c := fun x => by
    have : x ∈ (Set.univ : Set α) := Set.mem_univ x
    rwa [hu] at this
  obtain ⟨r, ha, hb, hc⟩ : ∃ r : Equiv.Perm α, r a = b ∧ r b = c ∧ r c = a :=
    ⟨Equiv.swap a b * Equiv.swap b c, by simp [Equiv.swap_apply_of_ne_of_ne hab hac],
      by simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm], by simp⟩
  have h3 : ∀ x, r (r (r x)) = x := fun x => by
    rcases hmem x with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have hr : ∀ x, sbtw x (r x) (r (r x)) := fun x => by
    rcases hmem x with rfl | rfl | rfl
    exacts [by rwa [ha, hb], by simpa [hb, hc] using hs.cyclic_left,
      by simpa [hc, ha] using hs.cyclic_right]
  have hx : ∀ x y, y = x ∨ y = r x ∨ y = r (r x) := fun x y => by
    rcases hmem x with rfl | rfl | rfl <;> rcases hmem y with rfl | rfl | rfl <;> simp [ha, hb, hc]
  refine ⟨r, h3, fun x hx' => ?_, fun x y z => ⟨fun h => ?_, ?_⟩⟩
  · have := hr x
    rw [hx'] at this
    exact sbtw_irrefl_left this
  · rcases hx x y with rfl | hy | rfl
    · exact absurd h sbtw_irrefl_left
    · refine ⟨hy, ?_⟩
      rcases hx x z with rfl | hz | hz
      · exact absurd h sbtw_irrefl_left_right
      · rw [hy, hz] at h
        exact absurd h sbtw_irrefl_right
      · rw [hz, hy]
    · rcases hx x z with rfl | rfl | rfl
      · exact absurd h sbtw_irrefl_left_right
      · exact absurd h (sbtw_asymm (hr x).cyclic_left)
      · exact absurd h sbtw_irrefl_right
  · rintro ⟨rfl, rfl⟩
    exact hr x

/-- **Cyclic orders give a ribbon graph.** When the edge ends are attached to vertices, three at
each, and every vertex has a cyclic order of its edge ends, there is exactly one trivalent ribbon
graph whose rotation sends each edge end to the next one at the same vertex. -/
theorem existsUnique_of_circularOrder (vertex : E × Bool → V)
    [∀ v, CircularOrder {d // vertex d = v}] (h : ∀ v, Nat.card {d // vertex d = v} = 3) :
    ∃! Γ : TrivalentRibbonGraph E, ∀ d, ∃ (h₁ : vertex (Γ.rot d) = vertex d)
      (h₂ : vertex (Γ.rot (Γ.rot d)) = vertex d),
      sbtw (⟨d, rfl⟩ : {d' // vertex d' = vertex d}) ⟨Γ.rot d, h₁⟩ ⟨Γ.rot (Γ.rot d), h₂⟩ := by
  choose r hr hne hs using fun v => exists_perm_of_card_eq_three (h v)
  set f := Equiv.sigmaFiberEquiv vertex with hf
  set ρ : Equiv.Perm (E × Bool) := f.permCongr (Equiv.sigmaCongrRight r) with hρ
  have key : ∀ v (x : {d // vertex d = v}), ρ x = (r v x : E × Bool) := fun v x => by
    have hx : f.symm x = ⟨v, x⟩ := (Equiv.symm_apply_eq f).2 rfl
    rw [hρ, Equiv.permCongr_apply, hx]
    rfl
  have key' : ∀ d, ρ d = (r (vertex d) ⟨d, rfl⟩ : E × Bool) := fun d => key _ ⟨d, rfl⟩
  refine ⟨⟨ρ, fun d => ?_, fun d hd => ?_⟩, fun d => ?_, fun Γ hΓ => ?_⟩
  · rw [key' d, key, key, hr]
  · exact hne _ ⟨d, rfl⟩ (Subtype.ext ((key' d).symm.trans hd))
  · have h₁ : ρ (ρ d) = (r (vertex d) (r (vertex d) ⟨d, rfl⟩) : E × Bool) := by
      rw [key' d, key]
    have h₂ : vertex (ρ d) = vertex d := key' d ▸ (r _ _).2
    have h₃ : (⟨ρ d, h₂⟩ : {d' // vertex d' = vertex d}) = r _ ⟨d, rfl⟩ := Subtype.ext (key' d)
    exact ⟨h₂, h₁ ▸ (r _ _).2, (hs _ _ _ _).2 ⟨h₃, Subtype.ext (h₁.trans (by rw [← h₃]))⟩⟩
  · have hrot : Γ.rot = ρ := Equiv.ext fun d => by
      obtain ⟨h₁, h₂, hd⟩ := hΓ d
      exact (congrArg Subtype.val ((hs _ _ _ _).1 hd).1).trans (key' d).symm
    cases Γ
    congr

/-- **Every ribbon graph comes from cyclic orders.** The vertices of a trivalent ribbon graph, the
cycles of its rotation, have three edge ends each, and these have a cyclic order in which the
rotation sends each edge end to the next one. -/
theorem exists_circularOrder (Γ : TrivalentRibbonGraph E) :
    ∃ _ : ∀ v, CircularOrder {d // Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d = v},
      (∀ v, Nat.card {d // Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d = v} = 3) ∧
        ∀ d, ∃ (h₁ : Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) (Γ.rot d) = Quotient.mk _ d)
          (h₂ : Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) (Γ.rot (Γ.rot d)) =
            Quotient.mk _ d),
          sbtw (⟨d, rfl⟩ : {d' // Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d' =
            Quotient.mk _ d}) ⟨Γ.rot d, h₁⟩ ⟨Γ.rot (Γ.rot d), h₂⟩ := by
  have h3 := Γ.rot_rot_rot
  have hr : ∀ d, Γ.rot (Γ.rot d) ≠ d := fun d h => Γ.rot_ne d ((congrArg Γ.rot h).symm.trans (h3 d))
  have hv : ∀ v (x y : {d // Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d = v}),
      y = x ∨ (y : E × Bool) = Γ.rot x ∨ (y : E × Bool) = Γ.rot (Γ.rot x) := fun v x y =>
    ((sameCycle_iff Γ _ _).1 (@Quotient.exact _ (Equiv.Perm.SameCycle.setoid Γ.rot) _ _
      (x.2.trans y.2.symm))).imp_left Subtype.ext
  refine ⟨fun v =>
    { btw := fun x y z => ¬((y : E × Bool) = Γ.rot z ∧ (x : E × Bool) = Γ.rot y)
      sbtw := fun x y z => (y : E × Bool) = Γ.rot x ∧ (z : E × Bool) = Γ.rot y
      btw_refl := fun x h => Γ.rot_ne _ h.1.symm
      btw_cyclic_left := fun h h' => h ⟨h'.2, by rw [h'.2, h'.1, h3]⟩
      sbtw_iff_btw_not_btw := fun {x y z} => ⟨fun h => ⟨fun h' => hr x ?_, not_not.2 h⟩,
        fun h => not_not.1 h.2⟩
      sbtw_trans_left := fun {x y z w} h h' => (Γ.rot_ne w ?_).elim
      btw_antisymm := fun {x y z} h h' => ?_
      btw_total := fun x y z => not_and_or.1 fun h => hr x ?_ }, fun v => ?_, fun d => ?_⟩
  · rw [← h.1, ← h'.2]
  · rw [← h'.2, h.2, h'.1]
  · rcases hv v x y with e | e | e
    · exact Or.inl e.symm
    · rcases hv v y z with e' | e' | e'
      · exact Or.inr (Or.inl e'.symm)
      · exact absurd ⟨e, e'⟩ h'
      · exact Or.inr (Or.inr (Subtype.ext (by rw [e', e, h3])))
    · rcases hv v y z with e' | e' | e'
      · exact Or.inr (Or.inl e'.symm)
      · exact Or.inr (Or.inr (Subtype.ext (by rw [e', e, h3])))
      · exact absurd ⟨by rw [e', h3], by rw [e, h3]⟩ h
  · rw [← h.2.1, ← h.1.2]
  · induction v using Quotient.inductionOn with | h d => ?_
    have hd : {d' | Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.rot) d' = Quotient.mk _ d} =
        {d, Γ.rot d, Γ.rot (Γ.rot d)} := Set.ext fun d' =>
      eq_comm.trans (Quotient.eq.trans (sameCycle_iff Γ d d'))
    exact (congrArg Set.ncard hd).trans (Set.ncard_eq_three.2
      ⟨d, _, _, (Γ.rot_ne d).symm, (hr d).symm, (Γ.rot_ne _).symm, rfl⟩)
  · exact ⟨Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩),
      Quotient.sound (Equiv.Perm.SameCycle.symm ⟨2, rfl⟩), rfl, rfl⟩

end FurtherNotions.FockGoncharov
