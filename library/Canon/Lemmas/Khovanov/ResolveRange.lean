/-
The chains of a diagram smoothed at three crossings, and sums of parts given by supports.
-/
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram

/-!
# The chains of a diagram smoothed at three crossings

The chains of a diagram with some crossings smoothed are chains of the diagram through
`KhovanovB.resolveIncl`.  Their range consists of the chains supported on the enhanced states
whose state has the given values at the smoothed crossings.

## Main results

* `KhovanovB.mem_range_resolveIncl_comp₃`: the range of three successive inclusions, the second
  and the third crossing being named in the diagrams smoothed so far.
* `KhovanovB.mem_range_resolveIncl_last_three`: the same when the three crossings are the last
  three of the diagram, smoothed from the last one on, in terms of their places in the diagram.
* `KhovanovB.mem_sup_iff_of_support`: the sum of two submodules of functions, each given by a
  condition on the support, is given by the disjunction of the two conditions.
-/

namespace KhovanovB

open Diagram

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- The chains of a diagram smoothed at three crossings are the chains of the diagram over the
states with the given smoothings at the three crossings. -/
theorem mem_range_resolveIncl_comp₃ {c : D.Crossing} {e₁ : Bool}
    {k : (D.resolve c e₁).Crossing} {e₂ : Bool} {k' : ((D.resolve c e₁).resolve k e₂).Crossing}
    {e₃ : Bool} {f : EnhancedState D → R} :
    f ∈ LinearMap.range (resolveIncl R D c e₁ ∘ₗ resolveIncl R (D.resolve c e₁) k e₂ ∘ₗ
        resolveIncl R ((D.resolve c e₁).resolve k e₂) k' e₃) ↔
      ∀ S, f S ≠ 0 → S.state c = e₁ ∧ S.state (PD.skip c k) = e₂ ∧
        S.state (PD.skip c (PD.skip k k')) = e₃ := by
  constructor
  · rintro ⟨y, rfl⟩ S hS
    have h1 : S.state c = e₁ := (mem_range_resolveIncl R).1 ⟨_, rfl⟩ S hS
    refine ⟨h1, ?_⟩
    rw [LinearMap.comp_apply, resolveIncl_apply, if_pos h1] at hS
    exact mem_range_resolveIncl_comp.1 ⟨y, rfl⟩ (S.restrict c e₁) hS
  · intro h
    obtain ⟨g, rfl⟩ := (mem_range_resolveIncl R).2 fun S hS => (h S hS).1
    obtain ⟨y, rfl⟩ := (mem_range_resolveIncl_comp (D := D.resolve c e₁) (c := k) (e := e₂)
      (k := k') (e' := e₃) (f := g)).2 fun x hx => by
        have h2 := (h x.lift (by rwa [resolveIncl_apply_lift])).2
        exact ⟨(x.lift_state_skip k).symm.trans h2.1,
          (x.lift_state_skip (PD.skip k k')).symm.trans h2.2⟩
    exact ⟨y, rfl⟩

/-- The chains of a diagram smoothed at its last three crossings `a`, `b`, `c`, the last one
first: they are the chains of the diagram over the states with the given smoothings at the three
crossings.  The crossings `b` and `a` are named by their places `b₁`, `a₂` in the diagrams
smoothed so far, which are their places in `D`. -/
theorem mem_range_resolveIncl_last_three (D : PD) (a b c : Fin D.numCrossings)
    (ha : (a : ℕ) + 3 = D.numCrossings) (hb : (b : ℕ) + 2 = D.numCrossings)
    (hc : (c : ℕ) + 1 = D.numCrossings) (b₁ : Fin (D.resolve c false).numCrossings)
    (hb₁ : (b₁ : ℕ) = b) (eb : Bool) (a₂ : Fin ((D.resolve c false).resolve b₁ eb).numCrossings)
    (ha₂ : (a₂ : ℕ) = a) (ea : Bool) (f : EnhancedState D → R) :
    f ∈ LinearMap.range (resolveIncl R D c false ∘ₗ resolveIncl R (D.resolve c false) b₁ eb ∘ₗ
        resolveIncl R ((D.resolve c false).resolve b₁ eb) a₂ ea) ↔
      ∀ S, f S ≠ 0 → S.state c = false ∧ S.state b = eb ∧ S.state a = ea := by
  have h1 : PD.skip c b₁ = b :=
    Fin.ext ((PD.skip_val c b₁).trans ((if_pos (by omega)).trans hb₁))
  have h3 : (PD.skip b₁ a₂ : ℕ) = a :=
    (PD.skip_val b₁ a₂).trans ((if_pos (by omega)).trans ha₂)
  have h2 : PD.skip c (PD.skip b₁ a₂) = a :=
    Fin.ext ((PD.skip_val c (PD.skip b₁ a₂)).trans
      ((if_pos (lt_of_eq_of_lt h3 (by omega))).trans h3))
  rw [mem_range_resolveIncl_comp₃, h1, h2]

/-- The sum of two submodules of functions, each consisting of the functions that vanish outside
a given set, consists of the functions that vanish outside the union of the two sets. -/
theorem mem_sup_iff_of_support {ι : Type*} (A B : ι → Prop) (P Q : Submodule R (ι → R))
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → A x) (hQ : ∀ f, f ∈ Q ↔ ∀ x, f x ≠ 0 → B x)
    (f : ι → R) : f ∈ P ⊔ Q ↔ ∀ x, f x ≠ 0 → A x ∨ B x := by
  classical
  constructor
  · intro hf x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hf
    by_cases hpx : p x = 0
    · refine Or.inr ((hQ q).1 hq x fun hqx => hx ?_)
      rw [Pi.add_apply, hpx, hqx, add_zero]
    · exact Or.inl ((hP p).1 hp x hpx)
  · intro h
    refine Submodule.mem_sup.2 ⟨fun x => if A x then f x else 0, (hP _).2 fun x hx => ?_,
      fun x => if A x then 0 else f x, (hQ _).2 fun x hx => ?_, funext fun x => ?_⟩
    · by_contra hA
      exact hx (if_neg hA)
    · by_cases hA : A x
      · exact absurd (if_pos hA) hx
      · rw [if_neg hA] at hx
        exact (h x hx).resolve_left hA
    · by_cases hA : A x
      · rw [Pi.add_apply, if_pos hA, if_pos hA, add_zero]
      · rw [Pi.add_apply, if_neg hA, if_neg hA, zero_add]

end KhovanovB
