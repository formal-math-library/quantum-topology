import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Skein systems on a cube

The diagrams with a given shadow and `n` crossings form a cube: a diagram is given by choosing at
each crossing which of the two strands is on top.  A skein relation
`α * f (ε with x positive) - β * f (ε with x negative) = z * g x ε`, with two units `α` and `β`
of the ring, relates the values of a function `f` at the two ends of each edge of the cube, where
`g x ε` stands for the contribution of the smoothings at the crossing `x`.  For the HOMFLY-PT
polynomial `α = a` and `β = a⁻¹`; for Kauffman's invariant of regular isotopy and for its
Dubrovnik form `α = 1`, `β = ∓1` and `g x ε` is a combination of the values of the two smoothings.

This file proves uniqueness for such systems: two functions that satisfy the relations with the
same right-hand sides along the edges of a face of the cube, and agree at one vertex of the face,
agree on the whole face (`LinkPoly.SkeinCube.eq_on_face`).  For three coordinates, the crossings
of a triangle, two systems whose right-hand sides agree where the three strands of the triangle
lie in three layers have solutions that agree at all such vertices as soon as they agree at one
of them (`LinkPoly.SkeinCube.eq_of_hexagon`).
-/

namespace LinkPoly

namespace SkeinCube

open Function

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- The skein relation of the function `f` along the edge of the cube through the vertex `ε` in
the direction `x`: `p x` is the value of the coordinate `x` for which the crossing is positive,
and `g x ε` is the contribution of the smoothings. -/
def Rel (α β : Rˣ) (z : R) (p : ι → Bool) (g : ι → (ι → Bool) → R) (f : (ι → Bool) → R) (x : ι)
    (ε : ι → Bool) : Prop :=
  (α : R) * f (update ε x (p x)) - (β : R) * f (update ε x (!p x)) = z * g x ε

variable {α β : Rˣ} {z : R} {p : ι → Bool} {g : ι → (ι → Bool) → R}

/-- The value at the negative end of an edge, from the value at the positive end. -/
theorem Rel.neg_eq {f : (ι → Bool) → R} {x : ι} {ε : ι → Bool} (h : Rel α β z p g f x ε) :
    f (update ε x (!p x)) =
      ((β⁻¹ : Rˣ) : R) * ((α : R) * f (update ε x (p x)) - z * g x ε) := by
  have h1 : ((β⁻¹ : Rˣ) : R) * (β : R) = 1 := β.inv_mul
  unfold Rel at h
  linear_combination (-((β⁻¹ : Rˣ) : R)) * h - f (update ε x (!p x)) * h1

/-- The value at the positive end of an edge, from the value at the negative end. -/
theorem Rel.pos_eq {f : (ι → Bool) → R} {x : ι} {ε : ι → Bool} (h : Rel α β z p g f x ε) :
    f (update ε x (p x)) =
      ((α⁻¹ : Rˣ) : R) * ((β : R) * f (update ε x (!p x)) + z * g x ε) := by
  have h1 : ((α⁻¹ : Rˣ) : R) * (α : R) = 1 := α.inv_mul
  unfold Rel at h
  linear_combination ((α⁻¹ : Rˣ) : R) * h - f (update ε x (p x)) * h1

/-- Two functions that satisfy the relation along one edge, with the same right-hand side, and
agree at one end of the edge agree at the other end. -/
theorem Rel.eq_of_eq {f f' : (ι → Bool) → R} {x : ι} {ε : ι → Bool} (h : Rel α β z p g f x ε)
    (h' : Rel α β z p g f' x ε) (b : Bool) (hb : f (update ε x b) = f' (update ε x b)) :
    f (update ε x (!b)) = f' (update ε x (!b)) := by
  by_cases hbp : b = p x
  · subst hbp
    rw [h.neg_eq, h'.neg_eq, hb]
  · have hb' : (!b) = p x := by
      revert hbp
      cases b <;> cases p x <;> simp
    have hb'' : b = !p x := by
      rw [← hb', Bool.not_not]
    rw [hb', h.pos_eq, h'.pos_eq, ← hb'', hb]

/-- Uniqueness on a face of the cube: two functions that satisfy the relations, with the same
right-hand sides, along all edges of the face through `ε₀` spanned by the directions in `S`, and
agree at `ε₀`, agree on the whole face. -/
theorem eq_on_face {f f' : (ι → Bool) → R} (S : Finset ι) (ε₀ : ι → Bool)
    (h : ∀ x ∈ S, ∀ ε : ι → Bool, (∀ y, y ∉ S → ε y = ε₀ y) → Rel α β z p g f x ε)
    (h' : ∀ x ∈ S, ∀ ε : ι → Bool, (∀ y, y ∉ S → ε y = ε₀ y) → Rel α β z p g f' x ε)
    (h₀ : f ε₀ = f' ε₀) (ε : ι → Bool) (hε : ∀ y, y ∉ S → ε y = ε₀ y) : f ε = f' ε := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    have : ε = ε₀ := funext fun y => hε y (Finset.notMem_empty y)
    rw [this, h₀]
  | insert y S hy ih =>
    have hε' : ∀ y', y' ∉ S → update ε y (ε₀ y) y' = ε₀ y' := by
      intro y' hy'
      by_cases hyy : y' = y
      · subst hyy
        rw [update_self]
      · rw [update_of_ne hyy]
        exact hε y' (by simp [hyy, hy'])
    have key : f (update ε y (ε₀ y)) = f' (update ε y (ε₀ y)) := by
      apply ih _ _ _ hε'
      · intro x hx ε₁ hε₁
        exact h x (Finset.mem_insert_of_mem hx) ε₁ fun y' hy' =>
          hε₁ y' fun hmem => hy' (by simp [hmem])
      · intro x hx ε₁ hε₁
        exact h' x (Finset.mem_insert_of_mem hx) ε₁ fun y' hy' =>
          hε₁ y' fun hmem => hy' (by simp [hmem])
    by_cases hc : ε y = ε₀ y
    · rw [← hc, update_eq_self] at key
      exact key
    · have hny : ε y = !ε₀ y := by
        revert hc
        cases ε y <;> cases ε₀ y <;> simp
      have h1 := h y (Finset.mem_insert_self y S) ε hε
      have h2 := h' y (Finset.mem_insert_self y S) ε hε
      have h3 := h1.eq_of_eq h2 (ε₀ y) key
      rw [← hny, update_eq_self] at h3
      exact h3

/-- The six states of a triangle whose strands lie in three layers are joined by changes of
one crossing between two neighbouring layers: a property of triples of truth values that holds
for one triple whose entries are not all equal, and passes from a triple to the triple with one
entry changed whenever the other two entries differ, holds for all triples whose entries are not
all equal. -/
theorem hexagon_induction (Q : Bool → Bool → Bool → Prop)
    (t1 : ∀ α β γ, β ≠ γ → Q α β γ → Q (!α) β γ)
    (t2 : ∀ α β γ, γ ≠ α → Q α β γ → Q α (!β) γ)
    (t3 : ∀ α β γ, α ≠ β → Q α β γ → Q α β (!γ))
    {α₀ β₀ γ₀ : Bool} (h₀ : ¬ (α₀ = β₀ ∧ β₀ = γ₀)) (hQ : Q α₀ β₀ γ₀) {α β γ : Bool}
    (h : ¬ (α = β ∧ β = γ)) : Q α β γ := by
  have c01 : Q true false false → Q true true false := t2 _ _ _ (by decide)
  have c12 : Q true true false → Q false true false := t1 _ _ _ (by decide)
  have c23 : Q false true false → Q false true true := t3 _ _ _ (by decide)
  have c34 : Q false true true → Q false false true := t2 _ _ _ (by decide)
  have c45 : Q false false true → Q true false true := t1 _ _ _ (by decide)
  have c50 : Q true false true → Q true false false := t3 _ _ _ (by decide)
  have to0 : Q α₀ β₀ γ₀ → Q true false false := by
    cases α₀ <;> cases β₀ <;> cases γ₀
    · exact absurd ⟨rfl, rfl⟩ h₀
    · exact fun h => c50 (c45 h)
    · exact fun h => c50 (c45 (c34 (c23 h)))
    · exact fun h => c50 (c45 (c34 h))
    · exact fun h => h
    · exact fun h => c50 h
    · exact fun h => c50 (c45 (c34 (c23 (c12 h))))
    · exact absurd ⟨rfl, rfl⟩ h₀
  have q0 := to0 hQ
  cases α <;> cases β <;> cases γ
  · exact absurd ⟨rfl, rfl⟩ h
  · exact c34 (c23 (c12 (c01 q0)))
  · exact c12 (c01 q0)
  · exact c23 (c12 (c01 q0))
  · exact q0
  · exact c45 (c34 (c23 (c12 (c01 q0))))
  · exact c01 q0
  · exact absurd ⟨rfl, rfl⟩ h

/-- A function that satisfies the relation along an edge satisfies it with any right-hand side
that has the same value on that edge. -/
theorem Rel.congr_right {g g' : ι → (ι → Bool) → R} {f : (ι → Bool) → R} {x : ι} {ε : ι → Bool}
    (h : Rel α β z p g f x ε) (hg : g' x ε = g x ε) : Rel α β z p g' f x ε := by
  unfold Rel at h ⊢
  rw [hg]
  exact h

/-- **Two skein systems that agree around a triangle.**  Let `a`, `b`, `c` be three coordinates
of the cube, the crossings of a triangle, and call a vertex layered when the three truth values
`ka == ε a`, `kb == ε b`, `kc == ε c`, which say which strand is on top at the three crossings,
are not all equal.  Let `f₁` and `f₂` satisfy skein relations along all edges, with right-hand
sides `g₁` and `g₂` that agree on the edges in the other directions at layered vertices, and on
the edges in the direction of one of the three coordinates whenever the truth values of the
other two differ.  If `f₁` and `f₂` agree at one layered vertex, they agree at all layered
vertices. -/
theorem eq_of_hexagon [Fintype ι] {g₁ g₂ : ι → (ι → Bool) → R} {f₁ f₂ : (ι → Bool) → R}
    (h₁ : ∀ x ε, Rel α β z p g₁ f₁ x ε) (h₂ : ∀ x ε, Rel α β z p g₂ f₂ x ε) {a b c : ι}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ka kb kc : Bool)
    (hface : ∀ x, x ≠ a → x ≠ b → x ≠ c → ∀ ε : ι → Bool,
      ¬ ((ka == ε a) = (kb == ε b) ∧ (kb == ε b) = (kc == ε c)) → g₁ x ε = g₂ x ε)
    (hA : ∀ ε : ι → Bool, (kb == ε b) ≠ (kc == ε c) → g₁ a ε = g₂ a ε)
    (hB : ∀ ε : ι → Bool, (kc == ε c) ≠ (ka == ε a) → g₁ b ε = g₂ b ε)
    (hC : ∀ ε : ι → Bool, (ka == ε a) ≠ (kb == ε b) → g₁ c ε = g₂ c ε)
    {ε₀ : ι → Bool} (hlay₀ : ¬ ((ka == ε₀ a) = (kb == ε₀ b) ∧ (kb == ε₀ b) = (kc == ε₀ c)))
    (h₀ : f₁ ε₀ = f₂ ε₀) (ε : ι → Bool)
    (hlay : ¬ ((ka == ε a) = (kb == ε b) ∧ (kb == ε b) = (kc == ε c))) : f₁ ε = f₂ ε := by
  have key : ∀ k u v : Bool, (k == u) = (k == v) → u = v := by decide
  have knot : ∀ k u : Bool, (k == !u) = !(k == u) := by decide
  have toggle : ∀ (x : ι) (ε : ι → Bool), g₁ x ε = g₂ x ε →
      f₁ (update ε x (!ε x)) = f₂ (update ε x (!ε x)) → f₁ ε = f₂ ε := by
    intro x ε hg hf
    have := (h₁ x ε).eq_of_eq ((h₂ x ε).congr_right hg) (!ε x) hf
    rwa [Bool.not_not, update_eq_self] at this
  refine hexagon_induction
    (fun u v w => ∀ ε : ι → Bool, (ka == ε a) = u → (kb == ε b) = v → (kc == ε c) = w →
      f₁ ε = f₂ ε) ?_ ?_ ?_ hlay₀ ?_ hlay ε rfl rfl rfl
  · intro u v w hvw ih ε hu hv hw
    refine toggle a ε (hA ε (by rw [hv, hw]; exact hvw)) (ih _ ?_ ?_ ?_)
    · rw [update_self, knot, hu, Bool.not_not]
    · rw [update_of_ne hab.symm, hv]
    · rw [update_of_ne hac.symm, hw]
  · intro u v w hwu ih ε hu hv hw
    refine toggle b ε (hB ε (by rw [hw, hu]; exact hwu)) (ih _ ?_ ?_ ?_)
    · rw [update_of_ne hab, hu]
    · rw [update_self, knot, hv, Bool.not_not]
    · rw [update_of_ne hbc.symm, hw]
  · intro u v w huv ih ε hu hv hw
    refine toggle c ε (hC ε (by rw [hu, hv]; exact huv)) (ih _ ?_ ?_ ?_)
    · rw [update_of_ne hac, hu]
    · rw [update_of_ne hbc, hv]
    · rw [update_self, knot, hw, Bool.not_not]
  · intro ε hu hv hw
    have ea : ε a = ε₀ a := key _ _ _ hu
    have eb : ε b = ε₀ b := key _ _ _ hv
    have ec : ε c = ε₀ c := key _ _ _ hw
    have hS : ∀ (ε₁ : ι → Bool),
        (∀ y, y ∉ Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c) → ε₁ y = ε₀ y) →
        ¬ ((ka == ε₁ a) = (kb == ε₁ b) ∧ (kb == ε₁ b) = (kc == ε₁ c)) := by
      intro ε₁ hε₁
      rw [hε₁ a (by simp), hε₁ b (by simp), hε₁ c (by simp)]
      exact hlay₀
    refine eq_on_face (Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c) ε₀
      (fun x _ ε₁ _ => h₁ x ε₁) (fun x hx ε₁ hε₁ => ?_) h₀ ε ?_
    · have hx' := (Finset.mem_filter.mp hx).2
      exact (h₂ x ε₁).congr_right (hface x hx'.1 hx'.2.1 hx'.2.2 ε₁ (hS ε₁ hε₁))
    · intro y hy
      have : ¬ (y ≠ a ∧ y ≠ b ∧ y ≠ c) := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      by_cases h1 : y = a
      · rw [h1, ea]
      · by_cases h2 : y = b
        · rw [h2, eb]
        · by_cases h3 : y = c
          · rw [h3, ec]
          · exact absurd ⟨h1, h2, h3⟩ this

end SkeinCube

end LinkPoly
