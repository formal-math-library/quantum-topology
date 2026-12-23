/-
Homotopy coherent diagrams are given by their maps on the nonempty sequences of morphisms.
-/
import Canon.HomotopyCoherent.Diagram

/-!
# Homotopy coherent diagrams on nonempty sequences

Vogt's homotopy coherent diagrams have a map for every sequence of `n ≥ 1` composable morphisms.
`HomotopyCoherentDiagram` has a map for the empty sequences too, the identity.  This file shows that
nothing is added: a family of maps on the nonempty sequences is that of a diagram exactly when it
satisfies the conditions (4.7) of Lawson, Lipshitz and Sarkar, and then of one diagram only.

## Main results

* `HomotopyCoherentDiagram.existsUnique_of_nonempty_iff`: the comparison.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {base : ∀ c, X c}

/-- The maps `F` on the nonempty sequences, with the identity on the empty ones. -/
private def extend (F : ∀ {x y : C} (p : Quiver.Path x y), p.length ≠ 0 →
      C((Fin (p.length - 1) → unitInterval) × X x, X y)) :
    ∀ {x y : C} (p : Quiver.Path x y), C((Fin (p.length - 1) → unitInterval) × X x, X y)
  | _, _, .nil => ⟨Prod.snd, continuous_snd⟩
  | _, _, .cons p f => F (p.cons f) (Nat.succ_ne_zero _)

private theorem extend_eq {F : ∀ {x y : C} (p : Quiver.Path x y), p.length ≠ 0 →
      C((Fin (p.length - 1) → unitInterval) × X x, X y)}
    {x y : C} (p : Quiver.Path x y) (hp : p.length ≠ 0) : extend F p = F p hp := by
  cases p with
  | nil => exact absurd rfl hp
  | cons p f => rfl

/-- **Homotopy coherent diagrams in the form of the source.**  Maps `F (fₙ, …, f₁)` on
`[0, 1]^(n - 1) × X x` for the sequences of `n ≥ 1` composable morphisms are those of a homotopy
coherent diagram, and then of exactly one, if and only if they preserve the base points and satisfy
(4.7): an identity may be left out, where a parameter is `0` the map is a composite, and where it is
`1` two morphisms may be composed. -/
theorem existsUnique_of_nonempty_iff (F : ∀ {x y : C} (p : Quiver.Path x y), p.length ≠ 0 →
      C((Fin (p.length - 1) → unitInterval) × X x, X y)) :
    (∃! D : HomotopyCoherentDiagram X base,
        ∀ {x y : C} (p : Quiver.Path x y) (hp : p.length ≠ 0), D.map p = F p hp) ↔
      (∀ {x y : C} (p : Quiver.Path x y) (hp : p.length ≠ 0) (t), F p hp (t, base x) = base y) ∧
      (∀ (x : C) (hp) (t) (a : X x), F (𝟙 x : x ⟶ x).toPath hp (t, a) = a) ∧
      (∀ {x y : C} (q : Quiver.Path x y) (hq : q.length ≠ 0) (hp) (t : ℕ → unitInterval) (a : X x),
        F ((𝟙 x : x ⟶ x).toPath.comp q) hp (fun j => t j, a) = F q hq (fun j => skip 0 t j, a)) ∧
      (∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (_ : p.length ≠ 0)
        (_ : q.length ≠ 0) (h₁) (h₂) (t : ℕ → unitInterval) (a : X x),
        F (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) h₁ (fun j => t j, a) =
          F (p.comp q) h₂ (fun j => merge (p.length - 1) t j, a)) ∧
      (∀ {x y : C} (p : Quiver.Path x y) (hp : p.length ≠ 0) (h) (t : ℕ → unitInterval) (a : X x),
        F (p.cons (𝟙 y)) h (fun j => t j, a) = F p hp (fun j => t j, a)) ∧
      (∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (hp : p.length ≠ 0)
        (hq : q.length ≠ 0) (h) (t : ℕ → unitInterval) (a : X x), t (p.length - 1) = 0 →
          F (p.comp q) h (fun j => t j, a) =
            F q hq (fun j => t (p.length + j), F p hp (fun j => t j, a))) ∧
      ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
        (h₁) (h₂) (t : ℕ → unitInterval) (a : X w), t p.length = 1 →
          F ((p.cons f).comp (g.toPath.comp q)) h₁ (fun j => t j, a) =
            F ((p.cons (f ≫ g)).comp q) h₂ (fun j => skip p.length t j, a) := by
  constructor
  · rintro ⟨D, hD, -⟩
    refine ⟨fun p hp t => ?_, fun x hp t a => ?_, fun q hq hp t a => ?_,
      fun p q hp hq h₁ h₂ t a => ?_, fun p hp h t a => ?_, fun p q hp hq h t a ht => ?_,
      fun p f g q h₁ h₂ t a ht => ?_⟩
    · rw [← hD, D.map_base]
    · rw [← hD]
      have h1 := D.map_id_last (Quiver.Path.nil : Quiver.Path x x) (fun _ => 0) a
      rw [D.map_nil] at h1
      refine Eq.trans (congrArg (fun t => D.map (𝟙 x : x ⟶ x).toPath (t, a)) ?_) h1
      exact funext fun j => j.elim0
    · rw [← hD, ← hD, D.map_id_first]
    · rw [← hD, ← hD, D.map_id_middle p q t a hp hq]
    · rw [← hD, ← hD, D.map_id_last]
    · rw [← hD, ← hD, ← hD, D.map_zero p q t a ht]
    · rw [← hD, ← hD, D.map_one p f g q t a ht]
  · rintro ⟨hbase, hid, hfirst, hmiddle, hlast, hzero, hone⟩
    have hcongr : ∀ {x y : C} (p q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x), p = q →
        extend F p (fun j => t j, a) = extend F q (fun j => t j, a) := by
      rintro x y p _ t a rfl
      rfl
    refine ⟨{
      map := extend F
      map_base := fun {x y} p t => ?_
      map_nil := fun x t a => rfl
      map_zero := fun {x y z} p q t a ht => ?_
      map_one := fun {w x y z z'} p f g q t a ht => ?_
      map_id_first := fun {x y} q t a => ?_
      map_id_middle := fun {x y z} p q t a hp hq => ?_
      map_id_last := fun {x y} p t a => ?_ }, fun p hp => extend_eq p hp, fun D hD => ?_⟩
    · cases p with
      | nil => rfl
      | cons p f => exact hbase _ _ t
    · cases q with
      | nil => rfl
      | cons q g =>
        cases p with
        | nil =>
          refine (hcongr _ (q.cons g) t a (Quiver.Path.nil_comp _)).trans ?_
          refine congrArg (fun s => extend F (q.cons g) (s, a)) (funext fun j => ?_)
          exact congrArg t (Nat.zero_add _).symm
        | cons p f => exact hzero (p.cons f) (q.cons g) (Nat.succ_ne_zero _) _ _ t a ht
    · rw [extend_eq _ (by simp), extend_eq _ (by simp), hone p f g q _ _ t a ht]
    · cases q with
      | nil => exact hid x _ _ a
      | cons q g => exact hfirst (q.cons g) _ _ t a
    · rw [extend_eq _ (by simp [hp]), extend_eq _ (by simp [hp]), hmiddle p q hp hq _ _ t a]
    · cases p with
      | nil => exact hid x _ _ a
      | cons p f => exact hlast (p.cons f) _ _ t a
    · have h1 : @D.map = @extend C _ X _ F := by
        funext x y p
        cases p with
        | nil => exact ContinuousMap.ext fun q => D.map_nil x q.1 q.2
        | cons p f => exact hD (p.cons f) _
      cases D
      cases h1
      rfl

end HomotopyCoherentDiagram
