/-
The vertices of a flipped trivalent ribbon graph.
-/
import Canon.FockGoncharov.Flip

/-!
# The vertices of a flipped ribbon graph

The flip of a trivalent ribbon graph at an edge `k` changes the two vertices of `k` and no other
vertex. The end `(k, b)` is followed by the last end of its old vertex, by the first end of the
other old vertex, and by itself.

## Main results

* `Published2.Links.FockGoncharov.flip_rot`: the new vertices.
* `Published2.Links.FockGoncharov.flip_rot_of_ne`: the other vertices.
-/

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

namespace Published2.Links.FockGoncharov

/-- Two trivalent ribbon graphs with the same rotation are equal. -/
theorem eq_of_rot_eq {E : Type*} {Γ Γ' : TrivalentRibbonGraph E} (h : ∀ d, Γ.rot d = Γ'.rot d) :
    Γ = Γ' := by
  obtain ⟨r, _, _⟩ := Γ
  obtain ⟨r', _, _⟩ := Γ'
  obtain rfl : r = r' := Equiv.ext h
  rfl

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {k : E}

/-- The flip at an edge that is no loop renames the four outer ends `p, q, r, s` of the edge as
`q, r, s, p` and keeps the other ends. -/
theorem exists_flip_eq_conj (h : ¬ Γ.IsLoop k) : ∃ g : Equiv.Perm (E × Bool),
    (∀ x, (Γ.flip k).rot (g x) = g (Γ.rot x)) ∧ (∀ b, g (k, b) = (k, b)) ∧
      (∀ b, g (Γ.rot (k, b)) = Γ.rot (Γ.rot (k, b))) ∧
      (∀ b, g (Γ.rot (Γ.rot (k, b))) = Γ.rot (k, !b)) ∧
      ∀ x, (∀ b, x ≠ Γ.rot (k, b) ∧ x ≠ Γ.rot (Γ.rot (k, b))) → g x = x := by
  have hab : ((k, false) : E × Bool) ≠ (k, true) := by simp
  have h1 : Γ.rot (k, false) ≠ (k, true) := fun e => h (Or.inl e)
  have h2 : Γ.rot (k, true) ≠ (k, false) := fun e => h (Or.inr e)
  have h3 : Γ.rot (Γ.rot (k, false)) ≠ (k, true) := fun e => h2 (by rw [← e, Γ.rot_rot_rot])
  have h4 : Γ.rot (Γ.rot (k, true)) ≠ (k, false) := fun e => h1 (by rw [← e, Γ.rot_rot_rot])
  have h5 : ∀ x, Γ.rot (Γ.rot x) ≠ x := fun x e => Γ.rot_ne x (by
    conv_lhs => rw [← e]
    exact Γ.rot_rot_rot x)
  have hpq : Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, false)) := (Γ.rot_ne _).symm
  have hpr : Γ.rot (k, false) ≠ Γ.rot (k, true) := fun e => hab (Γ.rot.injective e)
  have hps : Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, true)) := fun e => h2 (Γ.rot.injective e).symm
  have hqr : Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (k, true) := fun e => h1 (Γ.rot.injective e)
  have hqs : Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (Γ.rot (k, true)) := fun e =>
    hpr (Γ.rot.injective e)
  have hrs : Γ.rot (k, true) ≠ Γ.rot (Γ.rot (k, true)) := (Γ.rot_ne _).symm
  have hconj : Γ.flip k = Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
    Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
    Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := if_neg h
  refine ⟨Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
    Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
    Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))), fun x => ?_, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · rw [hconj]
    simp [TrivalentRibbonGraph.conj]
  · rintro (_ | _)
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
        Equiv.swap_apply_of_ne_of_ne (h5 _).symm h2.symm,
        Equiv.swap_apply_of_ne_of_ne (Γ.rot_ne _).symm (h5 _).symm]
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Γ.rot_ne _).symm (h5 _).symm,
        Equiv.swap_apply_of_ne_of_ne h3.symm (Γ.rot_ne _).symm,
        Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
  · rintro (_ | _)
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hpr hps, Equiv.swap_apply_of_ne_of_ne hpq hpr,
        Equiv.swap_apply_left]
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hqs.symm hrs.symm,
        Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]
  · rintro (_ | _)
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hqr hqs, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm, Bool.not_false]
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right, Bool.not_true]
  · simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hx true).1 (hx true).2,
      Equiv.swap_apply_of_ne_of_ne (hx false).2 (hx true).1,
      Equiv.swap_apply_of_ne_of_ne (hx false).1 (hx false).2]

/-- The new vertex of the end `(k, b)` of a flipped edge: this end, the last end of its old vertex
and the first end of the other old vertex. -/
theorem flip_rot (h : ¬ Γ.IsLoop k) (b : Bool) :
    (Γ.flip k).rot (k, b) = Γ.rot (Γ.rot (k, b)) ∧
      (Γ.flip k).rot (Γ.rot (Γ.rot (k, b))) = Γ.rot (k, !b) ∧
      (Γ.flip k).rot (Γ.rot (k, !b)) = (k, b) := by
  obtain ⟨g, hg, h0, h1, h2, -⟩ := exists_flip_eq_conj Γ h
  refine ⟨?_, ?_, ?_⟩
  · have := hg (k, b)
    rwa [h0, h1] at this
  · have := hg (Γ.rot (k, b))
    rwa [h1, h2] at this
  · have := hg (Γ.rot (Γ.rot (k, b)))
    rwa [h2, Γ.rot_rot_rot, h0] at this

/-- The other vertices are kept. -/
theorem flip_rot_of_ne (h : ¬ Γ.IsLoop k) {x : E × Bool}
    (hx : ∀ b, x ≠ (k, b) ∧ x ≠ Γ.rot (k, b) ∧ x ≠ Γ.rot (Γ.rot (k, b))) :
    (Γ.flip k).rot x = Γ.rot x := by
  obtain ⟨g, hg, -, -, -, h3⟩ := exists_flip_eq_conj Γ h
  have := hg x
  rwa [h3 x fun b => (hx b).2, h3 (Γ.rot x) fun b =>
    ⟨fun e => (hx b).1 (Γ.rot.injective e), fun e => (hx b).2.1 (Γ.rot.injective e)⟩] at this

end Published2.Links.FockGoncharov
