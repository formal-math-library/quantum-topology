import Canon.Lemmas.NormalSurfaces.Crushing.Crush
import Canon.Published3.NormalSurface.Crushing

/-!
# Every triangulation can be crushed

* `Published3.CrushStep.eq_of_reaches`: a face that is reached through crushed tetrahedra and
  belongs to a tetrahedron without squares is determined by the face from which it is reached.
* `Published3.isCrushing_crush`, `Published3.IsCrushing.eq`: a gluing of finitely many tetrahedra
  can be crushed along every polarization, and the result is unique.
-/

namespace Published3

open Equiv NormalSurfaces

variable {τ : Type*} {g : TetrahedralGluing τ} {p : τ → Option (Fin 3)}

/-- Only one face without squares can be reached from a face through crushed tetrahedra. -/
theorem CrushStep.eq_of_reaches {x y z : (τ × Fin 4) × Perm (Fin 4)}
    (hy : Relation.ReflTransGen (CrushStep g p) x y)
    (hz : Relation.ReflTransGen (CrushStep g p) x z) (hy0 : p y.1.1 = none)
    (hz0 : p z.1.1 = none) : y = z := by
  have hu : Relator.RightUnique (CrushStep g p) := by
    rintro a b c ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
    obtain rfl : k = l := Option.some.inj (hk.symm.trans hl)
    rfl
  have key : ∀ {u v : (τ × Fin 4) × Perm (Fin 4)}, p u.1.1 = none →
      Relation.ReflTransGen (CrushStep g p) u v → u = v := fun hu h => by
    rcases h.cases_head with h | ⟨w, ⟨k, hk, -⟩, -⟩
    · exact h
    · rw [hu] at hk
      exact absurd hk (by simp)
  rcases Relation.ReflTransGen.total_of_right_unique hu hy hz with h | h
  · exact key hy0 h
  · exact (key hz0 h).symm

/-- The result of crushing is unique. -/
theorem IsCrushing.eq {g₁ g₂ : TetrahedralGluing (uncrushed p)} (h₁ : IsCrushing g p g₁)
    (h₂ : IsCrushing g p g₂) : g₁ = g₂ := by
  have key : ∀ f, g₁.partner f = g₂.partner f ∧ g₁.vertexMap f = g₂.vertexMap f := fun ⟨t, a⟩ => by
    have h3 := CrushStep.eq_of_reaches (h₁ t a) (h₂ t a) (g₁.partner (t, a)).1.2
      (g₂.partner (t, a)).1.2
    have h4 := Prod.ext_iff.1 (Prod.ext_iff.1 h3).1
    exact ⟨Prod.ext (Subtype.ext h4.1) h4.2, (Prod.ext_iff.1 h3).2⟩
  obtain ⟨p₁, v₁, _, _, _, _⟩ := g₁
  obtain ⟨p₂, v₂, _, _, _, _⟩ := g₂
  obtain rfl : p₁ = p₂ := funext fun f => (key f).1
  obtain rfl : v₁ = v₂ := funext fun f => (key f).2
  rfl

/-- A gluing of finitely many tetrahedra can be crushed along every polarization. -/
theorem isCrushing_crush [Finite τ] (g : TetrahedralGluing τ) (p : τ → Option (Fin 3)) :
    IsCrushing g p (crush g p) := fun t a => by
  have key : ∀ j, j ≤ chainLength (q := p) g (t, a) →
      Relation.ReflTransGen (CrushStep g p) (g.partner (t, a), g.vertexMap (t, a))
        ((chainStep g p)^[j] (g.partner (t, a)),
          iterMap g p j (g.partner (t, a)) * g.vertexMap (t, a)) := fun j => by
    induction j with
    | zero => exact fun _ => .refl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).tail ?_
      have hlt := Nat.find_min (exists_chainEnd (q := p) g (t, a)) (m := j)
        (by change j < chainLength g (t, a); omega)
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hlt
      refine ⟨k, hk, ?_⟩
      have ht : chainTurn p ((chainStep g p)^[j] (g.partner (t, a))) =
          (((chainStep g p)^[j] (g.partner (t, a))).1,
            crushedFace k ((chainStep g p)^[j] (g.partner (t, a))).2) := by
        unfold chainTurn
        rw [hk]
        rfl
      rw [Function.iterate_succ_apply', iterMap_add g p j 1, iterMap, iterMap, chainStep, stepMap,
        turnMap, ht, one_mul, mul_assoc, mul_assoc]
  exact key _ le_rfl

end Published3
