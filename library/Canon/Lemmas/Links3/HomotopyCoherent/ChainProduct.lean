/-
A homotopy coherent diagram of intervals that does not commute.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.HomotopyCoherent.Reduce

/-!
# A diagram on the chain `0 < 1 < 2`

## Main result

* `Published3.exists_coherentDiagram_map_eq_mul`: a homotopy coherent diagram of unit intervals
  whose map of the sequence `0 < 1 < 2` depends on the parameter.
-/

open CategoryTheory HomotopyCoherentDiagram

namespace Published3

/-- On the chain `0 < 1 < 2` there is a homotopy coherent diagram of unit intervals, based at `0`,
whose map of the sequence `0 < 1 < 2` at the parameter `t` is the multiplication by `t`. -/
theorem exists_coherentDiagram_map_eq_mul :
    ∃ (D : HomotopyCoherentDiagram (fun _ : Fin 3 => unitInterval) fun _ => 0)
      (p : Quiver.Path (0 : Fin 3) 2), p.length = 2 ∧
        ∀ (t : ℕ → unitInterval) (a : unitInterval), D.map p (fun j => t j, a) = t 0 * a := by
  have hl {x y : Fin 3} (p : Quiver.Path x y) (hp : Burnside.NoIdentity p) :
      x.val + p.length ≤ y.val :=
    Burnside.rank_add_length_le_of_strictMono (fun i : Fin 3 => i.val) (fun _ _ h => h) p hp
  let M ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (_ : Burnside.NoIdentity p) :
      C((Fin (p.length - 1) → unitInterval) × unitInterval, unitInterval) :=
    if h : p.length = 2 then ⟨fun q => q.1 ⟨0, by omega⟩ * q.2, by fun_prop⟩
    else if y.val = x.val + 1 then ⟨fun _ => 0, continuous_const⟩ else ⟨Prod.snd, continuous_snd⟩
  have h₂ ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (hp) (h : p.length = 2) (t : ℕ → unitInterval) (a) :
      M p hp (fun j => t j, a) = t 0 * a := by
    simp only [M, dif_pos h]; rfl
  have h₁ ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (hp) (h : p.length ≠ 2) (h' : y.val = x.val + 1)
      (t a) : M p hp (t, a) = 0 := by
    simp only [M, dif_neg h, if_pos h']; rfl
  have h₀ ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (hp) (h : p.length ≠ 2) (h' : y.val ≠ x.val + 1)
      (t a) : M p hp (t, a) = a := by
    simp only [M, dif_neg h, if_neg h']; rfl
  have hC : ∃ D : HomotopyCoherentDiagram (fun _ : Fin 3 => unitInterval) fun _ => 0,
      ∀ ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p) (t : ℕ → unitInterval)
        (a : unitInterval), D.map p (fun j => t j, a) = M p hp (fun j => t j, a) := by
    refine exists_of_noIdentity_map_eq M (Burnside.chainLengthLE_fin 2) ?_ ?_ ?_ ?_
    · intro x y p hp t
      by_cases h : p.length = 2
      · simp only [M, dif_pos h]
        exact mul_zero _
      · by_cases h' : y.val = x.val + 1
        · exact h₁ p hp h h' t 0
        · exact h₀ p hp h h' t 0
    · intro x h t a
      exact h₀ _ h (by simp) (by omega) t a
    · intro x y z p q hp hq hpq t a hp₀ hq₀ ht
      have := hl p hp
      have := hl q hq
      have := z.isLt
      have hp₁ : p.length = 1 := by omega
      rw [hp₁] at ht
      rw [h₂ _ hpq (by rw [Quiver.Path.length_comp]; omega) t a, h₁ p hp (by omega) (by omega),
        h₁ q hq (by omega) (by omega), ht, zero_mul]
    · intro w x y z z' p f g q h h' t a ht
      have := hl _ h
      have := z'.isLt
      have hlen : ((p.cons f).comp (g.toPath.comp q)).length = p.length + 2 + q.length := by
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
        omega
      have hlen' : ((p.cons (f ≫ g)).comp q).length = p.length + 1 + q.length := by
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      rw [show p.length = 0 by omega] at ht
      rw [h₂ _ h (by omega) t a, h₀ _ h' (by omega) (by omega), ht, one_mul]
  obtain ⟨D, hD⟩ := hC
  refine ⟨D, (homOfLE (show (0 : Fin 3) ≤ 1 by decide)).toPath.comp
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).toPath, rfl, fun t a => ?_⟩
  have hp := (Burnside.noIdentity_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide)).toPath
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).toPath).2
    ⟨(Burnside.noIdentity_toPath _).2 fun h => absurd h (by decide),
      (Burnside.noIdentity_toPath _).2 fun h => absurd h (by decide)⟩
  exact (hD _ hp t a).trans (h₂ _ hp rfl t a)

end Published3
