/-
Saddles between labelled braids as switches of two `O`s.
-/
import Canon.Lemmas.Grid.Concordance.BraidSaddle
import Canon.Lemmas.Grid.Torsion.OSwitch

/-!
# A saddle between labelled braids as a switch of `O`s

The two diagrams of a saddle between labelled braids have the same `O`s and switched `X`s.  In the
first the segments of the two columns are apart, so the columns may be exchanged; afterwards the
two diagrams have the same `X`s and switched `O`s.

* `Grid.Diagram.IsBraidSaddle.exists_isOSwitch`: the diagrams with switched `O`s.
-/

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'}

/-- **The two diagrams with switched `O`s of a saddle between labelled braids.** -/
theorem IsBraidSaddle.exists_isOSwitch {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin l}
    {π : Fin (l + 1) → Fin l} (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c) :
    ∃ (N : ℕ) (S S' : Diagram N) (j j' : Fin N) (μ : Fin N → Fin (l + 1))
      (ε : S.Component ≃ Fin (l + 1)) (ε' : S'.Component ≃ Fin l),
      IsOSwitch S S' j j' ∧ (∀ c, ε (S.comp c) = μ c) ∧ (∀ c, ε' (S'.comp c) = π (μ c)) ∧
      μ j ≠ μ j' ∧ π (μ j) = π (μ j') ∧
      G.LMoveEquiv lab S μ ∧ G'.LMoveEquiv lab' S' (π ∘ μ) := by
  obtain ⟨N, H, H', μ, j, j', η, ε', hj, hO, hX, hord, hη, hε', hm, hm'⟩ :=
    h.exists_saddleDiagrams e he e' he'
  -- the columns `j` and `j'` lie on one component of `H'`
  have hπμ : ∀ c, π (μ (Equiv.swap j j' c)) = π (μ c) := by
    intro c
    obtain ⟨d, rfl⟩ := H.next.surjective c
    have h1 : H'.next d = Equiv.swap j j' (H.next d) := by
      unfold next
      rw [hO, hX, mul_inv_rev, Equiv.swap_inv, mul_assoc, Equiv.Perm.mul_apply]
    rw [← h1, ← hε', H'.comp_next, hε', ← hη (H.next d), H.comp_next, hη]
  have hπj : π (μ j) = π (μ j') := by
    rw [← hπμ j', Equiv.swap_apply_right]
  have hlt : j < j' := Fin.lt_def.2 (by omega)
  have harc : OnOneArc (H.O j) (H.X j) (H.O j') (H.X j') := by
    simp only [OnOneArc, InOpenArc, Fin.lt_def] at hord ⊢
    omega
  have hne : ∀ c, (H.O * Equiv.swap j j') c ≠ (H.X * Equiv.swap j j') c := fun c =>
    H.O_ne_X (Equiv.swap j j' c)
  set S : Diagram N := ⟨H.O * Equiv.swap j j', H.X * Equiv.swap j j', hne⟩ with hS
  have hcom : H.IsLabelledCommutation μ S (μ ∘ Equiv.swap j j') :=
    Or.inl ⟨j, j', hlt, by omega, harc, rfl, rfl, fun c => by
      rw [Function.comp_apply, Equiv.swap_apply_self]⟩
  obtain ⟨ε, hε⟩ := hcom.exists_equiv η hη
  have hπS : π ∘ (μ ∘ Equiv.swap j j') = π ∘ μ := funext fun c => hπμ c
  have hneμ : μ j ≠ μ j' := by
    intro heq
    -- otherwise the two diagrams have equally many components
    have hcol : ∀ d, μ (H'.next d) = μ d := fun d => by
      have h1 : H'.next d = Equiv.swap j j' (H.next d) := by
        unfold next
        rw [hO, hX, mul_inv_rev, Equiv.swap_inv, mul_assoc, Equiv.Perm.mul_apply]
      have h2 : ∀ c, μ (Equiv.swap j j' c) = μ c := fun c => by
        rw [Equiv.swap_apply_def]
        split_ifs with h3 h4
        · rw [h3, heq]
        · rw [h4, heq]
        · rfl
      rw [h1, h2, ← hη, H.comp_next, hη]
    have hconst : ∀ a b, H'.comp a = H'.comp b → μ a = μ b := fun a b hab => by
      obtain ⟨k, rfl⟩ := (H'.comp_eq_comp_iff.1 hab).exists_nat_pow_eq
      exact (H'.lab_next_pow hcol k a).symm
    have hle := Fintype.card_le_of_surjective
      (fun x : H'.Component => μ (Function.surjInv H'.comp_surjective x)) fun i => by
        obtain ⟨c, hc⟩ := H.exists_label_eq η hη i
        exact ⟨H'.comp c, (hconst _ _ (Function.surjInv_eq H'.comp_surjective _)).trans hc⟩
    rw [Fintype.card_congr ε', Fintype.card_fin, Fintype.card_fin] at hle
    omega
  refine ⟨N, S, H', j, j', μ ∘ Equiv.swap j j', ε, ε', ⟨hj, hX, ?_, fun hc => hneμ ?_⟩, hε,
    fun c => by rw [hε']; exact (hπμ c).symm, ?_, ?_,
    hm.trans (LMoveEquiv.of_commutation hcom), by rwa [hπS]⟩
  · rw [hO, hS]
    simp [mul_assoc]
  · have := congrArg ε hc
    simp only [hε, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact this.symm
  · simpa using hneμ.symm
  · simpa using hπj.symm

end Diagram

end Grid
