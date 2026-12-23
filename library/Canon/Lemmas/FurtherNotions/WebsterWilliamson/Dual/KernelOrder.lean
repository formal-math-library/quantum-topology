import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerEntries

/-!
# An order of the strands for the first columns of square blocks

The entries in the first columns of some square blocks of the matrices of a web are those of the
first columns of blocks for an order of the strands.

## Main results

* `WebsterWilliamson.Web.exists_isInitial_kernelEntries`
-/

namespace WebsterWilliamson.Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}

/-- There is an order of the strands of each edge where the columns of square blocks are in their
order. -/
theorem exists_isInitial_kernelEntries (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (A : ι → ℕ) : ∃ ρ : W.Edge → Fin N → ℕ,
      (∀ x i j, W.edge x i = W.edge x j → ρ x i = ρ x j → i = j) ∧
        W.IsInitial ρ (kernelEntries κ A) := by
  classical
  let P (x : W.Edge) (q : Fin N) (p : Σ t, Fin (m t)) : Prop :=
    W.right (κ p.1).vertex = x ∧ (κ p.1).col p.2 = q
  let ρ (x : W.Edge) (q : Fin N) : ℕ := if h : ∃ p, P x q p then h.choose.2 else q
  have hρ (t : ι) (j : Fin (m t)) : ρ (W.right (κ t).vertex) ((κ t).col j) = j := by
    have h : ∃ p, P (W.right (κ t).vertex) ((κ t).col j) p := ⟨⟨t, j⟩, rfl, rfl⟩
    refine (dif_pos h).trans ?_
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    generalize h.choose = p at h₁ h₂
    obtain ⟨s, i⟩ := p
    obtain rfl := hκ h₁
    exact congrArg Fin.val ((κ s).col.injective h₂)
  refine ⟨ρ, fun x i j hij h ↦ ?_, ?_⟩
  · by_cases hi : ∃ p, P x i p
    · obtain ⟨⟨t, i⟩, rfl, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := (κ t).exists_col i j hij
      rw [hρ, hρ] at h
      rw [Fin.ext h]
    · have hj : ¬ ∃ p, P x j p := by
        rintro ⟨⟨t, j⟩, rfl, rfl⟩
        obtain ⟨i, rfl⟩ := (κ t).exists_col j i hij.symm
        exact hi ⟨⟨t, i⟩, rfl, rfl⟩
      exact Fin.ext ((dif_neg hi).symm.trans (h.trans (dif_neg hj)))
  · rintro _ _ _ i' j' ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩ hi hj' h
    obtain ⟨j', rfl⟩ := (κ t).exists_col j j' hj'.symm
    rw [hρ, hρ] at h
    exact ⟨t, rfl, (κ t).exists_row i i' hi, j', h.trans_lt hj, rfl⟩

end WebsterWilliamson.Web
