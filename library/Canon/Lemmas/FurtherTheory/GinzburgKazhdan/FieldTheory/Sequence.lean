/-
The sphere family of a sequence of Hamiltonian algebras that glue.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Family

/-!
# Sequences of algebras that glue

Hamiltonian algebras `A n` of `G^n`, for `n ≥ 1`, that are symmetric in their legs and glue through
an involution of the group, `A m` with `A n` into `A (m + n - 2)` for `m + n ≥ 3`, give a sphere
family.  The member without legs is two copies of `A 1` glued.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_sphereFamily`: the sphere family.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)
open scoped Classical

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α : Type}

/-- A symmetric algebra is isomorphic to all its relabellings. -/
theorem isomorphic_reindex_of_isSymmetric {X : HamiltonianAlgebra fun _ : α ↦ G}
    (hX : X.IsSymmetric) (σ : Equiv.Perm α) : X.Isomorphic (X.reindex σ) := by
  obtain ⟨s, hs, hact, hmom⟩ := hX
  exact isomorphic_iff.2 ⟨s σ, hs σ, hact σ, hmom σ⟩

variable [Algebra.Smooth ℂ G.functions]

/-- Symmetric algebras `A n` of `G^n`, for `n ≥ 1`, that glue through an involution of the group
give a sphere family with these members. -/
theorem exists_sphereFamily (θ : GroupInvolution G)
    (A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G)
    (hA : ∀ n, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n), (A n).Isomorphic ((A n).reindex σ))
    (hglue : ∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
      ∃ e, IsJoinPairing i j e ∧ IsTwistedReduction θ (prod (A m) (A n)) (fun _ : Unit ↦ Sum.inl i)
        (fun _ ↦ Sum.inr j) e (A (m + n - 2))) :
    ∃ D : SphereFamily G, D.involution = θ ∧ ∀ (α : Type) [Finite α] (n : ℕ) (σ : α ≃ Fin n),
      1 ≤ n → (D.value α).Isomorphic ((A n).reindex σ) := by
  -- the member without legs
  have hp₀ : IsJoinPairing 0 0 (Fin.elim0 : Fin 0 → Fin 1 ⊕ Fin 1) :=
    IsJoinPairing.of_injective (fun a ↦ a.elim0) (fun a ↦ a.elim0) (by simp)
  obtain ⟨A₀, hA₀⟩ := exists_isTwistedReduction θ (X := prod (A 1) (A 1)) hp₀.injective
  let B : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G := fun
    | 0 => A₀
    | n + 1 => A (n + 1)
  have hBA : ∀ n, 1 ≤ n → B n = A n := fun
    | n + 1, _ => rfl
  have hB : ∀ n (σ : Equiv.Perm (Fin n)), (B n).Isomorphic ((B n).reindex σ) := fun
    | 0, σ => by
      rw [Subsingleton.elim σ (Equiv.refl _)]
      exact reindex_refl _
    | n + 1, σ => hA _ (Nat.succ_pos n) σ
  have hrel : ∀ {α β : Type} {m n : ℕ} (σ : α ≃ β) (f : α ≃ Fin m) (g : β ≃ Fin n),
      ((B m).reindex f).Isomorphic (((B n).reindex g).reindex σ) := fun {α β m n} σ f g ↦ by
    obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨f.symm.trans (σ.trans g)⟩
    refine isomorphic_trans (isomorphic_reindex (hB m (f.symm.trans (σ.trans g))) f) ?_
    refine isomorphic_trans (reindex_reindex _ _ _)
      (isomorphic_trans ?_ (isomorphic_symm (reindex_reindex (B m) g σ)))
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
    exact isomorphic_refl _
  have hBglue : ∀ m n (i : Fin m) (j : Fin n), ∃ e, IsJoinPairing i j e ∧
      IsTwistedReduction θ (prod (B m) (B n)) (fun _ : Unit ↦ Sum.inl i) (fun _ ↦ Sum.inr j) e
        (B (m + n - 2)) := fun m n i j ↦ by
    have hm : 1 ≤ m := i.pos
    have hn : 1 ≤ n := j.pos
    by_cases h : 3 ≤ m + n
    · rw [hBA m hm, hBA n hn, hBA (m + n - 2) (by omega)]
      exact hglue m n hm hn h i j
    · obtain rfl : m = 1 := by omega
      obtain rfl : n = 1 := by omega
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact ⟨Fin.elim0, hp₀, hA₀⟩
  refine ⟨{
    involution := θ
    value := fun α _ ↦ (B (Nat.card α)).reindex (Finite.equivFin α)
    relabel := fun σ ↦ hrel σ _ _
    glue := fun {α β γ _ _ _} a b e he ↦ ?_ }, rfl, fun α _ n σ hn ↦ ?_⟩
  · let σ := Finite.equivFin α
    let τ := Finite.equivFin β
    obtain ⟨f, hf, h⟩ := hBglue _ _ (σ a) (τ b)
    have he' : IsJoinPairing (σ a) (τ b) (σ.sumCongr τ ∘ e) := by
      have := (σ.sumCongr τ).bijective.comp he
      rwa [Sum.comp_elim, Sum.comp_elim] at this
    obtain ⟨ρ, hρ⟩ := hf.exists_equiv he'
    refine IsTwistedReduction.of_isomorphic_source ?_ (prod_reindex _ _ σ τ)
    rw [isTwistedReduction_reindex_iff]
    have h' := h.reindex ρ
    rw [hρ] at h'
    exact h'.of_isomorphic (isomorphic_trans (hrel (Equiv.refl γ) ρ (Finite.equivFin γ))
      (isomorphic_symm (reindex_refl _)))
  · rw [← hBA n hn]
    exact isomorphic_trans (hrel (Equiv.refl α) _ σ) (isomorphic_symm (reindex_refl _))

end FurtherTheory.GinzburgKazhdan
