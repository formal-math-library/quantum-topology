/-
Dimensions of quotients paired into one space.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Quotients paired into one space

A family of linear maps `π i : U i → V i`, onto, is *separated* in a space `W` by maps
`Λ i : U i → W` when a finite sum of images that vanishes comes from elements in the kernels of the
`π i`.  Then the dimensions of the `V i` add up to at most that of `W`; so when each `V i` has a
dual system of a given size and the sizes add up to the dimension of `W`, these are bases.

## Main results

* `GilmerMasbaum.exists_bases_of_separated`: the dual systems are bases, with coordinates the
  pairings.
-/

open Module Set

noncomputable section

namespace GilmerMasbaum

variable {k : Type*} [Field k] {I : Type*} [Fintype I] {U V : I → Type*} {W : Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Independent families of the spaces have together at most the dimension of the space that
separates them. -/
theorem sum_card_le_of_separated (π : ∀ i, U i →ₗ[k] V i) (hπ : ∀ i, Function.Surjective (π i))
    (Λ : ∀ i, U i →ₗ[k] W) (hsep : ∀ a : ∀ i, U i, ∑ i, Λ i (a i) = 0 → ∀ i, π i (a i) = 0)
    {κ : I → Type*} [∀ i, Fintype (κ i)] (v : ∀ i, κ i → V i)
    (hv : ∀ i, LinearIndependent k (v i)) :
    ∑ i, Fintype.card (κ i) ≤ finrank k W := by
  choose a ha using fun i j => hπ i (v i j)
  have hli : LinearIndependent k fun x : Σ i, κ i => Λ x.1 (a x.1 x.2) := by
    refine Fintype.linearIndependent_iff.2 fun c hc x => ?_
    rw [Fintype.sum_sigma] at hc
    have h := hsep (fun i => ∑ j, c ⟨i, j⟩ • a i j) (by simpa [map_sum, map_smul] using hc) x.1
    simp only [map_sum, map_smul, ha] at h
    exact Fintype.linearIndependent_iff.1 (hv x.1) _ h x.2
  simpa using hli.fintype_card_le_finrank

/-- **Dual systems are bases** when their sizes fill the space that separates the quotients. -/
theorem exists_bases_of_separated (π : ∀ i, U i →ₗ[k] V i) (hπ : ∀ i, Function.Surjective (π i))
    (Λ : ∀ i, U i →ₗ[k] W) (hsep : ∀ a : ∀ i, U i, ∑ i, Λ i (a i) = 0 → ∀ i, π i (a i) = 0)
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (X : ∀ i, κ i → V i)
    (Y : ∀ i, κ i → V i →ₗ[k] k) (u : ∀ i, κ i → k) (hu : ∀ i j, u i j ≠ 0)
    (hXY : ∀ i j j', Y i j (X i j') = if j = j' then u i j else 0)
    (hcard : finrank k W ≤ ∑ i, Fintype.card (κ i)) (i : I) :
    ∃ b : Basis (κ i) k (V i),
      (∀ j, b j = X i j) ∧ ∀ v j, b.repr v j = (u i j)⁻¹ * Y i j v := by
  classical
  have hli : ∀ i, LinearIndependent k (X i) := fun i =>
    Fintype.linearIndependent_iff.2 fun c hc j => by
      have h := congrArg (Y i j) hc
      simpa [map_sum, hXY, hu] using h
  have hspan : ⊤ ≤ Submodule.span k (range (X i)) := fun v _ => by
    by_contra hv
    have hext : ∀ i', ∃ (n : ℕ) (w : Fin n → V i'), LinearIndependent k w ∧
        Fintype.card (κ i') + (if i' = i then 1 else 0) ≤ n := by
      intro i'
      by_cases h : i' = i
      · subst h
        let f : Option (κ i') → V i' := fun o => o.elim v (X i')
        have hf : LinearIndependent k f := linearIndependent_option.2 ⟨hli i', hv⟩
        exact ⟨_, f ∘ (Fintype.equivFin _).symm, hf.comp _ (Equiv.injective _), by simp⟩
      · exact ⟨_, X i' ∘ (Fintype.equivFin _).symm, (hli i').comp _ (Equiv.injective _),
          by simp [h]⟩
    choose n w hw hn using hext
    have h := sum_card_le_of_separated π hπ Λ hsep w hw
    simp only [Fintype.card_fin] at h
    have h' := Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) => hn i'
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ i, if_pos (Finset.mem_univ i)] at h'
    omega
  refine ⟨Basis.mk (hli i) hspan, Basis.mk_apply _ _, fun v j => ?_⟩
  have hY : Y i j v = u i j * (Basis.mk (hli i) hspan).repr v j := by
    conv_lhs => rw [← (Basis.mk (hli i) hspan).sum_repr v]
    simp only [map_sum, map_smul, Basis.mk_apply, hXY, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [hY, inv_mul_cancel_left₀ (hu i j)]

end GilmerMasbaum

end
