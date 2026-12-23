/-
Injectivity of the Chevalley restriction: a symmetric invariant multilinear form on a Lie algebra
with non-degenerate Killing form is determined by its values on a Cartan subalgebra.
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Invariant symmetric multilinear forms and the Cartan subalgebra

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero and `H` a splitting Cartan subalgebra.  A symmetric multilinear form on `L`
that is invariant under the adjoint action and vanishes on `H` is zero.

The proof is by induction on the number of root vectors among the arguments.  Invariance under a
root vector `e` of root `α`, applied to a tuple in which `e` is replaced by an element `h₀` of `H`,
expresses `α h₀` times the value at the original tuple through values at tuples with fewer root
vectors and values at tuples in which one argument in `H` is replaced by `h₀`; taking `h₀ = u`
with `α u ≠ 0` and inducting on the number of arguments in `H` different from `u` ends the proof.

## Main results

* `LieAlgebra.IsKilling.IsRootVector`: an element of a root space of a nonzero function.
* `LieAlgebra.IsKilling.multilinearMap_eq_zero_of_forall_mem_cartan`: the theorem.
-/

open LieModule Module Function

namespace LieAlgebra.IsKilling

section defs

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

/-- A root vector: an element of the root space of a nonzero function on the Cartan subalgebra
(it may be zero). -/
def IsRootVector (z : L) : Prop :=
  ∃ χ : H → K, χ ≠ 0 ∧ z ∈ rootSpace H χ

variable {H}

/-- The bracket of two root vectors lies in the Cartan subalgebra or is a root vector. -/
theorem IsRootVector.lie_mem_or {z w : L} (hz : IsRootVector H z) (hw : IsRootVector H w) :
    ⁅z, w⁆ ∈ H ∨ IsRootVector H ⁅z, w⁆ := by
  obtain ⟨χ₁, h₁, hz⟩ := hz
  obtain ⟨χ₂, h₂, hw⟩ := hw
  have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hz hw
  by_cases h0 : χ₁ + χ₂ = 0
  · left
    rw [h0] at h
    have h' : ⁅z, w⁆ ∈ rootSpace H 0 := h
    rw [rootSpace_zero_eq] at h'
    exact h'
  · exact Or.inr ⟨_, h0, h⟩

/-- The Cartan subalgebra and the root vectors span the Lie algebra. -/
theorem span_cartan_union_isRootVector [IsTriangularizable K H L] :
    Submodule.span K ((H : Set L) ∪ {z | IsRootVector H z}) = ⊤ := by
  have h := iSup_genWeightSpace_eq_top K H L
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := L), ← h,
    LieSubmodule.iSup_toSubmodule, iSup_le_iff]
  intro χ x hx
  apply Submodule.subset_span
  by_cases h0 : χ = 0
  · left
    subst h0
    have h' : x ∈ rootSpace H 0 := hx
    rw [rootSpace_zero_eq] at h'
    exact h'
  · exact Or.inr ⟨χ, h0, hx⟩

end defs

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A root vector is an eigenvector of the elements of the Cartan subalgebra, with eigenvalues
given by a function that does not vanish on the Cartan subalgebra. -/
theorem IsRootVector.exists_lie_eq {z : L} (hz : IsRootVector H z) :
    ∃ χ : L → K, (∃ u ∈ H, χ u ≠ 0) ∧ ∀ h ∈ H, ⁅z, h⁆ = -(χ h • z) := by
  obtain ⟨χ, hχ, hz⟩ := hz
  classical
  refine ⟨fun x => if hx : x ∈ H then χ ⟨x, hx⟩ else 0, ?_, fun h hh => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, χ u ≠ 0 := by
      by_contra hcon
      exact hχ (funext fun u => not_not.mp fun hu => hcon ⟨u, hu⟩)
    exact ⟨u, u.2, by simpa using hu⟩
  · have := lie_eq_smul_of_mem_rootSpace hz ⟨h, hh⟩
    rw [← lie_skew]
    simp only [dif_pos hh, neg_inj]
    exact this

variable {n : ℕ} (F : MultilinearMap K (fun _ : Fin n => L) K)

/-- The induction behind `multilinearMap_eq_zero_of_forall_mem_cartan`: on the number of root
vectors among the arguments. -/
theorem multilinearMap_apply_eq_zero_of_isRootVector
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → L), F (x ∘ σ) = F x)
    (hinv : ∀ (z : L) (x : Fin n → L), ∑ i, F (update x i ⁅z, x i⁆) = 0)
    (hH : ∀ x : Fin n → L, (∀ i, x i ∈ H) → F x = 0) (N : ℕ) :
    ∀ S : Finset (Fin n), S.card = N → ∀ x : Fin n → L, (∀ i ∉ S, x i ∈ H) →
      (∀ i ∈ S, IsRootVector H (x i)) → F x = 0 := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro S hS x hxH hxR
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact hH x fun i => hxH i (Finset.notMem_empty i)
  obtain ⟨χ, ⟨u, huH, hu⟩, hχ⟩ := (hxR i₀ hi₀).exists_lie_eq
  -- the identity given by invariance under the root vector `x i₀`
  have key : ∀ y : Fin n → L, y i₀ = x i₀ → (∀ i ∉ S, y i ∈ H) →
      (∀ i ∈ S, IsRootVector H (y i)) → ∀ h₀ ∈ H,
      χ h₀ * F y + ∑ i ∈ Sᶜ, χ (y i) * F (update y i h₀) = 0 := by
    intro y hy hyH hyR h₀ hh₀
    have hsum := hinv (x i₀) (update y i₀ h₀)
    rw [← Finset.sum_add_sum_compl S, ← Finset.add_sum_erase S _ hi₀] at hsum
    have t0 : F (update (update y i₀ h₀) i₀ ⁅x i₀, update y i₀ h₀ i₀⁆) = -(χ h₀ * F y) := by
      rw [update_idem, update_self, hχ h₀ hh₀, F.map_update_neg, F.map_update_smul, ← hy,
        update_eq_self, smul_eq_mul]
    have t1 : ∀ i ∈ S.erase i₀, F (update (update y i₀ h₀) i ⁅x i₀, update y i₀ h₀ i⁆) = 0 := by
      intro i hi
      obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
      rw [update_of_ne hne]
      rcases (hxR i₀ hi₀).lie_mem_or (hyR i hiS) with hmem | hroot
      · refine IH ((S.erase i₀).erase i).card ?_ _ rfl _ ?_ ?_
        · rw [← hS]
          exact (Finset.card_erase_lt_of_mem hi).trans (Finset.card_erase_lt_of_mem hi₀)
        · intro j hj
          rcases eq_or_ne j i with rfl | hji
          · rwa [update_self]
          rw [update_of_ne hji]
          rcases eq_or_ne j i₀ with rfl | hji₀
          · rwa [update_self]
          rw [update_of_ne hji₀]
          refine hyH j fun hjS => hj ?_
          exact Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hji₀, hjS⟩⟩
        · intro j hj
          obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
          obtain ⟨hji₀, hjS⟩ := Finset.mem_erase.mp hj
          rw [update_of_ne hji, update_of_ne hji₀]
          exact hyR j hjS
      · refine IH (S.erase i₀).card ?_ _ rfl _ ?_ ?_
        · rw [← hS]
          exact Finset.card_erase_lt_of_mem hi₀
        · intro j hj
          have hji : j ≠ i := fun h => hj (h ▸ hi)
          rw [update_of_ne hji]
          rcases eq_or_ne j i₀ with rfl | hji₀
          · rwa [update_self]
          rw [update_of_ne hji₀]
          exact hyH j fun hjS => hj (Finset.mem_erase.mpr ⟨hji₀, hjS⟩)
        · intro j hj
          obtain ⟨hji₀, hjS⟩ := Finset.mem_erase.mp hj
          rcases eq_or_ne j i with rfl | hji
          · rwa [update_self]
          rw [update_of_ne hji, update_of_ne hji₀]
          exact hyR j hjS
    have t2 : ∀ i ∈ Sᶜ, F (update (update y i₀ h₀) i ⁅x i₀, update y i₀ h₀ i⁆) =
        -(χ (y i) * F (update y i h₀)) := by
      intro i hi
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      have hne : i ≠ i₀ := fun h => hiS (h ▸ hi₀)
      rw [update_of_ne hne, hχ (y i) (hyH i hiS), F.map_update_neg, F.map_update_smul,
        smul_eq_mul, ← hsymm (Equiv.swap i i₀) (update y i h₀)]
      congr 3
      funext j
      rcases eq_or_ne j i with rfl | hji
      · simp [update_of_ne hne.symm, hy]
      rcases eq_or_ne j i₀ with rfl | hji₀
      · simp [update_of_ne hji]
      · simp [update_of_ne hji, update_of_ne hji₀, Equiv.swap_apply_of_ne_of_ne hji hji₀]
    rw [t0, Finset.sum_eq_zero t1, Finset.sum_congr rfl t2, Finset.sum_neg_distrib] at hsum
    linear_combination -hsum
  -- induction on the number of Cartan arguments different from `u`
  have inner : ∀ (M : ℕ) (y : Fin n → L), y i₀ = x i₀ → (∀ i ∉ S, y i ∈ H) →
      (∀ i ∈ S, IsRootVector H (y i)) → (Sᶜ.filter fun i => y i ≠ u).card = M → F y = 0 := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M IHM =>
    intro y hy hyH hyR hM
    have hkey := key y hy hyH hyR u huH
    have hsum : ∑ i ∈ Sᶜ, χ (y i) * F (update y i u) =
        ((Sᶜ.filter fun i => y i = u).card : K) * (χ u * F y) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sᶜ (fun i => y i = u),
        Finset.sum_eq_zero (s := Sᶜ.filter fun i => ¬ y i = u), add_zero,
        Finset.sum_congr rfl (g := fun _ => χ u * F y), Finset.sum_const, nsmul_eq_mul]
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [← hi.2, update_eq_self]
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hiS : i ∉ S := Finset.mem_compl.mp hi.1
        have hne : i ≠ i₀ := fun h => hiS (h ▸ hi₀)
        have h0 : F (update y i u) = 0 := by
          refine IHM _ ?_ (update y i u) ?_ ?_ ?_ rfl
          · rw [← hM]
            apply Finset.card_lt_card
            refine ⟨fun j hj => ?_, fun hsub => ?_⟩
            · rw [Finset.mem_filter] at hj ⊢
              refine ⟨hj.1, ?_⟩
              rcases eq_or_ne j i with rfl | hji
              · exact absurd (update_self ..) hj.2
              · rw [update_of_ne hji] at hj
                exact hj.2
            · have := hsub (Finset.mem_filter.mpr ⟨hi.1, hi.2⟩)
              rw [Finset.mem_filter, update_self] at this
              exact this.2 rfl
          · rw [update_of_ne hne.symm, hy]
          · intro j hj
            rcases eq_or_ne j i with rfl | hji
            · rwa [update_self]
            · rw [update_of_ne hji]
              exact hyH j hj
          · intro j hj
            have hji : j ≠ i := fun h => hiS (h ▸ hj)
            rw [update_of_ne hji]
            exact hyR j hj
        rw [h0, mul_zero]
    rw [hsum] at hkey
    have h1 : ((1 : K) + ((Sᶜ.filter fun i => y i = u).card : K)) * (χ u * F y) = 0 := by
      linear_combination hkey
    rcases mul_eq_zero.mp h1 with h | h
    · exfalso
      have : ((1 + (Sᶜ.filter fun i => y i = u).card : ℕ) : K) = 0 := by
        push_cast
        exact h
      exact absurd (Nat.cast_eq_zero.mp this) (by omega)
    · exact (mul_eq_zero.mp h).resolve_left hu
  exact inner _ x rfl hxH hxR rfl

/-- **Injectivity of the Chevalley restriction.**  A symmetric multilinear form on a Lie algebra
with non-degenerate Killing form that is invariant under the adjoint action and vanishes on a
splitting Cartan subalgebra is zero. -/
theorem multilinearMap_eq_zero_of_forall_mem_cartan
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → L), F (x ∘ σ) = F x)
    (hinv : ∀ (z : L) (x : Fin n → L), ∑ i, F (update x i ⁅z, x i⁆) = 0)
    (hH : ∀ x : Fin n → L, (∀ i, x i ∈ H) → F x = 0) : F = 0 := by
  classical
  have hW : ∀ x : Fin n → L, (∀ i, x i ∈ (H : Set L) ∪ {z | IsRootVector H z}) → F x = 0 := by
    intro x hx
    refine multilinearMap_apply_eq_zero_of_isRootVector F hsymm hinv hH _
      (Finset.univ.filter fun i => x i ∉ H) rfl x ?_ ?_
    · intro i hi
      simpa using hi
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact (hx i).resolve_left hi.2
  have hT : ∀ (T : Finset (Fin n)) (x : Fin n → L),
      (∀ i ∉ T, x i ∈ (H : Set L) ∪ {z | IsRootVector H z}) → F x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun x hx => hW x fun i => hx i (Finset.notMem_empty i)
    | insert a T ha IHT =>
      intro x hx
      have hxa : x a ∈ Submodule.span K ((H : Set L) ∪ {z | IsRootVector H z}) := by
        rw [span_cartan_union_isRootVector]
        exact Submodule.mem_top
      have hgen : ∀ v ∈ Submodule.span K ((H : Set L) ∪ {z | IsRootVector H z}),
          F (update x a v) = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          refine IHT _ fun i hi => ?_
          rcases eq_or_ne i a with rfl | hia
          · rwa [update_self]
          · rw [update_of_ne hia]
            exact hx i fun h => (Finset.mem_insert.mp h).elim hia hi
        | zero => exact F.map_update_zero x a
        | add v w _ _ hv hw => rw [F.map_update_add, hv, hw, add_zero]
        | smul c v _ hv => rw [F.map_update_smul, hv, smul_zero]
      have := hgen (x a) hxa
      rwa [update_eq_self] at this
  ext x
  exact hT Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

end LieAlgebra.IsKilling
