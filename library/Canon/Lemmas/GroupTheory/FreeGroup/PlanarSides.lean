/-
Elements of trivial product, any of them left out giving a basis up to conjugation.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.ConjugateProduct
import Canon.Lemmas.GroupTheory.FreeGroup.PrimitiveSubsets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The sides of a planar surface

Let `k + 1` elements of a group have product one, and let all of them but any one be, up to
conjugation, a basis, as the circles of a planar surface are in a side that is a handlebody.
Then the elements generate the group: read in the basis of the first `k`, the inverse of the last
replaces any letter, so by Gordon an automorphism keeping the classes of the letters carries it to
a product of all letters, and Artin's lemma applies to the conjugates of the letters.

## Main results

* `FreeGroup.closure_range_eq_top_of_forall_basis`
-/

namespace FreeGroup

/-- The automorphism inverting one letter. -/
theorem exists_inv_letter {α : Type*} [DecidableEq α] (l : α) :
    ∃ e : FreeGroup α ≃* FreeGroup α, ∀ i, e (of i) = if i = l then (of i)⁻¹ else of i := by
  let f : FreeGroup α →* FreeGroup α := lift fun i => if i = l then (of i)⁻¹ else of i
  have hf : ∀ y, f (f y) = y := fun y =>
    DFunLike.congr_fun (ext_hom (f.comp f) (MonoidHom.id _) fun i => by
      by_cases h : i = l <;> simp [f, h]) y
  exact ⟨{ toFun := f, invFun := f, left_inv := hf, right_inv := hf, map_mul' := _root_.map_mul f },
    fun i => lift_apply_of ..⟩

/-- Elements `x i` of product one such that all but any one of them are conjugate to a basis
generate the group. -/
theorem closure_range_eq_top_of_forall_basis {Γ : Type*} [Group Γ] {k : ℕ}
    (x : Fin (k + 1) → Γ) (hprod : (List.ofFn x).prod = 1)
    (hbasis : ∀ l, ∃ e : FreeGroup {j // j ≠ l} ≃* Γ, ∀ j, IsConj (e (of j)) (x j.1)) :
    Subgroup.closure (Set.range x) = ⊤ := by
  classical
  obtain ⟨e₀, he₀⟩ := hbasis (Fin.last k)
  let θ : Fin k ≃ {j : Fin (k + 1) // j ≠ Fin.last k} := finSuccAboveEquiv (Fin.last k)
  have hθ : ∀ i, (θ i).1 = i.castSucc := fun i => by simp [θ, finSuccAboveEquiv_apply]
  set y : Fin (k + 1) → FreeGroup {j : Fin (k + 1) // j ≠ Fin.last k} :=
    fun j => e₀.symm (x j) with hy
  have hyconj : ∀ j : {j : Fin (k + 1) // j ≠ Fin.last k}, IsConj (y j.1) (of j) := fun j => by
    have h := (e₀.symm.toMonoidHom.map_isConj (he₀ j)).symm
    simpa [hy] using h
  set w := (List.ofFn fun i : Fin k => y i.castSucc).prod with hw
  have hlast : y (Fin.last k) = w⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have h := congrArg e₀.symm hprod
    rw [map_list_prod, List.map_ofFn, _root_.map_one, List.ofFn_succ'] at h
    simpa [hw, hy, Function.comp_def, List.prod_concat] using h
  have hsum : ∀ i, exponentSum i w = Multiplicative.ofAdd 1 := fun i => by
    rw [hw, map_list_prod, List.map_ofFn, List.prod_ofFn,
      Fintype.prod_eq_single (θ.symm i) fun j hj => ?_]
    · have h := exponentSum_eq_of_isConj (hyconj i) i
      rw [exponentSum_of, if_pos rfl] at h
      rw [Function.comp_apply, ← hθ, Equiv.apply_symm_apply, h]
    · have h := exponentSum_eq_of_isConj (hyconj (θ j)) i
      rw [exponentSum_of, if_neg fun e => hj (by simp [← e]), ofAdd_zero, hθ] at h
      exact h
  obtain ⟨σ, P, hσ, hnd, hall, hP⟩ := exists_keepsClasses_isConj_prod_of hsum fun l => by
    obtain ⟨e, he⟩ := hbasis l.1
    obtain ⟨v, hv⟩ := exists_inv_letter l
    let β : {j : Fin (k + 1) // j ≠ Fin.last k} ≃ {j : Fin (k + 1) // j ≠ l.1} :=
      (Equiv.swap l.1 (Fin.last k)).subtypeEquiv fun j => not_congr <| by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    refine ⟨(v.trans (freeGroupCongr β)).trans (e.trans e₀.symm), fun i => ?_⟩
    have hi : IsConj (e₀.symm (e (of (β i)))) (y (β i).1) :=
      e₀.symm.toMonoidHom.map_isConj (he _)
    by_cases hil : i = l
    · subst hil
      have hβ : (β i).1 = Fin.last k := by simp [β, Equiv.swap_apply_left]
      rw [hβ, hlast] at hi
      obtain ⟨c, hc⟩ := isConj_iff.1 hi
      refine isConj_iff.2 ⟨c, ?_⟩
      simp only [MulEquiv.trans_apply, hv, if_pos, _root_.map_inv, freeGroupCongr_apply, map.of]
      rw [← conj_inv, hc, inv_inv]
    · have hβ : (β i).1 = i.1 := by
        simp [β, Equiv.swap_apply_of_ne_of_ne (fun h => hil (Subtype.ext h)) i.2]
      rw [hβ] at hi
      simp only [MulEquiv.trans_apply, hv, if_neg hil, freeGroupCongr_apply, map.of]
      exact hi.trans (hyconj i)
  -- the letters in the order of the product
  have hlen : k = P.length := by
    simpa using (Fintype.card_congr ((hnd.getEquivOfForallMemList P hall).trans θ.symm)).symm
  let π : Fin k ≃ {j : Fin (k + 1) // j ≠ Fin.last k} :=
    (finCongr hlen).trans (hnd.getEquivOfForallMemList P hall)
  have hπ : (List.ofFn fun i => of (π i)) = P.map of := by
    refine List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => ?_
    simp [π]
  have hconj : ∀ i, ∃ u, u * of (θ i) * u⁻¹ = σ (y i.castSucc) := fun i => by
    have h := (σ.toMonoidHom.map_isConj (hyconj (θ i))).trans (hσ (θ i))
    rw [hθ] at h
    exact isConj_iff.1 h.symm
  choose u hu using hconj
  have hgen := closure_range_conj_eq_top_of_isConj θ π u <| by
    simp only [hu, hπ]
    convert hP
    rw [hw, map_list_prod, List.map_ofFn]
    rfl
  -- back to the group
  let f : FreeGroup {j : Fin (k + 1) // j ≠ Fin.last k} ≃* Γ := σ.symm.trans e₀
  have h := congrArg (Subgroup.map f.toMonoidHom) hgen
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ f.surjective] at h
  refine top_le_iff.1 (h.ge.trans (Subgroup.closure_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, by simp [f, hu, hy]⟩

end FreeGroup
