/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# The symmetric word of a closed surface

The word `x₁ ⋯ x₂g x₁⁻¹ ⋯ x₂g⁻¹`, the gluing of a `4g`-gon with opposite sides paired, is taken
by an automorphism of the free group to a conjugate of the relator `[a₁, b₁] ⋯ [a_g, b_g]`.  So
it presents the group of the closed surface of genus `g`.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.symmetricWord`: the word, in any group.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_mulEquiv_symmetricWord`: the automorphism.
* `GarsideBaxter.HigherTeichmuller.nonempty_presentedGroup_symmetricWord_mulEquiv`: the presented
  groups are isomorphic.
-/

open Surface
open FreeGroup (of lift freeGroupCongr lift_apply_of)

namespace GarsideBaxter.HigherTeichmuller

variable {G H : Type*} [Group G] [Group H] {n : ℕ}

/-- The product of `n` elements followed by the product of their inverses in the same order. -/
def symmetricWord (x : Fin n → G) : G :=
  (List.ofFn x).prod * (List.ofFn fun i => (x i)⁻¹).prod

/-- A homomorphism carries the word to the word of the images. -/
theorem map_symmetricWord (f : G →* H) (x : Fin n → G) :
    f (symmetricWord x) = symmetricWord fun i => f (x i) := by
  simp [symmetricWord, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The word with its first letter taken out. -/
theorem symmetricWord_succ (x : Fin (n + 1) → G) :
    symmetricWord x = x 0 * (List.ofFn fun i => x i.succ).prod * (x 0)⁻¹ *
      (List.ofFn fun i => (x i.succ)⁻¹).prod := by
  simp [symmetricWord, List.ofFn_succ, mul_assoc]

/-- The word with its first two letters taken out. -/
theorem symmetricWord_succ_succ (x : Fin (n + 2) → G) :
    symmetricWord x = x 0 * x 1 * (List.ofFn fun i => x i.succ.succ).prod * (x 0)⁻¹ * (x 1)⁻¹ *
      (List.ofFn fun i => (x i.succ.succ)⁻¹).prod := by
  simp [symmetricWord, List.ofFn_succ, mul_assoc]

/-- The relation holds in the presented group. -/
theorem symmetricWord_of_eq_one :
    symmetricWord (fun i => (PresentedGroup.of i :
      PresentedGroup {symmetricWord (of : Fin n → _)})) = 1 := by
  rw [← PresentedGroup.one_of_mem (Set.mem_singleton _ : symmetricWord of ∈
    ({symmetricWord (of : Fin n → _)} : Set _)), map_symmetricWord]
  rfl

/-- **The symmetric word is the surface relator** up to an automorphism of the free group and
conjugation. -/
theorem exists_mulEquiv_symmetricWord (g : ℕ) :
    ∃ (e : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin g ⊕ Fin g))
      (c : FreeGroup (Fin g ⊕ Fin g)),
      e (symmetricWord FreeGroup.of) = c * surfaceRelator g * c⁻¹ := by
  induction g with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨freeGroupCongr (Equiv.equivOfIsEmpty _ _), 1, by simp [symmetricWord]⟩
  | succ g ih =>
    obtain ⟨e, c, he⟩ := ih
    set ι : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) :=
      FreeGroup.map (Sum.map Fin.succ Fin.succ)
    set w : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) :=
      (List.ofFn fun i => (ι (e (of i)))⁻¹).prod with hw
    set v : FreeGroup (Fin (2 * g + 2)) := (List.ofFn fun i => of i.succ.succ).prod with hv
    set ρ : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g + 2)) :=
      lift fun i => (of i.succ.succ)⁻¹ with hρ
    set d := ρ (e.symm c) with hd
    set Ψ : FreeGroup (Fin (2 * g + 2)) →* FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) :=
      lift (Fin.cons (w * (ι c * of (Sum.inl 0) * (ι c)⁻¹))
        (Fin.cons (ι c * of (Sum.inr 0) * (ι c)⁻¹ * w⁻¹) fun i => (ι (e (of i)))⁻¹)) with hΨ
    set Φ : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) →* FreeGroup (Fin (2 * g + 2)) :=
      lift (Sum.elim (Fin.cons (d⁻¹ * (v⁻¹ * of 0) * d) fun j => ρ (e.symm (of (Sum.inl j))))
        (Fin.cons (d⁻¹ * (of 1 * v) * d) fun j => ρ (e.symm (of (Sum.inr j))))) with hΦ
    have hΨρ : Ψ.comp ρ = ι.comp e.toMonoidHom := by
      ext i
      simp [hΨ, hρ]
    have hΦι : Φ.comp ι = ρ.comp e.symm.toMonoidHom := by
      ext (j | j) <;> simp [hΦ, ι]
    have hΦι' : ∀ z, Φ (ι z) = ρ (e.symm z) := fun z => DFunLike.congr_fun hΦι z
    have hΨρ' : ∀ z, Ψ (ρ z) = ι (e z) := fun z => DFunLike.congr_fun hΨρ z
    have hΨv : Ψ v = w := by
      simp [hΨ, hv, hw, map_list_prod, List.map_ofFn, Function.comp_def]
    have hΦw : Φ w = v := by
      simp [hw, hv, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, hΦι', hρ]
    have h₁ : Φ.comp Ψ = MonoidHom.id _ := by
      ext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [hΨ, hΦι', hΦw, ← hd]
        simp [hΦ]
        group
      · simp [hΨ, hΦι', hΦw, ← hd]
        simp [hΦ]
        group
      · simp [hΨ, hΦι', hρ]
    have h₂ : Ψ.comp Φ = MonoidHom.id _ := by
      have hd' : Ψ d = ι c := by simp [hd, hΨρ']
      ext (j | j) <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hΦ, hd', hΨv]
        simp [hΨ]
        group
      · simp [hΦ, hΨρ', ι]
      · simp [hΦ, hd', hΨv]
        simp [hΨ]
        group
      · simp [hΦ, hΨρ', ι]
    refine ⟨MonoidHom.toMulEquiv Ψ Φ h₁ h₂, w * ι c, ?_⟩
    change Ψ (symmetricWord (of : Fin (2 * g + 2) → _)) = _
    have htail : (List.ofFn fun i => ι (e (of i))).prod * w = ι c * ι (surfaceRelator g) *
        (ι c)⁻¹ := by
      rw [← map_inv ι c, ← map_mul, ← map_mul, ← he]
      have := map_symmetricWord (ι.comp e.toMonoidHom) (of : Fin (2 * g) → _)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
      rw [this, symmetricWord]
    have hrel : surfaceRelator (g + 1) = of (Sum.inl 0) * of (Sum.inr 0) * (of (Sum.inl 0))⁻¹ *
        (of (Sum.inr 0))⁻¹ * ι (surfaceRelator g) := by
      rw [surfaceRelator_succ, surfaceRelator, map_list_prod, List.map_ofFn]
      simp [Function.comp_def, ι]
    rw [symmetricWord_succ_succ]
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def]
    simp only [hΨ, lift_apply_of, Fin.cons_zero, Fin.cons_succ, inv_inv,
      show (1 : Fin (2 * g + 2)) = Fin.succ 0 from rfl, ← hw]
    rw [eq_mul_inv_iff_mul_eq.2 htail, hrel]
    group

/-- **The symmetric word presents the surface group.** -/
theorem nonempty_presentedGroup_symmetricWord_mulEquiv (g : ℕ) :
    Nonempty (PresentedGroup {symmetricWord (FreeGroup.of : Fin (2 * g) → _)} ≃*
      PresentedGroup {surfaceRelator g}) := by
  obtain ⟨e, c, he⟩ := exists_mulEquiv_symmetricWord g
  refine ⟨QuotientGroup.congr _ _ e ?_⟩
  rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
  change Subgroup.normalClosure {e (symmetricWord FreeGroup.of)} = _
  rw [he]
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_) <;>
    rw [Set.singleton_subset_iff, SetLike.mem_coe]
  · exact Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) c
  · have h := Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton (c * surfaceRelator g * c⁻¹))) c⁻¹
    simpa [mul_assoc] using h

end GarsideBaxter.HigherTeichmuller
