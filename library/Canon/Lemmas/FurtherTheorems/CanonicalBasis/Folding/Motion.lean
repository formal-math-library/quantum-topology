import Canon.Lemmas.QuantumGroup.Positivity.Operators.Crossing

/-!
# Permutations of the colours and divided differences

A permutation of coloured variables that carries colours to colours and keeps the order of the
variables of every colour carries the divided difference of a colour preserving permutation to that
of the conjugate permutation, which has the same length.

* `QuantumGroup.PositivityRoute.Young.IsMotion`: such permutations.
* `QuantumGroup.PositivityRoute.Young.IsMotion.rename_divDiffOfPerm`.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] {n : ℕ} {J : Type*} (c : Fin (n + 1) → J)

/-- The permutation carries colours to colours and keeps the order of the variables of a colour. -/
structure IsMotion (π : Perm (Fin (n + 1))) : Prop where
  /-- Colours go to colours. -/
  colour_iff : ∀ x y, c (π x) = c (π y) ↔ c x = c y
  /-- The order of the variables of a colour is kept. -/
  lt_of_lt : ∀ x y, c x = c y → x < y → π x < π y

variable {c} {π : Perm (Fin (n + 1))} (hπ : IsMotion c π)
include hπ

/-- The conjugate of a colour preserving permutation preserves the colours. -/
theorem IsMotion.isPreserving {u : Perm (Fin (n + 1))} (hu : IsPreserving c u) :
    IsPreserving c (π * u * π⁻¹) := fun x => by
  obtain ⟨x, rfl⟩ := π.surjective x
  change c (π (u (π.symm (π x)))) = c (π x)
  rw [symm_apply_apply, hπ.colour_iff, hu]

variable [LinearOrder J]

/-- Neighbours of one colour go to neighbours of one colour. -/
theorem IsMotion.exists_succ (hc : Monotone c) {i : Fin n} (hi : c i.castSucc = c i.succ) :
    ∃ j : Fin n, j.castSucc = π i.castSucc ∧ j.succ = π i.succ ∧ c j.castSucc = c j.succ := by
  have hlt := hπ.lt_of_lt _ _ hi Fin.castSucc_lt_succ
  have hn : (π i.castSucc : ℕ) < n := by have := (π i.succ).2; have := Fin.lt_def.1 hlt; omega
  have hcol := (hπ.colour_iff _ _).2 hi
  suffices h : (⟨π i.castSucc, hn⟩ : Fin n).succ = π i.succ from
    ⟨⟨π i.castSucc, hn⟩, Fin.ext rfl, h, by rw [h]; exact hcol⟩
  by_contra hne
  set j : Fin n := ⟨π i.castSucc, hn⟩
  have h1 : π i.castSucc < j.succ := Fin.castSucc_lt_succ (i := j)
  have h2 : j.succ < π i.succ := by
    refine lt_of_le_of_ne ?_ hne
    rw [Fin.le_def, Fin.val_succ]
    exact Fin.lt_def.1 hlt
  obtain ⟨z, hz⟩ := π.surjective j.succ
  rw [← hz] at h1 h2
  have hz1 : c (π i.castSucc) = c (π z) := le_antisymm (hc h1.le) (hcol ▸ hc h2.le)
  have hz2 := (hπ.colour_iff _ _).1 hz1
  rcases lt_trichotomy z i.castSucc with h | rfl | h
  · exact lt_asymm h1 (hπ.lt_of_lt _ _ hz2.symm h)
  · exact h1.ne rfl
  · rcases lt_trichotomy z i.succ with h' | rfl | h'
    · rw [Fin.lt_def, Fin.val_castSucc] at h
      rw [Fin.lt_def, Fin.val_succ] at h'
      omega
    · exact h2.ne rfl
    · exact lt_asymm h2 (hπ.lt_of_lt _ _ (hi.symm.trans hz2) h')

variable [IsDomain R]

/-- The divided difference of a colour preserving permutation goes to that of the conjugate
permutation, which has the same length. -/
theorem IsMotion.rename_divDiffOfPerm (hc : Monotone c) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) :
    Perm.coxeterLength n (π * u * π⁻¹) = Perm.coxeterLength n u ∧
      ∀ f : MvPolynomial (Fin (n + 1)) R,
        rename π (divDiffOfPerm R u f) = divDiffOfPerm R (π * u * π⁻¹) (rename π f) := by
  refine preserving_induction c hc (P := fun u =>
    Perm.coxeterLength n (π * u * π⁻¹) = Perm.coxeterLength n u ∧
      ∀ f : MvPolynomial (Fin (n + 1)) R,
        rename π (divDiffOfPerm R u f) = divDiffOfPerm R (π * u * π⁻¹) (rename π f))
    ⟨by simp, fun f => by simp [divDiffOfPerm_one]⟩ (fun i u hi hu hl ih => ?_) u hu
  obtain ⟨j, hj, hj', -⟩ := hπ.exists_succ hc hi
  have hs : π * (Perm.coxeterGen n i * u) * π⁻¹ = Perm.coxeterGen n j * (π * u * π⁻¹) := by
    rw [← mul_assoc, Perm.coxeterGen_eq_swap, Perm.coxeterGen_eq_swap, mul_swap_eq_swap_mul, hj,
      hj', mul_assoc, mul_assoc, mul_assoc]
  have hD : ∀ f : MvPolynomial (Fin (n + 1)) R,
      rename π (divDiffOfPerm R (Perm.coxeterGen n i * u) f) =
        (divDiff R j * divDiffOfPerm R (π * u * π⁻¹)) (rename π f) := fun f => by
    have h := divDiff_mul_divDiffOfPerm (R := R) i u
    rw [if_pos hl] at h
    rw [← h, Module.End.mul_apply, Module.End.mul_apply, ← ih.2, eq_comm]
    refine divDiff_eq R n j _ _ ?_
    have h' := congrArg (rename (R := R) π) (mul_divDiff_eq_sub_rename R i (divDiffOfPerm R u f))
    rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at h'
    rw [hj, hj', h', rename_rename]
    congr 2
    rw [Perm.coxeterGen_eq_swap, hj, hj', ← Perm.coe_mul, ← Perm.coe_mul, mul_swap_eq_swap_mul]
  rw [hs]
  rw [divDiff_mul_divDiffOfPerm] at hD
  split_ifs at hD with h
  · exact ⟨by rw [h, hl, ih.1], hD⟩
  · exfalso
    have h1 := hD (schubertPolynomial R (Perm.coxeterGen n i * u))
    rw [divDiffOfPerm_schubert_of_le _ _ le_rfl, if_pos rfl, map_one] at h1
    exact one_ne_zero h1

/-- The action on the operators takes the divided difference of a colour preserving permutation to
that of the conjugate permutation. -/
theorem IsMotion.conj_divDiffOfPerm (hc : Monotone c) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) : (renameEquiv R π).toLinearEquiv.conj (divDiffOfPerm R u) =
      divDiffOfPerm R (π * u * π⁻¹) := LinearMap.ext fun f => by
  have h := (hπ.rename_divDiffOfPerm (R := R) hc hu).2 (rename π.symm f)
  rw [rename_rename, self_comp_symm, rename_id_apply] at h
  exact h

omit hπ [LinearOrder J] [IsDomain R] in
/-- The action on the operators is semilinear. -/
theorem conj_smul (π : Perm (Fin (n + 1))) (p : MvPolynomial (Fin (n + 1)) R)
    (F : Module.End R (MvPolynomial (Fin (n + 1)) R)) :
    (renameEquiv R π).toLinearEquiv.conj (p • F) =
      rename π p • (renameEquiv R π).toLinearEquiv.conj F :=
  LinearMap.ext fun _ => map_mul (rename π) _ _

/-- The action on the operators keeps the filtration by the length. -/
theorem IsMotion.conj_mem_below (hc : Monotone c) {k : ℕ}
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : F ∈ below R c k) :
    (renameEquiv R π).toLinearEquiv.conj F ∈ below R c k := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨u, ⟨hu, hk⟩, rfl⟩ := hF
    rw [hπ.conj_divDiffOfPerm hc hu]
    exact divDiffOfPerm_mem_below c (hπ.isPreserving hu)
      ((hπ.rename_divDiffOfPerm (R := R) hc hu).1.trans_lt hk)
  | zero => rw [map_zero]; exact zero_mem _
  | add F G _ _ hF hG => rw [map_add]; exact add_mem hF hG
  | smul p F _ hF =>
    rw [conj_smul]
    exact Submodule.smul_mem _ _ hF

end QuantumGroup.PositivityRoute.Young
