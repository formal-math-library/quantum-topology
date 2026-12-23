import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Hecke.Seminormal.CycleTraceFamily
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Lemmas.Links2.HeckeA.StandardBasis
import Canon.Published2.HeckeA.Parabolic

/-!
# The standard basis of a parabolic subalgebra

The embedding `H_m ⊗ H_n → H_(m + n)` sends `T_π ⊗ T_ρ` to the basis vector of the permutation that
is `π` on the first `m` points and `ρ` on the last `n` points; so it is injective.
-/

open Garside.Perm StandardForms.JimboHecke TensorProduct

namespace Published2.HeckeA

variable {R : Type*} [CommRing R] (a b : R) {m n N : ℕ}

/-- The embedding on a pure tensor. -/
theorem parabolic_tmul (h : m + n ≤ N) (x : HeckeAlgebraB R a b m) (y : HeckeAlgebraB R a b n) :
    parabolic a b h (x ⊗ₜ y) =
      HeckeAlgebraB.incl a b (Nat.le_of_add_right_le h) x * shift a b h y := by
  rw [parabolic, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul,
    HeckeAlgebraB.incl_incl, shift, AlgHom.comp_apply]

/-- A placed generator. -/
theorem shift_T {o : ℕ} (h : o + n ≤ N) (i : Fin (n - 1)) :
    shift a b h (HeckeAlgebraB.T a b i) =
      HeckeAlgebraB.T a b ⟨o + i, by have := i.isLt; omega⟩ := by
  rw [shift, AlgHom.comp_apply, HeckeAlgebraB.shift_T, HeckeAlgebraB.incl_T]
  rfl

open HeckeAlgebraB.ContentRep (juxtPerm juxtPerm_apply)

/-- A juxtaposition on the first points. -/
theorem juxtPerm_castAdd (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin n)) (i : Fin m) :
    juxtPerm m n (π, ρ) (Fin.castAdd n i) = Fin.castAdd n (π i) := by
  simp [juxtPerm_apply, Equiv.permCongr_apply]

/-- A juxtaposition on the last points. -/
theorem juxtPerm_natAdd (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    juxtPerm m n (π, ρ) (Fin.natAdd m i) = Fin.natAdd m (ρ i) := by
  simp [juxtPerm_apply, Equiv.permCongr_apply]

/-- The inversions of both permutations are inversions of their juxtaposition. -/
theorem invCount_add_le_invCount_juxtPerm (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin n)) :
    invCount π + invCount ρ ≤ invCount (juxtPerm m n (π, ρ)) := by
  rw [invCount, invCount, ← Finset.card_disjSum]
  refine Finset.card_le_card_of_injOn
    (Sum.elim (Prod.map (Fin.castAdd n) (Fin.castAdd n)) (Prod.map (Fin.natAdd m) (Fin.natAdd m)))
    ?_ ?_
  · rintro (p | p) hp
    · have h := mem_inversions.1 (Finset.inl_mem_disjSum.1 hp)
      refine Finset.mem_coe.2 (mem_inversions.2 ⟨h.1, ?_⟩)
      rw [Sum.elim_inl, Prod.map_snd, Prod.map_fst, juxtPerm_castAdd, juxtPerm_castAdd]
      exact h.2
    · have h := mem_inversions.1 (Finset.inr_mem_disjSum.1 hp)
      refine Finset.mem_coe.2 (mem_inversions.2 ⟨(Fin.natAdd_lt_natAdd_iff _).2 h.1, ?_⟩)
      rw [Sum.elim_inr, Prod.map_snd, Prod.map_fst, juxtPerm_natAdd, juxtPerm_natAdd]
      exact (Fin.natAdd_lt_natAdd_iff _).2 h.2
  · rintro (⟨p, p'⟩ | ⟨p, p'⟩) - (⟨q, q'⟩ | ⟨q, q'⟩) - h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.map_apply, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
      omega

/-- Words on the first and on the last strands spell juxtaposed permutations. -/
theorem toPerm_append (v : List (Fin (m - 1))) (w : List (Fin (n - 1))) :
    Braid.BraidGroup.toPerm (m + n)
      ((v.map (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1)) ++
        w.map (HeckeAlgebraB.shiftIdx m)).map Braid.BraidGroup.σ).prod =
      juxtPerm m n (Braid.BraidGroup.toPerm m (v.map Braid.BraidGroup.σ).prod,
        Braid.BraidGroup.toPerm n (w.map Braid.BraidGroup.σ).prod) := by
  have hl : ∀ i : Fin (m - 1), Braid.BraidGroup.toPerm (m + n) (Braid.BraidGroup.σ
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1) i)) =
        juxtPerm m n (Braid.BraidGroup.toPerm m (Braid.BraidGroup.σ i), 1) := fun i => by
    rw [Braid.BraidGroup.toPerm_σ, Braid.BraidGroup.toPerm_σ, juxtPerm_apply,
      Braid.BraidGroup.adjSwap, Braid.BraidGroup.adjSwap, Equiv.Perm.sumCongr_swap_one,
      Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
    rfl
  have hr : ∀ i : Fin (n - 1), Braid.BraidGroup.toPerm (m + n) (Braid.BraidGroup.σ
      (HeckeAlgebraB.shiftIdx m i)) =
        juxtPerm m n (1, Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i)) := fun i => by
    rw [Braid.BraidGroup.toPerm_σ, Braid.BraidGroup.toPerm_σ, juxtPerm_apply,
      Braid.BraidGroup.adjSwap, Braid.BraidGroup.adjSwap, Equiv.Perm.sumCongr_one_swap,
      Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
    rfl
  have hv : Braid.BraidGroup.toPerm (m + n)
      ((v.map (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1))).map
        Braid.BraidGroup.σ).prod =
      juxtPerm m n (Braid.BraidGroup.toPerm m (v.map Braid.BraidGroup.σ).prod, 1) := by
    induction v with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      exact (map_one (juxtPerm m n)).symm
    | cons i v ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, hl]
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have hw : Braid.BraidGroup.toPerm (m + n)
      ((w.map (HeckeAlgebraB.shiftIdx m)).map Braid.BraidGroup.σ).prod =
        juxtPerm m n (1, Braid.BraidGroup.toPerm n (w.map Braid.BraidGroup.σ).prod) := by
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      exact (map_one (juxtPerm m n)).symm
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, hr]
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
  rw [List.map_append, List.prod_append, map_mul, hv, hw, ← map_mul, Prod.mk_mul_mk, one_mul,
    mul_one]

/-- Reduced words on the first and on the last strands together are a reduced word. -/
theorem isReducedWord_append {π : Equiv.Perm (Fin m)} {ρ : Equiv.Perm (Fin n)}
    {v : List (Fin (m - 1))} {w : List (Fin (n - 1))} (hv : IsReducedWord π v)
    (hw : IsReducedWord ρ w) :
    IsReducedWord (juxtPerm m n (π, ρ))
      (v.map (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right m n) 1)) ++
        w.map (HeckeAlgebraB.shiftIdx m)) := by
  refine ⟨by rw [toPerm_append, hv.1, hw.1], fun u hu => ?_⟩
  rw [List.length_append, List.length_map, List.length_map, length_eq_invCount hv,
    length_eq_invCount hw]
  exact (invCount_add_le_invCount_juxtPerm π ρ).trans (hu ▸ invCount_toPerm_le u)

/-- The embedding sends tensors of basis vectors to the basis vector of the juxtaposition. -/
theorem parabolic_standardBasis (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin n)) :
    parabolic a b le_rfl (standardBasis a b m π ⊗ₜ standardBasis a b n ρ) =
      standardBasis a b (m + n) (juxtPerm m n (π, ρ)) := by
  obtain ⟨v, hv⟩ := exists_isReducedWord π
  obtain ⟨w, hw⟩ := exists_isReducedWord ρ
  rw [parabolic_tmul, standardBasis_apply a b (isReducedWord_append hv hw),
    standardBasis_apply a b hv, standardBasis_apply a b hw, map_list_prod, map_list_prod,
    List.map_append, List.prod_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 2
  · exact List.map_congr_left fun i _ => HeckeAlgebraB.incl_T a b _ i
  · exact List.map_congr_left fun i _ => shift_T a b _ i

/-- The parabolic embedding is injective. -/
theorem parabolic_injective (h : m + n ≤ N) : Function.Injective (parabolic a b h) := by
  have hj : Function.Injective (juxtPerm m n) :=
    (finSumFinEquiv.permCongrHom.injective).comp Equiv.Perm.sumCongrHom_injective
  have hl : LinearIndependent R ((parabolic a b (le_refl (m + n))).toLinearMap ∘
      (standardBasis a b m).tensorProduct (standardBasis a b n)) := by
    convert (standardBasis a b (m + n)).linearIndependent.comp _ hj
    funext p
    exact (congrArg _ (Module.Basis.tensorProduct_apply ..)).trans
      (parabolic_standardBasis a b p.1 p.2)
  have hi : Function.Injective (parabolic a b (le_refl (m + n))) := fun x y hxy => by
    refine ((standardBasis a b m).tensorProduct (standardBasis a b n)).repr.injective (hl ?_)
    rw [← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination,
      Module.Basis.linearCombination_repr, Module.Basis.linearCombination_repr]
    exact hxy
  have e : parabolic a b h = (HeckeAlgebraB.incl a b h).comp (parabolic a b le_rfl) := by
    rw [parabolic, parabolic, HeckeAlgebraB.incl_refl, AlgHom.id_comp]
  rw [e]
  exact (HeckeAlgebraB.incl_injective a b h).comp hi

end Published2.HeckeA
