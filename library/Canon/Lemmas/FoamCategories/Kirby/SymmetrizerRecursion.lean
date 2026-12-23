import Canon.Lemmas.FoamCategories.Kirby.SymmetrizerIntertwine
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The recursion for the symmetrising idempotent

The symmetric group on `n + 2` letters consists of the permutations that fix the last letter and
of one double coset of these.  So the symmetrising idempotent is `Q - (n + 1)/(n + 2) Q e Q`, for
the idempotent `Q` of all strands but the last and the last turnback `e` (Hogancamp–Rose–Wedrich,
equation JWrecur).

## Main results

* `FoamCat.Kirby.TLElements.symmetrizer_recursion`: the recursion.
-/

namespace FoamCat.Kirby.TLElements

open Equiv

variable {A : Type*} [Ring A] {n : ℕ} {e : Fin (n + 1) → A}

/-- The permutations of all letters but the last, inside all permutations. -/
noncomputable def fixLast (n : ℕ) : Perm (Fin (n + 1)) →* Perm (Fin (n + 2)) :=
  Perm.viaEmbeddingHom Fin.castSuccEmb

theorem fixLast_castSucc (v : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    fixLast n v x.castSucc = (v x).castSucc :=
  Perm.viaEmbedding_apply v Fin.castSuccEmb x

theorem fixLast_last (v : Perm (Fin (n + 1))) : fixLast n v (Fin.last _) = Fin.last _ :=
  Perm.viaEmbedding_apply_of_notMem v Fin.castSuccEmb _ fun ⟨x, hx⟩ => Fin.castSucc_ne_last x hx

/-- The relations hold for all turnbacks but the last. -/
theorem castSucc (he : TLElements e) : TLElements (e ∘ Fin.castSucc) where
  sq i := he.sq i.castSucc
  zigzag_right i j h := he.zigzag_right i.castSucc j.castSucc h
  zigzag_left i j h := he.zigzag_left i.castSucc j.castSucc h
  comm i j h := he.comm i.castSucc j.castSucc h

/-- The symmetrizer absorbs that of all strands but the last, from the right. -/
theorem symmetrizer_mul_symmetrizer_castSucc (k : Type*) [Field k] [CharZero k] [Algebra k A]
    (he : TLElements e) : he.symmetrizer k * he.castSucc.symmetrizer k = he.symmetrizer k :=
  mul_map_symmetrizer k he.castSucc (AlgHom.id k A) fun i => he.symmetrizer_mul_e k i.castSucc

/-- On the subgroup fixing the last letter the homomorphism is that of fewer strands. -/
theorem permHom_fixLast (he : TLElements e) (v : Perm (Fin (n + 1))) :
    he.permHom (fixLast n v) = he.castSucc.permHom v := by
  refine DFunLike.congr_fun (he.castSucc.permHom_unique (he.permHom.comp (fixLast n)) fun i => ?_) v
  have h : fixLast n (swap i.castSucc i.succ) = swap i.castSucc.castSucc i.castSucc.succ := by
    ext x
    induction x using Fin.lastCases with
    | last =>
      rw [fixLast_last, swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm]
      rw [← Fin.castSucc_succ]
      exact (Fin.castSucc_ne_last _).symm
    | cast x =>
      rw [fixLast_castSucc, ← Fin.castSucc_succ,
        Function.Injective.map_swap (Fin.castSucc_injective _)]
  rw [MonoidHom.comp_apply, h, he.permHom_swap]
  rfl

/-- A permutation fixing the last letter comes from one of the other letters. -/
theorem exists_fixLast {u : Perm (Fin (n + 2))} (hu : u (Fin.last _) = Fin.last _) :
    ∃ v, fixLast n v = u := by
  have h : ∀ x : Fin (n + 1), ∃ y : Fin (n + 1), y.castSucc = u x.castSucc := fun x =>
    Fin.exists_castSucc_eq.2 fun e => Fin.castSucc_ne_last x (u.injective (e.trans hu.symm))
  choose g hg using h
  have hinj : Function.Injective g := fun x y e =>
    Fin.castSucc_injective _ (u.injective (by rw [← hg, ← hg, e]))
  refine ⟨Equiv.ofBijective g hinj.bijective_of_finite, ?_⟩
  ext x
  induction x using Fin.lastCases with
  | last => rw [fixLast_last, hu]
  | cast x => rw [fixLast_castSucc, Equiv.ofBijective_apply, hg]

variable (k : Type*) [Field k] [CharZero k] [Algebra k A]

/-- Between the idempotents of all strands but the last a permutation is `Q` or `Q (1 - e) Q`. -/
theorem castSucc_mul_permHom_mul (he : TLElements e) (w : Perm (Fin (n + 2))) :
    he.castSucc.symmetrizer k * he.permHom w * he.castSucc.symmetrizer k =
      if w (Fin.last _) = Fin.last _ then he.castSucc.symmetrizer k
      else he.castSucc.symmetrizer k * (1 - e (Fin.last n)) * he.castSucc.symmetrizer k := by
  set Q := he.castSucc.symmetrizer k
  have hl : ∀ v, Q * he.permHom (fixLast n v) = Q := fun v => by
    rw [he.permHom_fixLast]
    exact he.castSucc.symmetrizer_mul_permHom k v
  have hr : ∀ v, he.permHom (fixLast n v) * Q = Q := fun v => by
    rw [he.permHom_fixLast]
    exact he.castSucc.permHom_mul_symmetrizer k v
  by_cases hw : w (Fin.last _) = Fin.last _
  · rw [if_pos hw]
    obtain ⟨v, rfl⟩ := exists_fixLast hw
    rw [hl]
    exact he.castSucc.isIdempotentElem_symmetrizer k
  · rw [if_neg hw]
    set p : Fin (n + 2) := (Fin.last n).castSucc with hp
    set l : Fin (n + 2) := Fin.last (n + 1)
    have hpl : p ≠ l := Fin.castSucc_ne_last _
    have hxl : w.symm l ≠ l := fun e' => hw (by conv_lhs => rw [← e', w.apply_symm_apply])
    obtain ⟨v, hv⟩ := exists_fixLast (u := swap (w.symm l) p)
      (swap_apply_of_ne_of_ne hxl.symm hpl.symm)
    obtain ⟨u, hu⟩ := exists_fixLast (u := w * swap (w.symm l) p * swap p l)
      (show w (swap (w.symm l) p (swap p l l)) = l by
        rw [swap_apply_right, swap_apply_right, w.apply_symm_apply])
    have hw' : w = fixLast n u * swap p l * fixLast n v := by
      rw [hu, hv, mul_assoc (w * _), Equiv.swap_mul_self, mul_one, mul_assoc,
        Equiv.swap_mul_self, mul_one]
    rw [hw', map_mul, map_mul, ← mul_assoc Q, ← mul_assoc Q, hl, mul_assoc, hr,
      show swap p l = swap (Fin.last n).castSucc (Fin.last n).succ from by
        rw [Fin.succ_last], he.permHom_swap]

/-- **The recursion for the symmetriser.** -/
theorem symmetrizer_recursion (he : TLElements e) :
    he.symmetrizer k = he.castSucc.symmetrizer k -
      ((n + 1 : k) / (n + 2)) •
        (he.castSucc.symmetrizer k * e (Fin.last n) * he.castSucc.symmetrizer k) := by
  set Q := he.castSucc.symmetrizer k
  set P := he.symmetrizer k
  have hne : ((n + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hQP : Q * P = P := by
    show (((n + 1).factorial : k)⁻¹ • ∑ v, he.castSucc.permHom v) * P = P
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [← he.permHom_fixLast, P, he.permHom_mul_symmetrizer k]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hPQ : P * Q = P := he.symmetrizer_mul_symmetrizer_castSucc k
  have hcard : (Finset.univ.filter fun w : Perm (Fin (n + 2)) =>
      w (Fin.last _) = Fin.last _).card = (n + 1).factorial := by
    rw [show (Finset.univ.filter fun w : Perm (Fin (n + 2)) => w (Fin.last _) = Fin.last _) =
      Finset.univ.image (fixLast n) from Finset.ext fun w => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨exists_fixLast, fun ⟨v, hv⟩ => hv ▸ fixLast_last v⟩,
      Finset.card_image_of_injective _
        (show Function.Injective (fixLast n) from Perm.viaEmbeddingHom_injective _),
      Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  have hcard' : (Finset.univ.filter fun w : Perm (Fin (n + 2)) =>
      ¬ w (Fin.last _) = Fin.last _).card = (n + 1) * (n + 1).factorial := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Perm (Fin (n + 2))))) fun w => w (Fin.last _) = Fin.last _
    rw [hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_succ (n + 1)] at this
    linarith
  calc P = Q * P * Q := by rw [hQP, hPQ]
    _ = ((n + 2).factorial : k)⁻¹ • ∑ w, Q * he.permHom w * Q := by
      simp only [P, symmetrizer, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    _ = ((n + 2).factorial : k)⁻¹ • (((n + 1).factorial : k) • Q +
          (((n + 1) * (n + 1).factorial : ℕ) : k) • (Q * (1 - e (Fin.last n)) * Q)) := by
      simp only [Q, he.castSucc_mul_permHom_mul k, Finset.sum_ite, Finset.sum_const, hcard,
        hcard', Nat.cast_smul_eq_nsmul k]
    _ = Q - ((n + 1 : k) / (n + 2)) • (Q * e (Fin.last n) * Q) := by
      rw [mul_sub, sub_mul, mul_one, show Q * Q = Q from he.castSucc.isIdempotentElem_symmetrizer k,
        Nat.factorial_succ (n + 1)]
      have h2 : (n + 2 : k) ≠ 0 := by
        rw [show (n + 2 : k) = ((n + 2 : ℕ) : k) by push_cast; ring]
        exact Nat.cast_ne_zero.2 (by omega)
      have h2' : (n + 1 + 1 : k) ≠ 0 := by rwa [add_assoc, one_add_one_eq_two]
      match_scalars <;> field_simp <;> ring

end FoamCat.Kirby.TLElements

namespace FoamCat.Kirby.TLTwo

variable {A : Type*} [Ring A] {n : ℕ} {e : Fin (n + 1) → A}

/-- All generators but the last satisfy the relations of one strand less. -/
theorem castSucc (he : TLTwo e) : TLElements (e ∘ Fin.castSucc) :=
  he.elements.castSucc

variable (k : Type*) [Field k] [CharZero k] [Algebra k A]

/-- The symmetrizer absorbs that of all strands but the last, from the right. -/
theorem symmetrizer_mul_symmetrizer_castSucc (he : TLTwo e) :
    he.symmetrizer k * he.castSucc.symmetrizer k = he.symmetrizer k :=
  he.elements.symmetrizer_mul_symmetrizer_castSucc k

/-- The recursion for the symmetriser. -/
theorem symmetrizer_recursion (he : TLTwo e) :
    he.symmetrizer k = he.castSucc.symmetrizer k -
      ((n + 1 : k) / (n + 2)) •
        (he.castSucc.symmetrizer k * e (Fin.last n) * he.castSucc.symmetrizer k) :=
  he.elements.symmetrizer_recursion k

end FoamCat.Kirby.TLTwo
