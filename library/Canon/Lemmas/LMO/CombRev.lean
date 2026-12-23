import Canon.Lemmas.LMO.TreeRelations

/-!
# The inversion of the legs of the trees `T_τ` of Le, Murakami and Ohtsuki

The inversion of the legs of a tree `T_τ` with `k` trivalent vertices, which renames the leg `i`
as `k + 1 - i`, reverses the cyclic order at each trivalent vertex and reverses the order of the
hanging legs along the spine. So it carries the class of `T_τ` to `(-1)^k` times the class of
`T_τ'`, where `τ'` is `τ` conjugated by the inversion of `k` points. This is the first step of
the proof of Lemma 2.3 of the source.

## Main results

* `LMO.relabelLegs_rev_comb`: the inversion of the legs on the class of `T_τ`.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

/-- The list of the values of a function on `Fin n`, reversed, is the list of the values of the
function composed with the inversion of `Fin n`. -/
theorem reverse_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_ofFn] at h1
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [List.length_ofFn, Fin.val_rev]
    omega

/-- The inversion of the legs carries the `j`-th hanging leg to the hanging leg of the inverted
index. -/
theorem rev_hangEmb {k : ℕ} (j : Fin k) : Fin.rev (hangEmb k j) = hangEmb k j.rev := by
  apply Fin.ext
  simp only [hangEmb_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  omega

variable (R : Type*) [CommRing R]

/-- The inversion of the legs, which renames the leg `i` as `k + 1 - i`, carries the class of the
tree `T_τ` to the class of `T_τ'` with a sign for each of its `k` trivalent vertices, where `τ'`
is `τ` conjugated by the inversion of `k` points. -/
theorem relabelLegs_rev_comb {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Space.relabelLegs R Fin.revPerm ((comb τ).cls R) =
      (-1 : R) ^ k • (comb (Fin.revPerm * τ * Fin.revPerm)).cls R := by
  rw [comb_cls_eq_combWord, comb_cls_eq_combWord, relabelLegs_combWord]
  have hw : (0 :: ((List.ofFn τ).map (hangEmb k) ++ [Fin.last (k + 1)])).map
      (Fin.revPerm : Equiv.Perm (Fin (k + 2))) =
      (0 :: ((List.ofFn (Fin.revPerm * τ * Fin.revPerm : Equiv.Perm (Fin k))).map (hangEmb k) ++
        [Fin.last (k + 1)])).reverse := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.reverse_cons,
      List.reverse_append, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_ofFn, reverse_ofFn_eq]
    have h0 : (Fin.revPerm : Equiv.Perm (Fin (k + 2))) 0 = Fin.last (k + 1) := by
      rw [Fin.revPerm_apply]
      exact Fin.rev_zero _
    have hl : (Fin.revPerm : Equiv.Perm (Fin (k + 2))) (Fin.last (k + 1)) = 0 := by
      rw [Fin.revPerm_apply]
      exact Fin.rev_last _
    have hf : (⇑(Fin.revPerm : Equiv.Perm (Fin (k + 2))) ∘ ⇑(hangEmb k) ∘ ⇑τ) =
        fun i => (⇑(hangEmb k) ∘ ⇑(Fin.revPerm * τ * Fin.revPerm : Equiv.Perm (Fin k))) i.rev := by
      funext i
      simp only [Function.comp_apply, Equiv.Perm.coe_mul, Fin.revPerm_apply, Fin.rev_rev,
        rev_hangEmb]
    rw [h0, hl, hf]
  rw [hw, combWord_reverse]
  congr 1
  simp [pow_add]

end LMO

end
