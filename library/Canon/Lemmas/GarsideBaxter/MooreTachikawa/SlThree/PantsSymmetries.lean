/-
Index shifts and duality of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Bracket

/-!
# Index shifts and duality

A cyclic shift of the indices on each leg is the translation by three even permutation matrices;
it preserves the brackets of the coordinates and the translates of the plane.  So does the duality
that negates and transposes the moments and exchanges the negatives of the tensor and cotensor:
it is the inverse transpose followed by the odd permutation `m ↦ -m`.  Together they move a point
with a non-zero tensor or cotensor to one where the first entry of the tensor is not zero.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.shiftVar k`: the shift on the coordinates.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.rename_shiftVar_bracketTable`: shifts preserve the brackets.
* `GarsideBaxter.MooreTachikawa.SlThree.rename_shiftVar_mem_pantsIdeal`,
  `GarsideBaxter.MooreTachikawa.SlThree.dualHom_mem_pantsIdeal`: the ideal is preserved.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The cyclic shift of the indices by `k l` on the leg `l`. -/
def shiftVar (k : Fin 3 → Fin 3) : Var → Var
  | .moment l i j => .moment l (i + k l) (j + k l)
  | .tensor u => .tensor (u + k)
  | .cotensor u => .cotensor (u + k)

/-- A tensor index with one entry replaced, shifted. -/
theorem update_add_apply (u k : Fin 3 → Fin 3) (l i : Fin 3) :
    update (u + k) l (i + k l) = update u l i + k := by
  ext1 m
  rcases eq_or_ne m l with rfl | hm <;> simp [*]

/-- Shifting both indices does not change whether they agree off a leg. -/
theorem update_add_eq_iff (u v k : Fin 3 → Fin 3) (l : Fin 3) :
    update (u + k) l 0 = update (v + k) l 0 ↔ update u l 0 = update v l 0 := by
  simp only [funext_iff]
  refine forall_congr' fun m ↦ ?_
  rcases eq_or_ne m l with rfl | hm <;> simp [*]

/-- An even permutation of the indices does not change the sign of a triple. -/
theorem levi_add (u : Fin 3 → Fin 3) (a : Fin 3) :
    InvariantTheory.levi ℂ (fun r ↦ u r + a) = InvariantTheory.levi ℂ u := by
  have hsign : Equiv.Perm.sign (Equiv.addRight a).symm = 1 := by
    fin_cases a <;> decide
  have h : ((1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix (fun r ↦ u r + a) id) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix u id).submatrix id (Equiv.addRight a).symm := by
    ext r j
    simp [one_apply, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  rw [InvariantTheory.levi, h, det_permute', hsign]
  simp [InvariantTheory.levi]

/-- The signs of shifted triples of indices. -/
theorem legSign_add (u v w k : Fin 3 → Fin 3) :
    legSign (u + k) (v + k) (w + k) = legSign u v w :=
  Finset.prod_congr rfl fun l _ ↦ by
    rw [← levi_add ![u l, v l, w l] (k l)]
    congr 1
    ext r : 1
    fin_cases r <;> rfl

/-- The substitution of a traceless moment entry by the shift. -/
theorem rename_shiftVar_momentEntry (k : Fin 3 → Fin 3) (l i j : Fin 3) :
    rename (shiftVar k) (momentEntry l i j) = momentEntry l (i + k l) (j + k l) := by
  simp only [momentEntry, map_sub, map_smul, map_sum, rename_X, shiftVar,
    add_left_inj]
  exact congrArg _ (congrArg _ (Equiv.sum_comp (Equiv.addRight (k l))
    fun m ↦ (X (.moment l m m) : VarPolynomial)))

/-- Shifts preserve the brackets of the coordinates. -/
theorem rename_shiftVar_bracketTable (k : Fin 3 → Fin 3) (x y : Var) :
    rename (shiftVar k) (bracketTable x y) = bracketTable (shiftVar k x) (shiftVar k y) := by
  symm
  have hsum : ∀ F : (Fin 3 → Fin 3) → VarPolynomial, ∑ w, F w = ∑ w, F (w + k) := fun F ↦
    (Equiv.sum_comp (Equiv.addRight k) F).symm
  rcases x with ⟨l, i, j⟩ | u | u <;> rcases y with ⟨l', i', j'⟩ | v | v <;>
    simp only [shiftVar, bracketTable, map_sub, map_neg, map_sum, map_smul,
      apply_ite (rename (shiftVar k)), map_zero, rename_X, add_left_inj]
  · rcases eq_or_ne l l' with rfl | h <;> simp [*]
  iterate 2
    · by_cases h : v l = j <;> by_cases h' : v l = i <;>
        simp [*, Pi.add_apply, ← update_add_apply]
  · by_cases h : u l' = j' <;> simp [*, Pi.add_apply, ← update_add_apply]
  · rw [hsum]
    simp [legSign_add]
  · simp [update_add_eq_iff, rename_shiftVar_momentEntry, Pi.add_apply]
  · by_cases h : u l' = i' <;> simp [*, Pi.add_apply, ← update_add_apply]
  · simp [update_add_eq_iff, rename_shiftVar_momentEntry, Pi.add_apply]
  · rw [hsum]
    simp [legSign_add]

/-- The translates of the plane are carried to one another by the shifts. -/
theorem exists_orbitPoint_shiftVar (k : Fin 3 → Fin 3)
    (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    ∃ g', ∀ x, orbitPoint g s (shiftVar k x) = orbitPoint g' s x := by
  have hsign : ∀ a : Fin 3, Equiv.Perm.sign (Equiv.addRight a) = 1 := by decide
  let g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ := fun l ↦
    ⟨(g l).1.submatrix (Equiv.addRight (k l)) id, by
      rw [det_permute, hsign, (g l).2]; simp⟩
  have hinv : ∀ l, (g' l)⁻¹.1 = (g l)⁻¹.1.submatrix id (Equiv.addRight (k l)) := fun l ↦ by
    let h : SpecialLinearGroup (Fin 3) ℂ := ⟨(g l)⁻¹.1.submatrix id (Equiv.addRight (k l)), by
      rw [det_permute', hsign, (g l)⁻¹.2]; simp⟩
    have hh : g' l * h = 1 := Subtype.ext <| by
      show (g l).1.submatrix (Equiv.addRight (k l)) id *
        (g l)⁻¹.1.submatrix id (Equiv.addRight (k l)) = 1
      rw [← submatrix_mul _ _ _ _ _ bijective_id, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
      exact submatrix_one _ (Equiv.injective _)
    rw [inv_eq_of_mul_eq_one_right hh]
  refine ⟨g', fun x ↦ ?_⟩
  rcases x with ⟨l, i, j⟩ | u | u <;> simp only [shiftVar, orbitPoint, hinv] <;> rfl

/-- The translates of the plane are carried to one another by the duality. -/
theorem exists_orbitPoint_dualVar (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) :
    ∃ g' s', ∑ m, s' m = 0 ∧ ∀ x, -orbitPoint g s (dualVar x) = orbitPoint g' s' x := by
  have hsign : Equiv.Perm.sign (Equiv.neg (Fin 3)) = -1 := by decide
  let g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ := fun l ↦
    ⟨-((g l)⁻¹.1ᵀ.submatrix id (Equiv.neg (Fin 3))), by
      rw [det_neg, det_permute', hsign, det_transpose, (g l)⁻¹.2]; norm_num⟩
  have hinv : ∀ l, (g' l)⁻¹.1 = -((g l).1ᵀ.submatrix (Equiv.neg (Fin 3)) id) := fun l ↦ by
    let h : SpecialLinearGroup (Fin 3) ℂ :=
      ⟨-((g l).1ᵀ.submatrix (Equiv.neg (Fin 3)) id), by
        rw [det_neg, det_permute, hsign, det_transpose, (g l).2]; norm_num⟩
    have hh : g' l * h = 1 := Subtype.ext <| by
      show -((g l)⁻¹.1ᵀ.submatrix id (Equiv.neg (Fin 3))) *
        -((g l).1ᵀ.submatrix (Equiv.neg (Fin 3)) id) = 1
      rw [neg_mul_neg, submatrix_mul_equiv, submatrix_id_id, ← transpose_mul,
        ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
      simp
    rw [inv_eq_of_mul_eq_one_right hh]
  refine ⟨g', fun m ↦ -s (-m), ?_, fun x ↦ ?_⟩
  · rw [Finset.sum_neg_distrib]
    exact neg_eq_zero.2 ((Equiv.sum_comp (Equiv.neg (Fin 3)) s).trans hs)
  rcases x with ⟨l, i, j⟩ | u | u <;>
    simp only [dualVar, orbitPoint, hinv] <;>
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (Fin 3)), ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [g']
    ring
  all_goals
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    fin_cases m <;>
      simp [g', Fin.prod_univ_three, show (-1 : Fin 3) = 2 from rfl,
        show (-2 : Fin 3) = 1 from rfl] <;> ring_nf <;> simp

/-- Shifts preserve the ideal of the trinion. -/
theorem rename_shiftVar_mem_pantsIdeal (k : Fin 3 → Fin 3) {p : VarPolynomial}
    (hp : p ∈ pantsIdeal) : rename (shiftVar k) p ∈ pantsIdeal :=
  mem_pantsIdeal.2 fun g s hs ↦ by
    obtain ⟨g', hg'⟩ := exists_orbitPoint_shiftVar k g s
    rw [aeval_rename, show orbitPoint g s ∘ shiftVar k = orbitPoint g' s from funext hg']
    exact mem_pantsIdeal.1 hp g' s hs

/-- The duality preserves the ideal of the trinion. -/
theorem dualHom_mem_pantsIdeal {p : VarPolynomial} (hp : p ∈ pantsIdeal) :
    dualHom p ∈ pantsIdeal :=
  mem_pantsIdeal.2 fun g s hs ↦ by
    obtain ⟨g', s', hs', hg'⟩ := exists_orbitPoint_dualVar g s hs
    rw [dualHom, ← AlgHom.comp_apply, comp_aeval,
      show (fun x ↦ aeval (orbitPoint g s) (-X (dualVar x) : VarPolynomial)) = orbitPoint g' s' from
        funext fun x ↦ by rw [map_neg, aeval_X, hg']]
    exact mem_pantsIdeal.1 hp g' s' hs'

end GarsideBaxter.MooreTachikawa.SlThree
