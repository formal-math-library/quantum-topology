import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Casimir
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The components of the Casimir tensor for the Coxeter automorphism

Belavin and Drinfeld (*Solutions of the classical Yang–Baxter equation for simple Lie algebras*, §6)
write the Casimir tensor as the sum of its components `t_j` in `g_j ⊗ g_{-j}`, where `g_j` consists
of the eigenvectors of the Coxeter automorphism for the value `exp (2 π i j / h)`.  These components
are the tensors `coxeterCasimir`, and no others.

## Main results

* `LieAlgebra.BelavinDrinfeld.forall_eq_coxeterCasimir_iff`
-/

noncomputable section

open Complex Module TensorProduct
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeldTriple
open scoped Real

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base}
  {B : LinearMap.BilinForm ℂ g} {e : Dual ℂ H → g} {h : ℕ} [NeZero h] {C : g ≃ₗ⁅ℂ⁆ g}

/-- The eigenvalue of a root space depends on the residue of the height. -/
private theorem exp_height {n : ℤ} {j : ZMod h} (hn : (n : ZMod h) = j) :
    exp (2 * π * I * n / h) = exp (2 * π * I * j.val / h) := by
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne h)
  obtain ⟨m, hm⟩ : (h : ℤ) ∣ n - j.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hn]
  refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have h1 : (n : ℂ) = j.val + h * m := by
    rw [← sub_eq_iff_eq_add']
    exact_mod_cast hm
  rw [h1]
  field_simp

open Classical in
/-- **The tensors `coxeterCasimir` are the components of the Casimir tensor.**  Let `B` be an
invariant nondegenerate form on a simple Lie algebra and `e` normalised root vectors.  Let the
automorphism `C` be the identity on `H` and `exp (2 π i ht β / h)` on the root space of every root
`β`, and let `g_j` be its eigenspace for the value `exp (2 π i j / h)`.  Then a family `t` is the
family of the tensors `coxeterCasimir B b e h j` exactly if `t j` lies in `g_j ⊗ g_{-j}` for every
`j` and the sum of the family is the Casimir tensor of `B`. -/
theorem forall_eq_coxeterCasimir_iff (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g)
    (he : IsNormalisedRootVectors B H e) (hH : ∀ x ∈ H, C x = x)
    (hC : ∀ β : H.root, ∀ x ∈ rootSpace H β.1,
      C x = exp (2 * π * I * b.height β / h) • x) (t : ZMod h → g ⊗[ℂ] g) :
    (∀ j, t j = coxeterCasimir B b e h j) ↔
      (∀ j, t j ∈ LinearMap.range (TensorProduct.map
        (End.eigenspace (C : g →ₗ[ℂ] g) (exp (2 * π * I * j.val / h))).subtype
        (End.eigenspace (C : g →ₗ[ℂ] g) (exp (2 * π * I * (-j).val / h))).subtype)) ∧
      ∑ j, t j = casimirTensor B := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  let E : ZMod h → Submodule ℂ g := fun j =>
    End.eigenspace (C : g →ₗ[ℂ] g) (exp (2 * π * I * j.val / h))
  let P : ZMod h → Submodule ℂ (g ⊗[ℂ] g) := fun j =>
    LinearMap.range (TensorProduct.map (E j).subtype (E (-j)).subtype)
  have hP {j : ZMod h} {x y : g} (hx : x ∈ E j) (hy : y ∈ E (-j)) : x ⊗ₜ[ℂ] y ∈ P j :=
    ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  have hE {j : ZMod h} {β : H.root} (hj : (b.height β : ZMod h) = j) :
      e ((rootSystem H).root β) ∈ E j := by
    refine End.mem_eigenspace_iff.2 ?_
    rw [← exp_height hj]
    exact hC β _ (he β).1
  have hmem (j : ZMod h) : coxeterCasimir B b e h j ∈ P j := by
    refine add_mem ?_ (sum_mem fun β _ => ?_)
    · split_ifs with hj
      · subst hj
        have h0 {x : g} (hx : x ∈ H) : x ∈ E 0 := End.mem_eigenspace_iff.2 (by simpa using hH x hx)
        induction cartanCasimir B H using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact add_mem hx hy
        | tmul x y => exact hP (h0 x.2) (by rw [neg_zero]; exact h0 y.2)
      · exact zero_mem _
    · split_ifs with hj
      · let := (rootSystem H).indexNeg
        refine hP (hE hj) ?_
        rw [← root_neg]
        refine hE ?_
        rw [← hj, ← Int.cast_neg]
        exact congrArg _ (b.height_reflectionPerm_self β)
      · exact zero_mem _
  have hsum := sum_coxeterCasimir (b := b) hc hBκ he h
  constructor
  · intro ht
    exact ⟨fun j => ht j ▸ hmem j, by rw [← hsum]; exact Finset.sum_congr rfl fun j _ => ht j⟩
  · rintro ⟨ht, hs⟩ j
    let f : End ℂ (g ⊗[ℂ] g) := TensorProduct.map (C : g →ₗ[ℂ] g) LinearMap.id
    have hf (j : ZMod h) : P j ≤ End.eigenspace f (exp (2 * π * I * j.val / h)) := by
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul x y =>
        refine End.mem_eigenspace_iff.2 ?_
        change C x.1 ⊗ₜ[ℂ] y.1 = _ • (x.1 ⊗ₜ[ℂ] y.1)
        rw [show C x.1 = _ from End.mem_eigenspace_iff.1 x.2, TensorProduct.smul_tmul']
    have hinj : Function.Injective fun j : ZMod h => exp (2 * π * I * j.val / h) := by
      intro i j hij
      have hh := NeZero.ne h
      have h1 : exp (2 * π * I / h) ^ i.val = exp (2 * π * I / h) ^ j.val := by
        rw [← exp_nat_mul, ← exp_nat_mul]
        convert hij using 2 <;> ring
      exact ZMod.val_injective h
        ((isPrimitiveRoot_exp h hh).pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h1)
    have hind := (f.eigenspaces_iSupIndep.comp hinj)
    exact (iSupIndep_iff_finsetSum_eq_imp_eq _).1 hind Finset.univ t (coxeterCasimir B b e h)
      (fun j _ => ⟨hf j (ht j), hf j (hmem j)⟩) (hs.trans hsum.symm) j (Finset.mem_univ j)

end LieAlgebra.BelavinDrinfeld

end
