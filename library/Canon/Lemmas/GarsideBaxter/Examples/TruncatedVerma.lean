/-
The finite-dimensional evaluation modules of quantum affine sl(2) as truncated Verma modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# Truncated evaluation Verma modules of quantum affine `sl(2)`

At the weight `μ = v ^ n` the raising currents of the evaluation Verma module do not lead from
the index `n + 1` to the index `n`, so the functions on `{0, …, n}` carry the quotient action.

## Main definitions

* `GarsideBaxter.SlTwo.truncRep`: the quotient action on `Fin (n + 1) → ℂ`;
* `GarsideBaxter.SlTwo.truncModule`: it is a finite-dimensional module of type 1.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.SlTwo

open QuantumGroup.CartanDatum (slTwo)

variable (q : ℂˣ)

/-- The restriction of a function on `ℕ` to `{0, …, n}`. -/
def restrictFirst (n : ℕ) : (ℕ → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ :=
  LinearMap.funLeft ℂ ℂ Fin.val

/-- The extension by zero of a function on `{0, …, n}`. -/
def extendFirst (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℕ → ℂ where
  toFun f j := if h : j < n + 1 then f ⟨j, h⟩ else 0
  map_add' f g := by funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

/-- The restriction to the first coordinates on a coordinate. -/
@[simp]
theorem restrictFirst_apply (n : ℕ) (f : ℕ → ℂ) (i : Fin (n + 1)) : restrictFirst n f i = f i :=
  rfl

/-- Restricting an extension gives it back. -/
@[simp]
theorem restrictFirst_extendFirst (n : ℕ) (f : Fin (n + 1) → ℂ) :
    restrictFirst n (extendFirst n f) = f := by
  funext i
  simp only [extendFirst, restrictFirst_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_pos i.is_lt]

variable {q} (hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0)

/-- At the weight `v ^ n` the raising coefficient vanishes at `n`. -/
theorem vermaCoeff_pow (n : ℕ) : vermaCoeff slTwo q (qPow slTwo q 0 ^ n) n = 0 := by
  simp [vermaCoeff]

/-- The evaluation Verma module on the image of a generator. -/
theorem vermaRep_mk_ι (μ a : ℂˣ) (g : Gen (Fin 1)) :
    vermaRep slTwo q μ a hv (mk slTwo q (FreeAlgebra.ι ℂ g)) = vermaGen slTwo q μ a g := by
  rw [vermaRep, lift_mk, FreeAlgebra.lift_ι_apply]

/-- The functions vanishing on `{0, …, n}` form a submodule of the Verma module of weight
`v ^ n`. -/
theorem restrictFirst_vermaRep_eq_zero (n : ℕ) (a : ℂˣ) (u : QuantumAffine slTwo q) :
    ∀ f, restrictFirst n f = 0 →
      restrictFirst n (vermaRep slTwo q (qPow slTwo q 0 ^ n) a hv u f) = 0 := by
  obtain ⟨w, rfl⟩ := mk_surjective (C := slTwo) (q := q) u
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro f hf
    simp [Algebra.algebraMap_eq_smul_one, hf]
  | add w w' hw hw' =>
    intro f hf
    simp [hw f hf, hw' f hf]
  | mul w w' hw hw' =>
    intro f hf
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact hw _ (hw' f hf)
  | grade1 g =>
    intro f hf
    have hf' : ∀ j, j ≤ n → f j = 0 := fun j hj => congrFun hf ⟨j, Nat.lt_succ_of_le hj⟩
    rw [vermaRep_mk_ι]
    funext i
    obtain ⟨j, hj⟩ := i
    have hfj : f j = 0 := hf' j (Nat.le_of_lt_succ hj)
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · rcases eq_or_ne s 1 with rfl | hs
      · rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
        · simp [vermaGen, vermaRaise, hf' (j + 1) h]
        · simp [vermaGen, vermaRaise, vermaCoeff_pow]
      · rcases j with _ | j
        · simp [vermaGen, vermaLower, hs]
        · simp [vermaGen, vermaLower, hs, hf' j (by omega)]
    · simp [vermaGen, hfj]
    · simp [vermaGen, hfj]
    · simp [vermaGen, hfj]

/-- The action on the restrictions depends on the restriction alone. -/
theorem restrictFirst_vermaRep_congr (n : ℕ) (a : ℂˣ) (u : QuantumAffine slTwo q) (f : ℕ → ℂ) :
    restrictFirst n (vermaRep slTwo q (qPow slTwo q 0 ^ n) a hv u
        (extendFirst n (restrictFirst n f))) =
      restrictFirst n (vermaRep slTwo q (qPow slTwo q 0 ^ n) a hv u f) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact restrictFirst_vermaRep_eq_zero hv n a u _ (by simp)

/-- The quotient of the Verma module of weight `v ^ n` on the functions on `{0, …, n}`. -/
noncomputable def truncRep (n : ℕ) (a : ℂˣ) :
    QuantumAffine slTwo q →ₐ[ℂ] Module.End ℂ (Fin (n + 1) → ℂ) where
  toFun u := restrictFirst n ∘ₗ vermaRep slTwo q (qPow slTwo q 0 ^ n) a hv u ∘ₗ extendFirst n
  map_one' := LinearMap.ext fun f => by simp
  map_mul' u w := LinearMap.ext fun f => by
    simp only [map_mul, LinearMap.comp_apply, Module.End.mul_apply]
    rw [restrictFirst_vermaRep_congr]
  map_zero' := LinearMap.ext fun f => by simp
  map_add' u w := LinearMap.ext fun f => by simp
  commutes' r := LinearMap.ext fun f => by simp [Algebra.algebraMap_eq_smul_one]

/-- The values of the quotient on restrictions. -/
theorem truncRep_restrictFirst (n : ℕ) (a : ℂˣ) (u : QuantumAffine slTwo q) (f : ℕ → ℂ) :
    truncRep hv n a u (restrictFirst n f) =
      restrictFirst n (vermaRep slTwo q (qPow slTwo q 0 ^ n) a hv u f) :=
  restrictFirst_vermaRep_congr hv n a u f

/-- The central element acts as `1`. -/
theorem truncRep_cHalf (n : ℕ) (a : ℂˣ) : truncRep hv n a (cHalf slTwo q 1) = 1 := by
  refine LinearMap.ext fun f => ?_
  rw [← restrictFirst_extendFirst n f, truncRep_restrictFirst, cHalf, freeC, vermaRep_mk_ι]
  simp [vermaGen]

/-- The coordinate functions are weight vectors: `k` is `v ^ (n - 2 i)` at `i`. -/
theorem truncRep_k_single (n : ℕ) (a : ℂˣ) (s : ℤˣ) (i : Fin (n + 1)) (c : ℂ) :
    truncRep hv n a (QuantumAffine.k slTwo q s 0) (Pi.single i c) =
      (((qPow slTwo q 0 ^ ((n : ℤ) - 2 * i)) ^ (s : ℤ) : ℂˣ) : ℂ) • Pi.single i c := by
  have h : Pi.single i c = restrictFirst n (Pi.single (i : ℕ) c) := by
    funext j
    simp [Pi.single_apply, Fin.val_inj]
  rw [h, truncRep_restrictFirst, QuantumAffine.k, freeK, vermaRep_mk_ι]
  funext j
  simp only [vermaGen, restrictFirst_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hj
  · have hw : vermaWeight slTwo q (qPow slTwo q 0 ^ n) j =
        qPow slTwo q 0 ^ ((n : ℤ) - 2 * (j : ℕ)) := by
      rw [vermaWeight, ← zpow_natCast, ← zpow_add, neg_mul, sub_eq_add_neg]
    simp [hw]
  · simp [Fin.val_inj, hj]

/-- The truncated Verma module is a finite-dimensional module of type 1. -/
noncomputable def truncModule (n : ℕ) (a : ℂˣ) : TypeOneModule slTwo q :=
  letI : Module.Finite ℂ (RepModule (truncRep hv n a)) :=
    inferInstanceAs (Module.Finite ℂ (Fin (n + 1) → ℂ))
  { carrier := RepModule (truncRep hv n a)
    typeOne := by
      refine ⟨fun v => ?_, eq_top_iff.2 fun v _ => ?_⟩
      · obtain ⟨f, rfl⟩ := (RepModule.of (truncRep hv n a)).surjective v
        rw [RepModule.smul_of, truncRep_cHalf, Module.End.one_apply]
      · obtain ⟨f, rfl⟩ := (RepModule.of (truncRep hv n a)).surjective v
        rw [← Finset.univ_sum_single f, map_sum]
        refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem
          (fun _ => (n : ℤ) - 2 * i) fun j => ?_
        rw [Fin.eq_zero j, RepModule.smul_of, truncRep_k_single, map_smul, Units.val_one,
          zpow_one] }

end GarsideBaxter.SlTwo
