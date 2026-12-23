/-
The symplectic form of the tensor cube of the plane and maps acting on one of its legs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The tensor cube of the symplectic plane

A basis vector of `ℂ² ⊗ ℂ² ⊗ ℂ²` is a map `Fin 3 → Fin 2`, a family indexed by these is a vector
with values in a module, a `2 × 2` matrix acts on one leg of it and the tensor cube of the form
`ω` pairs two families.

## Main definitions

* `GarsideBaxter.MooreTachikawa.planeForm`: the matrix of `ω`.
* `GarsideBaxter.MooreTachikawa.legForm`: the form `ω ⊗ ω ⊗ ω` on basis vectors.
* `GarsideBaxter.MooreTachikawa.legMap r M A`: the matrix `M` on the leg `r` of `A`.
* `GarsideBaxter.MooreTachikawa.legPairing A B`: half the pairing of two families.

## Main results

* `GarsideBaxter.MooreTachikawa.legPairing_legMap`: the adjugate is the adjoint.
* `GarsideBaxter.MooreTachikawa.sum_legForm_legMap`: determinant one preserves the form.
-/

noncomputable section

open Function Matrix

namespace GarsideBaxter.MooreTachikawa

/-- An index of three legs is the list of its values. -/
theorem vecCons_three_eta {α : Type*} (u : Fin 3 → α) : ![u 0, u 1, u 2] = u := by
  ext r
  fin_cases r <;> rfl

/-- The first index of a basis vector changed. -/
theorem update_zero_eq (u : Fin 3 → Fin 2) (k : Fin 2) : update u 0 k = ![k, u 1, u 2] := by
  ext r
  fin_cases r <;> rfl

/-- The second index of a basis vector changed. -/
theorem update_one_eq (u : Fin 3 → Fin 2) (k : Fin 2) : update u 1 k = ![u 0, k, u 2] := by
  ext r
  fin_cases r <;> rfl

/-- The third index of a basis vector changed. -/
theorem update_two_eq (u : Fin 3 → Fin 2) (k : Fin 2) : update u 2 k = ![u 0, u 1, k] := by
  ext r
  fin_cases r <;> rfl

/-- The area form of the plane on basis vectors. -/
def planeForm {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

/-- The tensor cube of the area form on basis vectors. -/
def legForm (u w : Fin 3 → Fin 2) : ℂ :=
  ∏ r, planeForm (u r) (w r)

/-- The factor of one leg in the form. -/
theorem legForm_eq (u w : Fin 3 → Fin 2) (r : Fin 3) :
    legForm u w = planeForm (u r) (w r) * ∏ s ∈ Finset.univ.erase r, planeForm (u s) (w s) :=
  (Finset.mul_prod_erase Finset.univ (fun s ↦ planeForm (u s) (w s)) (Finset.mem_univ r)).symm

/-- The form with the left argument changed on one leg. -/
theorem legForm_update_left (u w : Fin 3 → Fin 2) (r : Fin 3) (k : Fin 2) :
    legForm (update u r k) w =
      planeForm k (w r) * ∏ s ∈ Finset.univ.erase r, planeForm (u s) (w s) := by
  rw [legForm_eq _ _ r, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun s hs ↦ by
    rw [update_of_ne (Finset.ne_of_mem_erase hs)])

/-- The form with the right argument changed on one leg. -/
theorem legForm_update_right (u w : Fin 3 → Fin 2) (r : Fin 3) (k : Fin 2) :
    legForm u (update w r k) =
      planeForm (u r) k * ∏ s ∈ Finset.univ.erase r, planeForm (u s) (w s) := by
  rw [legForm_eq _ _ r, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun s hs ↦ by
    rw [update_of_ne (Finset.ne_of_mem_erase hs)])

/-- The form is skew. -/
theorem legForm_swap (u w : Fin 3 → Fin 2) : legForm w u = -legForm u w := by
  have h : ∀ a b, (planeForm b a : ℂ) = -1 * planeForm a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [planeForm]
  simp only [legForm, fun r ↦ h (u r) (w r), Finset.prod_mul_distrib, Finset.prod_const]
  norm_num

/-- The form of a vector with itself vanishes. -/
theorem legForm_self (u : Fin 3 → Fin 2) : legForm u u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ 0) (by generalize u 0 = a; fin_cases a <;> simp [planeForm])

/-- The form squares to minus one. -/
theorem sum_legForm_mul_legForm (u w : Fin 3 → Fin 2) :
    ∑ v, legForm u v * legForm v w = if u = w then -1 else 0 := by
  have h : ∀ a b, ∑ c, (planeForm a c : ℂ) * planeForm c b = if a = b then -1 else 0 :=
      fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [planeForm]
  simp only [legForm, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r c ↦ planeForm (u r) c * planeForm c (w r))]
  simp only [h]
  split_ifs with huw
  · subst huw
    norm_num
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 huw
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- Changing a leg of the summation index and the new value exchange places. -/
theorem sum_update {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (r : ι) (F : κ → κ → (ι → κ) → (ι → κ) → M) :
    ∑ u : ι → κ, ∑ k, F (u r) k (update u r k) u =
      ∑ v : ι → κ, ∑ l, F l (v r) v (update v r l) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun p ↦ (update p.1 r p.2, p.1 r), fun p ↦ (update p.1 r p.2, p.1 r),
    fun p ↦ by simp, fun p ↦ by simp⟩ _ _ fun p ↦ by simp

variable {S T : Type*}

section Module

variable [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  (r : Fin 3) (M N : Matrix (Fin 2) (Fin 2) ℂ) (A : (Fin 3 → Fin 2) → S)

/-- The matrix `M` on the leg `r` of the family `A`. -/
def legMap (u : Fin 3 → Fin 2) : S :=
  ∑ k, M (u r) k • A (update u r k)

/-- The identity on a leg. -/
theorem legMap_one : legMap r 1 A = A := by
  funext u
  simp [legMap, Matrix.one_apply]

/-- Matrices on one leg compose. -/
theorem legMap_legMap : legMap r M (legMap r N A) = legMap r (M * N) A := by
  funext u
  simp only [legMap, update_self, update_idem, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- Matrices on different legs commute. -/
theorem legMap_comm {s : Fin 3} (hrs : r ≠ s) :
    legMap r M (legMap s N A) = legMap s N (legMap r M A) := by
  funext u
  simp only [legMap, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [update_of_ne hrs.symm, update_of_ne hrs, update_comm hrs.symm, mul_comm]

/-- A linear map passes through a matrix on a leg. -/
theorem map_legMap {F : Type*} [FunLike F S T] [LinearMapClass F ℂ S T] (f : F)
    (u : Fin 3 → Fin 2) : f (legMap r M A u) = legMap r M (fun w ↦ f (A w)) u := by
  simp [legMap, map_smul]

/-- Sums of matrices on a leg. -/
theorem legMap_add : legMap r (M + N) A = legMap r M A + legMap r N A := by
  funext u
  simp [legMap, add_smul, Finset.sum_add_distrib]

/-- Multiples of matrices on a leg. -/
theorem legMap_smul (c : ℂ) : legMap r (c • M) A = c • legMap r M A := by
  funext u
  simp [legMap, smul_smul]

/-- Relabelling the legs. -/
theorem legMap_comp (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fin 2) :
    legMap r M A (u ∘ σ) = legMap (σ r) M (fun w ↦ A (w ∘ σ)) u := by
  simp [legMap, Function.update_comp_equiv]

end Module

variable [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]

/-- Half the pairing of two families by the form, the second in the first argument. -/
def legPairing (A B : (Fin 3 → Fin 2) → S) : S :=
  (1 / 2 : ℂ) • ∑ u, ∑ w, legForm w u • (A u * B w)

variable (A B A' B' : (Fin 3 → Fin 2) → S)

/-- The pairing is additive in the second family. -/
theorem legPairing_add_right : legPairing A (B + B') = legPairing A B + legPairing A B' := by
  simp [legPairing, mul_add, smul_add, Finset.sum_add_distrib]

/-- The pairing is homogeneous in the second family. -/
theorem legPairing_smul_right (c : ℂ) : legPairing A (c • B) = c • legPairing A B := by
  simp [legPairing, Finset.smul_sum, smul_smul]
  congr! 2 with u _ w _
  ring_nf

/-- An algebra map passes through the pairing. -/
theorem map_legPairing {F : Type*} [FunLike F S T] [AlgHomClass F ℂ S T] (f : F) :
    f (legPairing A B) = legPairing (fun u ↦ f (A u)) fun u ↦ f (B u) := by
  simp [legPairing, map_sum, map_smul, map_mul]

/-- **The adjugate of a matrix on a leg is its adjoint.** -/
theorem legPairing_legMap (r : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    legPairing (legMap r M A) B = legPairing A (legMap r M.adjugate B) := by
  have hM : ∀ a b, ∑ k, planeForm a k * M k b = ∑ l, M.adjugate l a * planeForm l b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [planeForm, Matrix.adjugate_fin_two]
  simp only [legPairing, legMap, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  calc ∑ u, ∑ w, ∑ k, (1 / 2 * (legForm w u * M (u r) k)) • (A (update u r k) * B w)
      = ∑ u, ∑ k, ∑ w, (1 / 2 * (legForm w u * M (u r) k)) • (A (update u r k) * B w) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ v, ∑ l, ∑ w, (1 / 2 * (legForm w (update v r l) * M l (v r))) • (A v * B w) :=
        sum_update r fun a k v u ↦ ∑ w, (1 / 2 * (legForm w u * M a k)) • (A v * B w)
    _ = ∑ u, ∑ w, ∑ k, (1 / 2 * (legForm (update w r k) u * M.adjugate k (w r))) •
          (A u * B w) := Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        simp only [legForm_update_left, legForm_update_right, mul_comm (planeForm _ _) (∏ s ∈ _, _),
          mul_assoc, ← Finset.mul_sum, hM]
        exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
    _ = _ := Finset.sum_congr rfl fun u _ ↦
        (sum_update r fun a k v w ↦
          (1 / 2 * (legForm w u * M.adjugate a k)) • (A u * B v)).symm

omit [CommRing S] [Algebra ℂ S] in
/-- **A matrix of determinant one on a leg preserves the form.** -/
theorem sum_legForm_legMap (r : Fin 3) {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.det = 1)
    (u w : Fin 3 → Fin 2) :
    ∑ k, ∑ l, N (u r) k * (N (w r) l * legForm (update u r k) (update w r l)) = legForm u w := by
  have h : ∀ a b, ∑ k, ∑ l, N a k * (N b l * planeForm k l) = planeForm a b := fun a b ↦ by
    rw [Matrix.det_fin_two] at hN
    fin_cases a <;> fin_cases b <;> simp [planeForm] <;>
      first | linear_combination hN | linear_combination -hN | ring
  simp only [legForm_update_right, update_self, legForm_eq u w r,
    ← h (u r) (w r), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.prod_congr rfl fun s hs ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hs)]]
  ring

/-- Relabelling the legs preserves the form. -/
theorem legForm_comp (u w : Fin 3 → Fin 2) (σ : Equiv.Perm (Fin 3)) :
    legForm (u ∘ σ) (w ∘ σ) = legForm u w :=
  Equiv.prod_comp σ fun r ↦ planeForm (u r) (w r)

/-- Relabelling the legs preserves the pairing. -/
theorem legPairing_comp (σ : Equiv.Perm (Fin 3)) :
    legPairing (fun u ↦ A (u ∘ σ)) (fun u ↦ B (u ∘ σ)) = legPairing A B := by
  let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) := σ.arrowCongr (Equiv.refl _)
  have he : ∀ u, (e u) ∘ σ = u := fun u ↦ funext fun i ↦ by simp [e, Equiv.arrowCongr_apply]
  refine congrArg _ ((Fintype.sum_equiv e _ _ fun u ↦ Fintype.sum_equiv e _ _ fun w ↦ ?_).symm)
  rw [← legForm_comp (e w) (e u) σ]
  simp only [he]

end GarsideBaxter.MooreTachikawa
