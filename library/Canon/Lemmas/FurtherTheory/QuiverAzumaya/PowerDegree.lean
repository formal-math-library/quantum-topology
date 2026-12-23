/-
The central elements of the quantised quiver algebra have degree `ℓ` in the generators.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Monomials

/-!
# The degree of the central elements

The coordinate functions go to words of length `ℓ` in the generators under quantum Frobenius.  For a
loop these are the coefficients of the `ℓ`-th power of a row in the model of the reflection algebra.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped TensorProduct

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

variable (q) in
/-- The tensors of degree `n` whose second factors lie in the `n`-th power of a submodule. -/
def tensorPow (N : ℕ) (V : Submodule k B) (n : ℕ) : Submodule k (PlaneAlgebra q N ⊗[k] B) :=
  Submodule.span k {y | ∃ p ∈ planeDeg q n, ∃ x ∈ V ^ n, p ⊗ₜ x = y}

/-- An entry of the row of the model raises the degree by one. -/
theorem modelRow_mem_tensorPow {V : Submodule k B} {A : Matrix (Fin N) (Fin N) B}
    (hA : ∀ i j, A i j ∈ V) (j : Fin N) {n : ℕ} {y : PlaneAlgebra q N ⊗[k] B}
    (hy : y ∈ tensorPow q N V n) : modelRow false A 0 j y ∈ tensorPow q N V (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, x, hx, rfl⟩ := hy
    rw [modelRow_tmul false A j hp x]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨_, ?_, _, ?_, rfl⟩)
    · rw [planeDeg, pow_succ]
      exact Submodule.mul_mem_mul (planePsiInv_mem_planeDeg hp e j)
        (Submodule.subset_span ⟨b, rfl⟩)
    · rw [pow_succ']
      exact Submodule.mul_mem_mul (hA b e) hx
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The coefficients of such a tensor lie in the power of the submodule. -/
theorem planeTensorEquiv_mem {V : Submodule k B} {n : ℕ} {y : PlaneAlgebra q N ⊗[k] B}
    (hy : y ∈ tensorPow q N V n) (m : Fin N → ℕ) : planeTensorEquiv q N B y m ∈ V ^ n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, x, hx, rfl⟩ := hy
    rw [planeTensorEquiv_tmul]
    exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **The central elements of the reflection algebra are words of length `ℓ`** in the entries of the
generating matrix. -/
theorem reflectionCoeff_mem_pow {V : Submodule k (ReflectionAlgebra q N)}
    (hV : ∀ i j, reflGen q N i j ∈ V) (i j : Fin N) : reflectionCoeff q N ℓ i j ∈ V ^ ℓ := by
  refine planeTensorEquiv_mem ?_ _
  generalize ℓ = n
  induction n with
  | zero => exact Submodule.subset_span ⟨1, one_mem_planeDeg q, 1,
      (pow_zero V).symm ▸ Submodule.one_le.1 le_rfl, rfl⟩
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact modelRow_mem_tensorPow hV j ih

/-- The same for their images under a homomorphism. -/
theorem map_reflectionCoeff_mem_pow {V : Submodule k B} (f : ReflectionAlgebra q N →ₐ[k] B)
    (hV : ∀ i j, f (reflGen q N i j) ∈ V) (i j : Fin N) :
    f (reflectionCoeff q N ℓ i j) ∈ V ^ ℓ := by
  have h := Submodule.mem_map_of_mem (f := f.toLinearMap)
    (reflectionCoeff_mem_pow (ℓ := ℓ) (V := V.comap f.toLinearMap) hV i j)
  rw [Submodule.map_pow] at h
  exact pow_le_pow_left' (Submodule.map_comap_le _ _) ℓ h

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **The central elements of the quantised quiver algebra are words of length `ℓ`** in its
generators. -/
theorem frobMatrix_mem_wordSpan (x : Q.I₁ ⊕ Q.I₁) (i j) :
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j ∈
      wordSpan k (LocalizedQuantumQuiverAlgebra.gen q Q d) ℓ := by
  have hV : ∀ x i j, LocalizedQuantumQuiverAlgebra.gen q Q d x i j ∈ Submodule.span k
      (insert 1 (⋃ x, Set.range (entries (LocalizedQuantumQuiverAlgebra.gen q Q d) x))) :=
    fun x i j => Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨x, (i, j), rfl⟩))
  rcases x with e | e
  · by_cases he : Q.s e = Q.t e
    · simp only [frobMatrix, dif_pos he]
      exact map_reflectionCoeff_mem_pow _ (fun i j => by
        rw [loopHomLeft, reflectionLift_gen]; exact hV _ _ _) _ _
    · simp only [frobMatrix, dif_neg he]
      exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (hV _ _ _) _)
  · by_cases he : Q.s e = Q.t e
    · simp only [frobMatrix, dif_pos he]
      exact map_reflectionCoeff_mem_pow _ (fun i j => by
        rw [loopHomRight, reflectionLift_gen]; exact hV _ _ _) _ _
    · simp only [frobMatrix, dif_neg he]
      exact Submodule.pow_mem_pow _ (hV _ _ _) _

end FurtherTheory.QuiverAzumaya

end
