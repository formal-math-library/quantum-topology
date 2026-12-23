import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional commutative algebras with rational points

Let `A` be a finite-dimensional commutative algebra over a field `k` all of whose residue fields
are `k`.  An element is nilpotent exactly when every character `A →ₐ[k] k` kills it, and `A` has
a complete family of orthogonal idempotents indexed by its characters.  For two such algebras an
idempotent of the tensor product is determined by its values at the pairs of characters.
-/

open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
  [CommRing B] [Algebra k B] [FiniteDimensional k B]

/-- The characters of a finite-dimensional algebra form a finite set: they are linearly
independent in the dual space. -/
theorem finite_algHom : Finite (A →ₐ[k] k) := by
  have h : LinearIndependent k (fun φ : A →ₐ[k] k => φ.toLinearMap) := by
    refine LinearIndependent.of_comp (LinearMap.ltoFun k A k k) ?_
    exact (linearIndependent_monoidHom A k).comp (fun φ : A →ₐ[k] k => (φ : A →* k))
      fun φ ψ h => AlgHom.ext fun x => DFunLike.congr_fun h x
  exact h.finite

/-- If every residue field of a finite-dimensional algebra is the base field, an element killed
by every character is nilpotent. -/
theorem isNilpotent_of_forall_algHom
    (hsplit : ∀ m : Ideal A, m.IsMaximal → Function.Surjective (algebraMap k (A ⧸ m)))
    {x : A} (hx : ∀ φ : A →ₐ[k] k, φ x = 0) : IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  rw [nilpotent_iff_mem_prime]
  intro p hp
  have : p.IsPrime := hp
  have hm : p.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p
  have := hm
  let e : k ≃ₐ[k] (A ⧸ p) := AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨RingHom.injective _, hsplit p hm⟩
  have h := hx (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p))
  exact Ideal.Quotient.eq_zero_iff_mem.1
    ((map_eq_zero_iff e.symm e.symm.injective).1 h)

/-- The idempotents of the characters: a complete orthogonal family, each with value `1` at its
own character and `0` at the others. -/
theorem exists_characterIdempotents [Fintype (A →ₐ[k] k)] [DecidableEq (A →ₐ[k] k)]
    (hsplit : ∀ m : Ideal A, m.IsMaximal → Function.Surjective (algebraMap k (A ⧸ m))) :
    ∃ e : (A →ₐ[k] k) → A, CompleteOrthogonalIdempotents e ∧
      ∀ φ ψ : A →ₐ[k] k, φ (e ψ) = if φ = ψ then 1 else 0 := by
  classical
  let f : A →+* ((A →ₐ[k] k) → k) := RingHom.pi fun φ => φ.toRingHom
  have hf : ∀ x ∈ RingHom.ker f, IsNilpotent x := fun x hx =>
    isNilpotent_of_forall_algHom hsplit fun φ => congrFun hx φ
  have hrange : ∀ ψ : A →ₐ[k] k, Pi.single ψ (1 : k) ∈ f.range := by
    intro ψ
    have hsep : ∀ φ : A →ₐ[k] k, φ ≠ ψ → ∃ x, φ x = 0 ∧ ψ x = 1 := fun φ hne => by
      obtain ⟨x, hx⟩ : ∃ x, φ x ≠ ψ x := by
        by_contra h
        exact hne (AlgHom.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
      refine ⟨(ψ x - φ x)⁻¹ • (x - algebraMap k A (φ x)), by simp, ?_⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.2 fun h => hx h.symm)]
    choose x hx0 hx1 using hsep
    refine ⟨∏ φ ∈ (Finset.univ.erase ψ).attach, x φ.1 (Finset.ne_of_mem_erase φ.2), ?_⟩
    funext φ
    change φ (∏ φ ∈ (Finset.univ.erase ψ).attach, x φ.1 (Finset.ne_of_mem_erase φ.2)) = _
    rw [map_prod]
    rcases eq_or_ne φ ψ with rfl | hne
    · rw [Pi.single_eq_same]
      exact Finset.prod_eq_one fun χ _ => hx1 _ _
    · rw [Pi.single_eq_of_ne hne]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨φ, by simp [hne]⟩) (hx0 φ hne)
  obtain ⟨e, he, hfe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker f hf
    (CompleteOrthogonalIdempotents.single fun _ : A →ₐ[k] k => k) hrange
  refine ⟨e, he, fun φ ψ => ?_⟩
  have h := congrFun (congrFun hfe ψ) φ
  simpa [f, Pi.single_apply] using h

/-- An element of `A ⊗ B` with value `0` at every pair of characters is nilpotent. -/
theorem isNilpotent_of_forall_algHom_tensor
    (hA : ∀ m : Ideal A, m.IsMaximal → Function.Surjective (algebraMap k (A ⧸ m)))
    (hB : ∀ m : Ideal B, m.IsMaximal → Function.Surjective (algebraMap k (B ⧸ m)))
    {x : A ⊗[k] B}
    (hx : ∀ (φ : A →ₐ[k] k) (ψ : B →ₐ[k] k), Algebra.TensorProduct.lift φ ψ
      (fun _ _ => Commute.all _ _) x = 0) : IsNilpotent x := by
  classical
  have := finite_algHom (k := k) (A := A)
  have := finite_algHom (k := k) (A := B)
  let _ := Fintype.ofFinite (A →ₐ[k] k)
  let _ := Fintype.ofFinite (B →ₐ[k] k)
  obtain ⟨e, he, heφ⟩ := exists_characterIdempotents hA
  obtain ⟨d, hd, hdψ⟩ := exists_characterIdempotents hB
  let N := nilradical (A ⊗[k] B)
  have hN : ∀ (φ : A →ₐ[k] k) (ψ : B →ₐ[k] k) (y : A ⊗[k] B),
      e φ ⊗ₜ[k] d ψ * y - Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) y •
        e φ ⊗ₜ[k] d ψ ∈ N := by
    intro φ ψ y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [mul_add, map_add, add_smul]
      convert N.add_mem hy hz using 1
      abel
    | tmul a b =>
      have ha : IsNilpotent (e φ * a - φ a • e φ) :=
        isNilpotent_of_forall_algHom hA fun χ => by
          rcases eq_or_ne χ φ with rfl | hne
          · simp [heφ]
          · simp [heφ, hne]
      have hb : IsNilpotent (d ψ * b - ψ b • d ψ) :=
        isNilpotent_of_forall_algHom hB fun χ => by
          rcases eq_or_ne χ ψ with rfl | hne
          · simp [hdψ]
          · simp [hdψ, hne]
      have h1 : (e φ * a - φ a • e φ) ⊗ₜ[k] (d ψ * b) ∈ N := by
        obtain ⟨n, hn⟩ := ha
        exact mem_nilradical.2 ⟨n + 1, by
          rw [Algebra.TensorProduct.tmul_pow, pow_succ, hn, zero_mul,
            TensorProduct.zero_tmul]⟩
      have h2 : (φ a • e φ) ⊗ₜ[k] (d ψ * b - ψ b • d ψ) ∈ N := by
        obtain ⟨n, hn⟩ := hb
        exact mem_nilradical.2 ⟨n + 1, by rw [Algebra.TensorProduct.tmul_pow,
          pow_succ (d ψ * b - ψ b • d ψ), hn, zero_mul, TensorProduct.tmul_zero]⟩
      convert N.add_mem h1 h2 using 1
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.lift_tmul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul' (φ a * ψ b),
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm (ψ b)]
      abel
  have hone : ∑ φ, ∑ ψ, e φ ⊗ₜ[k] d ψ * x = x := by
    simp only [← Finset.sum_mul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, he.complete,
      hd.complete, ← Algebra.TensorProduct.one_def, one_mul]
  rw [← mem_nilradical, ← hone]
  exact N.sum_mem fun φ _ => N.sum_mem fun ψ _ => by simpa [hx φ ψ] using hN φ ψ x

/-- An idempotent of `A ⊗ B` is determined by its values at the pairs of characters. -/
theorem eq_of_forall_algHom_tensor
    (hA : ∀ m : Ideal A, m.IsMaximal → Function.Surjective (algebraMap k (A ⧸ m)))
    (hB : ∀ m : Ideal B, m.IsMaximal → Function.Surjective (algebraMap k (B ⧸ m)))
    {x y : A ⊗[k] B} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : ∀ (φ : A →ₐ[k] k) (ψ : B →ₐ[k] k),
      Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) x =
        Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) y) : x = y :=
  eq_of_isNilpotent_sub_of_isIdempotentElem hx hy
    (isNilpotent_of_forall_algHom_tensor hA hB fun φ ψ => by rw [map_sub, h φ ψ, sub_self])

end GarsideBaxter.FiniteGeneration
