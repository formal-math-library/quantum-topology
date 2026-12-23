/-
Products of affine holomorphic symplectic varieties.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.RingTheory.TensorPoints
import Canon.Lemmas.Unicity.Density
import Canon.RingTheory.Poisson.TensorProduct
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Products of symplectic varieties

A product of affine holomorphic symplectic varieties is one.  A factor of a smooth point of a
product is smooth, since the first factor is a retract of the product.

## Main results

* `Algebra.IsSmoothAt.of_retract`: a retract of an algebra is smooth where the algebra is.
* `PoissonAlgebra.IsHolomorphicSymplecticVariety.tensorProduct`: products of symplectic varieties.
-/

noncomputable section

open TensorProduct

/-- A retract of an algebra is smooth at the points at which the algebra is. -/
theorem Algebra.IsSmoothAt.of_retract {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (i : A →ₐ[k] B) (r : B →ₐ[k] A) (h : ∀ a, r (i a) = a)
    {p : Ideal A} [p.IsPrime] {q : Ideal B} [q.IsPrime] (hq : p.comap r = q)
    (hs : Algebra.IsSmoothAt k q) : Algebra.IsSmoothAt k p := by
  subst hq
  let q := p.comap r
  let I : Localization.AtPrime p →ₐ[k] Localization.AtPrime q :=
    IsLocalization.liftAlgHom (M := p.primeCompl)
      (f := (IsScalarTower.toAlgHom k B (Localization.AtPrime q)).comp i) fun y ↦
        IsLocalization.map_units _ (⟨i y, fun hy ↦ y.2 (by rwa [← h y])⟩ : q.primeCompl)
  let R : Localization.AtPrime q →ₐ[k] Localization.AtPrime p :=
    IsLocalization.liftAlgHom (M := q.primeCompl)
      (f := (IsScalarTower.toAlgHom k A (Localization.AtPrime p)).comp r) fun y ↦
        IsLocalization.map_units _ (⟨r y, y.2⟩ : p.primeCompl)
  have hRI : R.comp I = AlgHom.id k _ :=
    IsLocalization.algHom_ext p.primeCompl (AlgHom.ext fun a ↦
      (congrArg R (IsLocalization.lift_eq _ a)).trans ((IsLocalization.lift_eq _ (i a)).trans
        (congrArg (algebraMap A (Localization.AtPrime p)) (h a))))
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ J hJ f ↦ ?_
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective k _ J hJ (f.comp R)
  refine ⟨g.comp I, ?_⟩
  rw [← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, hRI, AlgHom.comp_id]

namespace PoissonAlgebra

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}

/-- The bracket with a square of functions that vanish at a point vanishes there. -/
theorem bracket_mem_of_mem_pow_two {m : Ideal A} {a : A} (ha : a ∈ m ^ 2) (b : A) :
    P.bracket a b ∈ m := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
  · rw [P.bracket_skew_and_leibniz.2]
    exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
  · rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy

/-- The bracket of a product is nondegenerate at a point if those of the factors are. -/
theorem IsNondegenerateAt.tensorProduct {p : A →ₐ[ℂ] ℂ} {q : B →ₐ[ℂ] ℂ}
    (hP : P.IsNondegenerateAt (RingHom.ker p)) (hQ : Q.IsNondegenerateAt (RingHom.ker q)) :
    (P.tensorProduct Q).IsNondegenerateAt
      (RingHom.ker (Algebra.TensorProduct.productMap p q)) := by
  intro u hu h
  set φ := Algebra.TensorProduct.productMap p q with hφ
  let l : A ⊗[ℂ] B →ₐ[ℂ] A :=
    Algebra.TensorProduct.productMap (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp q)
  let r : A ⊗[ℂ] B →ₐ[ℂ] B :=
    Algebra.TensorProduct.productMap ((Algebra.ofId ℂ B).comp p) (AlgHom.id ℂ B)
  have key (v : A ⊗[ℂ] B) :
      v - (l v ⊗ₜ 1 + 1 ⊗ₜ r v) + φ v • (1 : A ⊗[ℂ] B) ∈ RingHom.ker φ ^ 2 := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw =>
      convert add_mem hv hw using 1
      simp only [map_add, add_tmul, tmul_add, add_smul]
      ring
    | tmul a b =>
      have h1 : (a - p a • (1 : A)) ⊗ₜ[ℂ] (1 : B) ∈ RingHom.ker φ := by
        simp [φ, RingHom.mem_ker, sub_tmul, smul_tmul]
      have h2 : (1 : A) ⊗ₜ[ℂ] (b - q b • (1 : B)) ∈ RingHom.ker φ := by
        simp [φ, RingHom.mem_ker, tmul_sub]
      have h3 := Ideal.mul_mem_mul h1 h2
      rw [← pow_two, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h3
      convert h3 using 1
      simp only [l, r, φ, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply,
        AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.TensorProduct.one_def, one_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        sub_tmul, tmul_sub, ← smul_tmul', tmul_smul]
      module
  have hb (b : A ⊗[ℂ] B) : φ ((P.tensorProduct Q).bracket (l u ⊗ₜ 1 + 1 ⊗ₜ r u) b) = 0 := by
    have h1 := key u
    rw [show φ u = 0 from hu, zero_smul, add_zero] at h1
    have h2 := sub_mem (h b) (bracket_mem_of_mem_pow_two (P := P.tensorProduct Q) h1 b)
    rwa [map_sub, LinearMap.sub_apply, sub_sub_cancel] at h2
  have hone {C : Type} [CommRing C] [Algebra ℂ C] (R : PoissonAlgebra ℂ C) (c : C) :
      R.bracket c 1 = 0 ∧ R.bracket 1 c = 0 := by
    have h1 : R.bracket c 1 = 0 := by simpa using R.leibniz c 1 1
    exact ⟨h1, by rw [R.bracket_skew_and_leibniz.1, h1, neg_zero]⟩
  have hpl : p.comp l = φ := Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp [l, φ])
    (AlgHom.ext fun b ↦ by simp [l, φ])
  have hqr : q.comp r = φ := Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp [r, φ])
    (AlgHom.ext fun b ↦ by simp [r, φ])
  have hl : l u ∈ RingHom.ker p ^ 2 := by
    refine hP _ ((DFunLike.congr_fun hpl u).trans hu) fun a ↦ ?_
    have h1 := hb (a ⊗ₜ 1)
    simpa [PoissonAlgebra.tensorProduct, tensorProductBracket_tmul, hone, φ] using h1
  have hr : r u ∈ RingHom.ker q ^ 2 := by
    refine hQ _ ((DFunLike.congr_fun hqr u).trans hu) fun b ↦ ?_
    have h1 := hb (1 ⊗ₜ b)
    simpa [PoissonAlgebra.tensorProduct, tensorProductBracket_tmul, hone, φ] using h1
  have hl' : l u ⊗ₜ[ℂ] (1 : B) ∈ RingHom.ker φ ^ 2 :=
    Ideal.le_comap_pow (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) 2
      (Ideal.pow_right_mono (fun a ha ↦ by simpa [φ, RingHom.mem_ker] using ha) 2 hl)
  have hr' : (1 : A) ⊗ₜ[ℂ] r u ∈ RingHom.ker φ ^ 2 :=
    Ideal.le_comap_pow (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) 2
      (Ideal.pow_right_mono (fun b hb ↦ by simpa [φ, RingHom.mem_ker] using hb) 2 hr)
  have h1 := key u
  rw [show φ u = 0 from hu, zero_smul, add_zero] at h1
  exact (sub_add_cancel u _) ▸ add_mem h1 (add_mem hl' hr')

/-- A product of affine holomorphic symplectic varieties is one. -/
theorem IsHolomorphicSymplecticVariety.tensorProduct (hP : P.IsHolomorphicSymplecticVariety)
    (hQ : Q.IsHolomorphicSymplecticVariety) :
    (P.tensorProduct Q).IsHolomorphicSymplecticVariety := by
  have := hP.finiteType
  have := hQ.finiteType
  have := hP.isReduced
  have := hQ.isReduced
  have hfin : Algebra.FiniteType ℂ (A ⊗[ℂ] B) := .trans (S := A) inferInstance inferInstance
  refine ⟨hfin, Algebra.TensorProduct.isReduced, fun m hm hreg ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  let p : A →ₐ[ℂ] ℂ := φ.comp Algebra.TensorProduct.includeLeft
  let q : B →ₐ[ℂ] ℂ := φ.comp Algebra.TensorProduct.includeRight
  have hφ : φ = Algebra.TensorProduct.productMap p q :=
    Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp [p])
      (AlgHom.ext fun b ↦ by simp [q])
  have hs := Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ
    (⟨RingHom.ker φ, hm.isPrime⟩ : PrimeSpectrum (A ⊗[ℂ] B))
  have hp := RingHom.ker_isMaximal_of_surjective p fun c ↦ ⟨algebraMap ℂ A c, p.commutes c⟩
  have hq := RingHom.ker_isMaximal_of_surjective q fun c ↦ ⟨algebraMap ℂ B c, q.commutes c⟩
  rw [hφ]
  refine (hP.nondegenerate _ ?_).tensorProduct (hQ.nondegenerate _ ?_)
  · let l : A ⊗[ℂ] B →ₐ[ℂ] A :=
      Algebra.TensorProduct.productMap (AlgHom.id ℂ A) ((Algebra.ofId ℂ A).comp q)
    have hl : p.comp l = φ := Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp [l, p])
      (AlgHom.ext fun b ↦ by simp [l, q])
    exact Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨RingHom.ker p, hp.isPrime⟩
      (.of_retract Algebra.TensorProduct.includeLeft l (fun a ↦ by simp [l])
        (q := RingHom.ker φ) (congrArg RingHom.ker hl) hs)
  · let r : A ⊗[ℂ] B →ₐ[ℂ] B :=
      Algebra.TensorProduct.productMap ((Algebra.ofId ℂ B).comp p) (AlgHom.id ℂ B)
    have hr : q.comp r = φ := Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp [r, p])
      (AlgHom.ext fun b ↦ by simp [r, q])
    exact Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨RingHom.ker q, hq.isPrime⟩
      (.of_retract Algebra.TensorProduct.includeRight r (fun b ↦ by simp [r])
        (q := RingHom.ker φ) (congrArg RingHom.ker hr) hs)

end PoissonAlgebra

end
