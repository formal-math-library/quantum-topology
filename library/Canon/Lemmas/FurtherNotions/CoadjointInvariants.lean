/-
Nilpotent coadjoint vectors through the characteristic variety.
-/
import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.FurtherNotions.SymmetricAlgebraScaling

/-!
# Invariant polynomials and nilpotent coadjoint vectors

For an affine algebraic group `G = Spec H` with Lie algebra `𝔤` the functions on the characteristic
variety `𝔤* // G` are the polynomials on `𝔤*` that the coaction `Sym 𝔤 → Sym 𝔤 ⊗ H` sends to
`f ⊗ 1`.  Their homogeneous parts are invariant too, so a coadjoint vector with coefficients in `A`
is nilpotent exactly when the map `Spec A → 𝔤* → 𝔤* // G` factors through the point `0`.

## Main results

* `FurtherNotions.isNilpotentCoadjoint_iff_factors`: nilpotent vectors are those that map to the point
  `0` of the characteristic variety.
-/

noncomputable section

open TensorProduct HopfAlgebra Polynomial

universe u w

namespace FurtherNotions

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The homogeneous parts of an invariant polynomial are invariant. -/
theorem adjointPolynomialCoact_coeff_scaledPolynomial
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : adjointPolynomialCoact k H f = f ⊗ₜ[k] 1) (n : ℕ) :
    adjointPolynomialCoact k H ((scaledPolynomial k _ f).coeff n) =
      (scaledPolynomial k _ f).coeff n ⊗ₜ[k] 1 := by
  let θ : SymmetricAlgebra k (PointDerivation k H) ⊗[k] H →ₐ[k]
      (SymmetricAlgebra k (PointDerivation k H) ⊗[k] H)[X] := Algebra.TensorProduct.lift
    ((mapAlgHom Algebra.TensorProduct.includeLeft).comp (scaledPolynomial k _))
    (CAlgHom.comp Algebra.TensorProduct.includeRight) fun _ _ ↦
      Commute.all (S := (SymmetricAlgebra k (PointDerivation k H) ⊗[k] H)[X]) _ _
  have hθ (z : PointDerivation k H ⊗[k] H) :
      θ ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H z) =
        monomial 1 ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul η a =>
      have h := scaledPolynomial_ι (R := k) η
      simp [θ, h, monomial_mul_C]
  have h (f) : θ (adjointPolynomialCoact k H f) =
      (scaledPolynomial k _ f).map (adjointPolynomialCoact k H).toRingHom := by
    induction f using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]; simp
    | ι ξ =>
      have h1 : adjointPolynomialCoact k H (SymmetricAlgebra.ι k _ ξ) =
          (SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H ((adjointComodule k H).coact ξ) :=
        SymmetricAlgebra.lift_ι_apply _ _
      have h2 := scaledPolynomial_ι (R := k) ξ
      simpa [h1, h2] using hθ ((adjointComodule k H).coact ξ)
    | mul a b ha hb => simp only [map_mul, ha, hb, Polynomial.map_mul]
    | add a b ha hb => simp only [map_add, ha, hb, Polynomial.map_add]
  have h1 := congrArg (fun p ↦ p.coeff n) (h f)
  simpa [θ, hf] using h1.symm

/-- **A coadjoint vector with coefficients in an algebra `A` is nilpotent exactly when it goes to
the point `0` of the characteristic variety**: every function on that variety takes at it its value
at the origin. -/
theorem isNilpotentCoadjoint_iff_factors {A : Type w} [CommRing A] [Algebra k A]
    (s : A ⊗[k] Module.Dual k (PointDerivation k H)) :
    IsNilpotentCoadjoint s ↔ ∀ f : SymmetricAlgebra k (PointDerivation k H),
      adjointPolynomialCoact k H f = f ⊗ₜ[k] 1 →
        SymmetricAlgebra.lift (coadjointValue s) f =
          algebraMap k A (SymmetricAlgebra.algebraMapInv f) := by
  constructor
  · intro hs f hf
    have hpos : ∀ n, 0 < n →
        SymmetricAlgebra.lift (coadjointValue s) ((scaledPolynomial k _ f).coeff n) = 0 :=
      fun n hn ↦ hs n hn _ (coeff_scaledPolynomial_mem _ n)
        (adjointPolynomialCoact_coeff_scaledPolynomial hf n)
    conv_lhs => rw [← sum_coeff_scaledPolynomial f, Polynomial.sum, map_sum]
    by_cases h0 : 0 ∈ (scaledPolynomial k _ f).support
    · rw [Finset.sum_eq_single_of_mem 0 h0 fun n _ hn ↦ hpos n (Nat.pos_of_ne_zero hn),
        coeff_zero_scaledPolynomial, AlgHom.commutes]
    · rw [Finset.sum_eq_zero fun n hn ↦ hpos n (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hn))]
      have h1 := coeff_zero_scaledPolynomial f
      rw [notMem_support_iff.1 h0] at h1
      rw [(SymmetricAlgebra.algebraMap_eq_zero_iff _ _).1 h1.symm, map_zero]
  · intro hs n hn f hf hinv
    rw [hs f hinv, algebraMapInv_eq_zero hn hf, map_zero]

end FurtherNotions

end
