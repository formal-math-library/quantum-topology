/-
The Grothendieck group of all blocks as the lattice with the values of its form.
-/
import Canon.Lemmas.FloerLinks.Webster.ClassScalars
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.FloerLinks.Webster.ClassFunctional
import Canon.Lemmas.FloerLinks.Webster.DerivedClass
import Canon.Lemmas.FloerLinks.Webster.Proofs.StandardVectorCriteria
import Canon.Lemmas.QuantumGroup.TwistedShapovalov

/-!
# The classes of all blocks in the lattice

By Webster's Theorem 4.38 the Grothendieck groups of all the blocks are the integral form of the
tensor product.  The twisted form takes there values with integral expansions at `q = 0`; read
as series in `q^(-1/D)` those of two triples are the graded dimensions `gram`, and they vanish
for triples of different blocks.

## Main result

* `FloerLinks.Webster.exists_classLattice`.
-/

noncomputable section

universe u v

open scoped TensorProduct DirectSum LaurentPolynomial RatFunc

namespace FloerLinks.Webster

open KLR KLR.CupCap KLR.TensorProductAlgebra QuantumGroup QuantumGroup.IntegrableModule
  FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) [NeZero D]
  {l : ℕ} (n : Fin l → I → ℕ)

/-- **The lattice of the classes**: the classes go onto the integral form, `T⁻¹` multiplying by
`q`, the triples to their standard vectors, and the twisted form gives the graded dimensions. -/
theorem exists_classLattice :
    ∃ η : (⨁ ν, KTheory.GradedK0 (plainGrading C Q n ν)) →+
        ⨂[RatFunc ℚ] m, Carrier C (n m),
      Function.Injective η ∧ (∀ x, η x ∈ Carrier.piTensorIntegralForm C n) ∧
      (∀ z ∈ Carrier.piTensorIntegralForm C n, ∃ x, η x = z) ∧
      (∀ x, η ((LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • x) = (RatFunc.X : RatFunc ℚ) • η x) ∧
      (∀ (ν : Multiset I) (t : StendhalTriple n ν),
        η (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q n ν)) ν
          (K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q n t)) =
          Carrier.standardVector C n t) ∧
      (∀ x y, Carrier.twistedShapovalov C n (η x) (η y) ∈ integerExpansion) ∧
      (∀ (ν : Multiset I) (s t : StendhalTriple n ν) (a : integerExpansion),
        (a : RatFunc ℚ) = Carrier.twistedShapovalov C n (Carrier.standardVector C n s)
          (Carrier.standardVector C n t) → seriesHom D a = gram C Q D n s t) ∧
      ∀ (ν μ : Multiset I) (s : StendhalTriple n ν) (t : StendhalTriple n μ), ν ≠ μ →
        Carrier.twistedShapovalov C n (Carrier.standardVector C n s)
          (Carrier.standardVector C n t) = 0 := by
  obtain ⟨W, lam, hlam, rfl⟩ := exists_weightLattice C n
  obtain ⟨B, η, hB, hT, hstd, -, hform⟩ :=
    exists_addEquiv_k0_piTensorIntegralForm_anyColours C W Q lam hlam
  let η' := (piTensorIntegralForm W lam hlam).subtype.toAddMonoidHom.comp η.toAddMonoidHom
  have hval : ∀ x y, (B x y).map (Int.castRingHom ℚ) =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (Carrier.twistedShapovalov C (fun m => labels W (lam m)) (η' x) (η' y)) := hform
  have hint : ∀ x y,
      Carrier.twistedShapovalov C (fun m => labels W (lam m)) (η' x) (η' y) ∈ integerExpansion :=
    fun x y j => ⟨(B x y).coeff j, coeff_eq_of_map_eq j (hval x y)⟩
  refine ⟨η', Subtype.coe_injective.comp η.injective, fun x => (η x).2,
    fun z hz => ⟨η.symm ⟨z, hz⟩, congrArg Subtype.val (η.apply_symm_apply _)⟩, hT, hstd, hint,
    fun ν s t a ha => ?_, fun ν μ s t hne => ?_⟩
  · have hc : ∀ m : ℤ, QSeries.coeff (gram C Q D _ s t) (D * m) = (integerSeries a).coeff m := by
      intro m
      refine Int.cast_injective (α := ℚ) ?_
      rw [coeff_gram_mul, cast_coeff_integerSeries, ha, Int.cast_natCast]
      exact (coeff_twistedShapovalov_standardVector C Q s t m).symm
    refine qSeries_ext fun j => ?_
    by_cases hj : (D : ℤ) ∣ j
    · obtain ⟨m, rfl⟩ := hj
      rw [seriesHom, RingHom.comp_apply, coeff_qSubst_mul, hc]
    · rw [seriesHom, RingHom.comp_apply, coeff_qSubst_eq_zero D _ hj, coeff_gram_eq_zero s t hj]
  · have h0 := hval (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q _ ν)) ν
      (K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q _ s))
      (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q _ ν)) μ
      (K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q _ t))
    rw [hB.1 ν μ _ _ hne] at h0
    have h1 := (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
      ((h0.symm.trans (HahnSeries.map_zero (Int.castRingHom ℚ).toAddMonoidHom.toZeroHom)).trans
        (map_zero _).symm)
    refine Eq.trans (congrArg₂ (fun v v' =>
      Carrier.twistedShapovalov C (fun m => labels W (lam m)) v v') ?_ ?_) h1
    · exact (hstd ν s).symm
    · exact (hstd μ t).symm

end FloerLinks.Webster
