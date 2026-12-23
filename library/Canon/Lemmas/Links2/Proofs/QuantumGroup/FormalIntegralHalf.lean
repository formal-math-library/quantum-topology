/-
The algebra of the divided powers over formal power series is the positive part of Lusztig's
integral form.
-/
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalIntegralForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.PBWSpans

/-!
# The positive part of the integral form over formal power series

The proofs work with the algebra over `ℤ[v, v⁻¹]` of the divided powers of the `E i` inside the
quantum group over formal power series with `v = e^{h/2}`.  The official algebra of these divided
powers lies in the quantum group over `ℚ(q)`.  Both have the same image in the extension of scalars
to Laurent series, so they correspond under the isomorphism of the integral forms.

## Main statements

* `Published2.Links.FormalUh.image_lusztigFormPos`: the images in the extension of scalars.
* `Published2.Links.FormalUh.image_lusztigFormEquiv`: the positive parts correspond.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB Uq genericParameter laurentSubalgebra dividedPowerB)
open QuantumGroup.RootDatum (rootLattice)
open QuantumGroup.UhB (halfParameter)
open scoped TensorProduct LaurentPolynomial

namespace Published2.Links.FormalUh

variable {I : Type*} {d : I → ℂˣ} {C : CartanDatum I}

/-- The two embeddings of `ℤ[v, v⁻¹]` in the Laurent series with `v = e^{h/2}`. -/
theorem fieldHom_laurentEquiv (p : ℤ[T;T⁻¹]) :
    fieldHom ℂ (KLRAlgebra.laurentEquiv p : laurentSubalgebra ℤ ℚ) =
      algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) (formalParameterHom p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, Subalgebra.coe_add, map_add, hp, hr, map_add, map_add]
  | C_mul_T n a =>
    have h := fieldHom_zpow (k := ℂ) n
    rw [Units.val_zpow_eq_zpow_val, show ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      RatFunc.X from rfl, ← KLRAlgebra.coe_laurentEquiv_T] at h
    rw [eq_intCast, map_mul, map_mul, map_mul, Subalgebra.coe_mul, map_mul, h, map_intCast,
      map_intCast, map_intCast, formalParameterHom, LaurentPolynomial.eval₂_T]
    exact congrArg (· * _) (map_intCast _ _)

variable (hd : ∀ i, (d i : ℂ) = C.d i)

/-- The scalars in the extension of scalars. -/
theorem comparison_laurentEquiv (p : ℤ[T;T⁻¹]) :
    comparison ℂ C (algebraMap (laurentSubalgebra ℤ ℚ) _ (KLRAlgebra.laurentEquiv p)) =
      incl hd (algebraMap formalParameterHom.range _ (formalParameterHom.rangeRestrict p)) := by
  change comparison ℂ C (algebraMap (RatFunc ℚ) _
    (KLRAlgebra.laurentEquiv p : laurentSubalgebra ℤ ℚ)) =
      incl hd (algebraMap ℂ⟦X⟧ _ (formalParameterHom p))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, comparison_smul, incl_smul,
    fieldHom_laurentEquiv, map_one, map_one]

/-- The positive part of Lusztig's integral form and the algebra of the divided powers over formal
power series have the same image in the extension of scalars. -/
theorem image_lusztigFormPos :
    comparison ℂ C '' (Uq.lusztigFormPos ℤ ℚ (rootLattice C) : Set _) =
      incl hd '' (integralPositive C.toOther d : Set _) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine Algebra.adjoin_induction (p := fun x _ => comparison ℂ C x ∈ incl hd '' _) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, n, rfl⟩
      exact ⟨_, Algebra.subset_adjoin ⟨(i, n), rfl⟩,
        (comparison_dividedPower hd i n (comparison_E hd i)).symm⟩
    · intro r
      obtain ⟨p, rfl⟩ := KLRAlgebra.laurentEquiv.surjective r
      exact ⟨_, Subalgebra.algebraMap_mem _ (formalParameterHom.rangeRestrict p),
        (comparison_laurentEquiv hd p).symm⟩
    · rintro x y - - ⟨x', hx', h1⟩ ⟨y', hy', h2⟩
      exact ⟨_, add_mem hx' hy', by rw [map_add, map_add, h1, h2]⟩
    · rintro x y - - ⟨x', hx', h1⟩ ⟨y', hy', h2⟩
      exact ⟨_, mul_mem hx' hy', by rw [map_mul, map_mul, h1, h2]⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Algebra.adjoin_induction (p := fun x _ => incl hd x ∈ comparison ℂ C '' _) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, n⟩, rfl⟩
      exact ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩,
        comparison_dividedPower hd i n (comparison_E hd i)⟩
    · intro r
      obtain ⟨p, rfl⟩ := formalParameterHom.rangeRestrict_surjective r
      exact ⟨_, Subalgebra.algebraMap_mem _ (KLRAlgebra.laurentEquiv p),
        comparison_laurentEquiv hd p⟩
    · rintro x y - - ⟨x', hx', h1⟩ ⟨y', hy', h2⟩
      exact ⟨_, add_mem hx' hy', by rw [map_add, map_add, h1, h2]⟩
    · rintro x y - - ⟨x', hx', h1⟩ ⟨y', hy', h2⟩
      exact ⟨_, mul_mem hx' hy', by rw [map_mul, map_mul, h1, h2]⟩

/-- **The positive parts agree.** For a Cartan datum of finite type the isomorphism of Lusztig's
integral form with the integral form over formal power series takes the positive part of the first
onto the algebra over `ℤ[v, v⁻¹]` of the divided powers of the `E i` in the second. -/
theorem image_lusztigFormEquiv [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    (fun x => (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d)) ''
        {x | x.1 ∈ Uq.lusztigFormPos ℤ ℚ (rootLattice C)} =
      (integralPositive C.toOther d : Set _) := by
  refine (incl_injective hd hC).image_injective ?_
  rw [← image_lusztigFormPos, Set.image_image]
  simp only [incl_lusztigFormEquiv]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx⟩, hx, rfl⟩

end Published2.Links.FormalUh
