/-
The rational points of the affine Grassmannian of a torus are the cocharacters.
-/
import Canon.LanglandsStatement.Satake.Torus
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Points

/-!
# Cocharacters and points of the affine Grassmannian of a torus

For a lattice `M` the map sending a cocharacter `λ : M → ℤ` to the point `t^λ` is an isomorphism
of groups onto the rational points of the affine Grassmannian of `Spec k[M]`.

## Main definitions

* `LanglandsStatement.cocharacterEquiv`: the isomorphism `λ ↦ t^λ`.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace LanglandsStatement

variable (k : Type u) [Field k] {M : Type u} [AddCommGroup M]

/-- The loop `t^λ` takes the value `t^⟨λ, χ⟩` at a character `χ`. -/
theorem charactersEval_tPow (lam : M →+ ℤ) (χ : M) :
    (HopfAlgebra.charactersEval k M (LaurentSeries k)
      (AffineGrassmannian.tPow k (AddMonoidAlgebra k M) (AddMonoidAlgebra.mapDomainBialgHom k lam))
        (Multiplicative.ofAdd χ) : LaurentSeries k) = HahnSeries.single (lam χ) 1 := by
  change LaurentPolynomial.toLaurentSeriesAlgHom k
    (AddMonoidAlgebra.mapDomainBialgHom k lam (AddMonoidAlgebra.single χ 1)) = _
  simp [LaurentPolynomial.toLaurentSeriesAlgHom, -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The label of `t^λ` is `λ`. -/
theorem torusCosetEquiv_cocharacterPoint (lam : M →+ ℤ) (p : PrimeSpectrum k) :
    torusCosetEquiv k M k (Additive.toMul (cocharacterPoint k lam)) p = lam := by
  refine AddMonoidHom.ext fun χ => ?_
  rw [cocharacterPoint, toMul_ofMul, torusCosetEquiv_ofLoop, charactersEval_tPow]
  refine LaurentSeries.degreeAt_eq (fun i hi => ?_) ?_
  · rw [HahnSeries.coeff_single_of_ne hi.ne]
    exact zero_mem _
  · rw [HahnSeries.coeff_single_same]
    exact fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- The points `t^λ` exhaust the affine Grassmannian of a torus, each once. -/
theorem cocharacterPoint_bijective : Function.Bijective (cocharacterPoint k : (M →+ ℤ) → _) := by
  refine ⟨fun l m h => ?_, fun y => ⟨torusCosetEquiv k M k (Additive.toMul y) default, ?_⟩⟩
  · rw [← torusCosetEquiv_cocharacterPoint k l default, h, torusCosetEquiv_cocharacterPoint]
  · refine Additive.toMul.injective ((torusCosetEquiv k M k).injective ?_)
    refine LocallyConstant.ext fun p => ?_
    rw [torusCosetEquiv_cocharacterPoint, Subsingleton.elim p default]

/-- `t^{λ + μ} = t^λ t^μ`. -/
theorem cocharacterPoint_map_add (l m : M →+ ℤ) :
    cocharacterPoint k (l + m) = cocharacterPoint k l + cocharacterPoint k m := by
  refine Additive.toMul.injective ((torusCosetEquiv k M k).injective ?_)
  refine LocallyConstant.ext fun p => ?_
  rw [torusCosetEquiv_cocharacterPoint, toMul_add]
  conv_rhs => rw [cocharacterPoint, cocharacterPoint, toMul_ofMul, toMul_ofMul]
  refine Eq.symm ((DFunLike.congr_fun (torusCosetEquiv_mul k M _ _) p).trans ?_)
  rw [LocallyConstant.coe_add, Pi.add_apply]
  exact congrArg₂ (· + ·) (torusCosetEquiv_cocharacterPoint k l p)
    (torusCosetEquiv_cocharacterPoint k m p)

variable (M) in
/-- The cocharacters are the rational points of the affine Grassmannian of a torus, as groups. -/
def cocharacterEquiv : (M →+ ℤ) ≃+ TorusGrassmannianPoints k M :=
  AddEquiv.mk' (Equiv.ofBijective _ (cocharacterPoint_bijective k)) (cocharacterPoint_map_add k)

@[simp]
theorem cocharacterEquiv_apply (lam : M →+ ℤ) :
    cocharacterEquiv k M lam = cocharacterPoint k lam :=
  rfl

end LanglandsStatement
