/-
The homomorphism `γ` of Khovanov and Lauda is injective.
-/
import Canon.Lemmas.KLR.Gamma.Form
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigDenominators

/-!
# Injectivity of the homomorphism `γ`

Let `γ` be a ring homomorphism from Lusztig's integral form `A_f` of the algebra `f` of a graph
to the Grothendieck ring `K₀(R)` with the property `KLRAlgebra.IsGamma`. It takes Lusztig's form
on `A_f` to the pairing of `K₀(R)`, so an element `x` of its kernel is orthogonal to `A_f`. Every
element of `f` has a nonzero multiple in `A_f`, so `x` is orthogonal to `f`, and the form on `f`
is nondegenerate: `x = 0`.

## Main results

* `KLRAlgebra.IsGamma.injective`: `γ` is injective.
-/

universe u v

open scoped DirectSum RatFunc

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- The homomorphism `γ` from Lusztig's integral form `A_f` to the Grothendieck ring `K₀(R)` is
injective, because it takes the nondegenerate form of `f` to the pairing of `K₀(R)`. -/
theorem IsGamma.injective {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) :
    Function.Injective γ := by
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_graph G k
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- `x` is orthogonal to `A_f`
  have h1 : ∀ y : LusztigAlgebraB.integralForm (graphCartanDatum G),
      LusztigAlgebraB.form (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G))
        (y : LusztigAlgebraB (graphCartanDatum G)) = 0 := by
    intro y
    have h : algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigAlgebraB.form (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G))
          (y : LusztigAlgebraB (graphCartanDatum G))) = 0 := by
      ext N
      rw [hγ.form_eq G k hB x y N, hx, map_zero, AddMonoidHom.zero_apply, HahnSeries.coeff_zero,
        HahnSeries.coeff_zero, Int.cast_zero]
    exact (map_eq_zero_iff _ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).1 h
  -- hence to `f`, every element of which has a nonzero multiple in `A_f`
  have h2 : ∀ z : LusztigAlgebraB (graphCartanDatum G),
      LusztigAlgebraB.form (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) z =
        0 := by
    intro z
    obtain ⟨s, hs, hsz⟩ := exists_smul_mem_span_word (graphCartanDatum G) z
    have hle : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun w : List I =>
        LusztigAlgebraB.mk (graphCartanDatum G) (LusztigFree.word w)) ≤
        Subalgebra.toSubmodule (LusztigAlgebraB.integralForm (graphCartanDatum G)) :=
      Submodule.span_le.2 (by
        rintro _ ⟨w, rfl⟩
        exact LusztigAlgebraB.mk_word_mem_integralForm _ _ w)
    have h : LusztigAlgebraB.form (graphCartanDatum G)
        (x : LusztigAlgebraB (graphCartanDatum G)) ((s : RatFunc ℚ) • z) = 0 :=
      h1 ⟨s • z, hle hsz⟩
    rw [LinearMap.map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left fun h0 => hs (Subtype.ext h0)
  exact Subtype.ext (LusztigAlgebraB.eq_zero_of_form_eq_zero _ h2)

end KLRAlgebra
